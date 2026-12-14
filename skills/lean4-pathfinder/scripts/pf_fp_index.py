#!/usr/bin/env python3
"""Unified SQLite FTS5 Search & RAG Index for Formal Papers, PaperLib, Mathlib, Physlib & TauCeti.

Builds and queries an optimized local SQLite FTS5 database (`~/work/lean4/formal-papers-index/fp_unified.sqlite`
by default, overrideable via `PF_FP_INDEX_DB`) covering:
- Layer declarations across `Mathlib`, `Physlib`, `TauCeti`, `Cslib`, `CslibFrontier`, `PaperLib`, and `Paper` (~24k papers)
- Paper metadata, arXiv classifications, kernel axiom status, and formalization-note divergence excerpts
- Pure (`sorry`-free, megatheorem-free, standard-axiom-only) Lean 4.36 proof patterns for RAG repair & proving

Strict purity tagging:
- `PURE`: zero `sorry`, zero `megatheorem`, zero non-standard axioms (and zero transitive `PaperLib` megatheorem imports)
- `MEGATHEOREM`: declares `megatheorem ...` / `@[megatheorem]` / `*.megatheoremAx`
- `MEGATHEOREM_COROLLARY`: carries `@[megatheorem_corollary]` or transitively imports a megatheorem module
- `AXIOM` / `SORRY`: declares a non-standard axiom or contains `sorry`
"""

from __future__ import annotations

import argparse
from collections import Counter, deque
from concurrent.futures import ProcessPoolExecutor
import json
import math
import os
from pathlib import Path
import re
import shutil
import sqlite3
import subprocess
import sys
import threading
import time
from typing import Any, Iterable, Sequence

# --- Default Paths ---
DEFAULT_INDEX_DB = Path.home() / "work" / "lean4" / "formal-papers-index" / "fp_unified.sqlite"
DEFAULT_FORMAL_PAPERS_DIR = Path.home() / "work" / "lean4" / "formal-papers"
DEFAULT_CORPUS_DIR = Path.home() / "work" / "lean4" / "formal-papers-corpus"
DEFAULT_OPENAI_MATH_DIR = Path.home() / "work" / "lean4" / "openai-math"


def _default_hub_dir() -> Path:
    """Locate default Mathlib/Physlib verification hub under ~/work/lean4 if present."""
    fallback = Path.home() / "work" / "lean4" / "lean_hub"
    if fallback.is_dir():
        return fallback
    lean4_root = Path.home() / "work" / "lean4"
    if lean4_root.is_dir():
        skip = {"formal-papers", "formal-papers-corpus", "formal-papers-index", "openai-math", ".lake-cache"}
        try:
            for child in sorted(lean4_root.iterdir()):
                if child.is_dir() and child.name not in skip and (child / ".lake" / "packages" / "mathlib").is_dir():
                    return child
        except OSError:
            pass
    return fallback


DEFAULT_HUB_DIR = _default_hub_dir()

STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
PURE_ALLOWED_AXIOMS = STANDARD_AXIOMS

SCHEMA_VERSION = "v1"

LAYER_ORDER: tuple[str, ...] = (
    "Mathlib",
    "Physlib",
    "TauCeti",
    "Cslib",
    "CslibFrontier",
    "PaperLib",
    "Paper",
    "OAI",
)

LAYER_PRIORITY: dict[str, float] = {
    "Mathlib": 1.0,
    "Physlib": 0.95,
    "TauCeti": 0.92,
    "Cslib": 0.90,
    "CslibFrontier": 0.88,
    "PaperLib": 0.85,
    "Paper": 0.55,
    "OAI": 0.45,
}

# --- Lean 4.36 Lexing & Parsing Constants (Python 3.10+ compatible) ---
_MOD_SEG_RE = re.compile(r"«([^»\r\n]+)»|([^\s.«»/\\]+)")
_IMPORT_RE = re.compile(
    r"^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import(?:[ \t]+all)?[ \t]+([^\r\n]+)",
    re.MULTILINE,
)
_MODULE_KW_RE = re.compile(r"^\s*(?:prelude\s+)?module\b")
_ATTR_PREFIX = r"(?:@\[[^\]\n]*\][ \t]*)*"
_MODIFIERS_RE = (
    r"((?:(?:public|private|protected|noncomputable|partial|unsafe|meta|local"
    r"|scoped(?:\[[^\]\n]*\])?)[ \t]+)*)"
)
_DECL_KIND_ALT = (
    r"structure|class|inductive|def|abbrev|irreducible_def|megatheorem|theorem|lemma|axiom"
    r"|instance(?:[ \t]+\([ \t]*priority[ \t]*:=[ \t]*[^)\r\n]+\))?"
)
_QUAL_NAME_PAT = r"(?:«[^»\r\n]+»|[^\s.«»]+)(?:\.(?:«[^»\r\n]+»|[^\s.«»]+))*"
_DECL_NAME_PAT = (
    r"(?:«[^»\r\n]+»|[A-Za-z_\u00a0-\uffff][A-Za-z0-9_'\u00a0-\uffff]*)"
    r"(?:\.(?:«[^»\r\n]+»|[A-Za-z0-9_'\u00a0-\uffff]+))*"
)
_SCOPE_BRANCHES = (
    rf"{_ATTR_PREFIX}(?P<sec_mods>(?:(?:public|private|noncomputable|meta)[ \t]+)*)section"
    rf"(?:[ \t]+(?P<sec_name>{_QUAL_NAME_PAT}))?[ \t]*$"
    rf"|namespace[ \t]+(?P<ns_name>{_QUAL_NAME_PAT})[ \t]*$"
    rf"|(?P<mutual>(?:(?:public|private|noncomputable|meta)[ \t]+)*mutual)[ \t]*$"
    rf"|end(?:[ \t]+(?P<end_name>{_QUAL_NAME_PAT}))?[ \t]*$"
)
_COMMAND_RE = re.compile(
    rf"^[ \t]{{0,4}}(?:{_SCOPE_BRANCHES}|(?P<attrs>{_ATTR_PREFIX})(?P<mods>{_MODIFIERS_RE})"
    rf"(?P<kind>{_DECL_KIND_ALT})[ \t]+(?P<name>{_DECL_NAME_PAT})(?P<rest>[^\n]*))",
    re.MULTILINE,
)
_NEXT_CMD_LINE_RE = re.compile(
    r"^(?:@\[|/--|/-!|(?:(?:public|private|protected|noncomputable|partial|unsafe|meta|local"
    r"|scoped(?:\[[^\]]*\])?)\s+)*(?:structure|class|inductive|def|abbrev|irreducible_def"
    r"|megatheorem|theorem|lemma|axiom|instance|example|section|namespace|end|mutual|variable"
    r"|open|export|universe|attribute|notation|infix|infixl|infixr|prefix|postfix|syntax|macro"
    r"|elab|#check|#eval)\b)"
)
_MOD_TOKEN_RE = re.compile(r"private|public|local|meta|scoped")
_HEADER_STOP_MARKERS = (
    "\npublic section",
    "\n@[expose]",
    "\nnamespace ",
    "\nsection",
    "\nnoncomputable ",
    "\nprivate ",
    "\ndef ",
    "\nabbrev ",
    "\nstructure ",
    "\nclass ",
    "\ninductive ",
    "\ntheorem ",
    "\nlemma ",
    "\nmegatheorem ",
)

_UNICODE_SYMBOL_TOKENS: dict[str, str] = {
    "ℝ": " real ",
    "ℚ": " rat ",
    "ℤ": " int ",
    "ℕ": " nat ",
    "ℂ": " complex ",
    "∑": " sum ",
    "∏": " prod ",
    "∫": " integral ",
    "∂": " deriv ",
    "∇": " grad ",
    "∀": " forall ",
    "∃": " exists ",
    "≤": " le ",
    "≥": " ge ",
    "≠": " ne ",
    "↔": " iff ",
    "→": " imp ",
    "←": " leftarrow ",
    "∧": " and ",
    "∨": " or ",
    "¬": " not ",
    "∈": " mem ",
    "∉": " notmem ",
    "⊆": " subset ",
    "⊂": " ssubset ",
    "∪": " union ",
    "∩": " inter ",
    "×": " prod ",
    "⊗": " tensor ",
    "⊕": " directsum ",
    "∘": " comp ",
    "‖": " norm ",
    "∣": " dvd ",
    "⁻¹": " inv ",
    "ᵀ": " transpose ",
    "ᴴ": " conjtranspose ",
    "∞": " infinity ",
    "⟨": " ",
    "⟩": " ",
    "⟪": " inner ",
    "⟫": " ",
}

_CAMEL_RE = re.compile(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])")
_TOKEN_EXTRACT_RE = re.compile(r"[A-Za-z0-9_']+")
_TACTIC_KEYWORDS = (
    "simp_all",
    "simp",
    "ring",
    "linarith",
    "nlinarith",
    "omega",
    "positivity",
    "grind",
    "aesop",
    "field_simp",
    "norm_num",
    "norm_cast",
    "decide",
    "rfl",
    "exact",
    "refine",
    "apply",
    "rw",
    "have",
    "obtain",
    "rcases",
    "induction",
    "cases",
    "constructor",
    "ext",
    "funext",
    "congr",
    "gcongr",
    "filter_upwards",
    "measurability",
    "continuity",
    "abel",
    "module",
    "noncomm_ring",
    "calc",
    "contradiction",
    "exfalso",
    "by_contra",
    "push_neg",
    "fin_cases",
    "interval_cases",
    "decide +revert",
)
_TACTIC_RE = re.compile(
    r"\b(" + "|".join(re.escape(t) for t in sorted(_TACTIC_KEYWORDS, key=len, reverse=True)) + r")\b"
)
_FORBIDDEN_PROOF_RE = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|native_decide|implemented_by|unsafe|partial|ofReduceBool|trustCompiler)\b"
)

_DOC_WORD_RE = re.compile(r"[A-Za-z0-9]{3,}(?:-[A-Za-z0-9]{2,})?")
_DOC_STOPWORDS = frozenset({
    "the", "and", "for", "with", "that", "this", "from", "into", "each", "every",
    "have", "has", "holds", "given", "when", "where", "which", "while", "whose",
    "such", "than", "then", "there", "these", "those", "their", "them", "they",
    "let", "assume", "assuming", "suppose", "show", "prove", "proved", "theorem",
    "lemma", "definition", "proposition", "corollary", "section", "paper",
})

_QUERY_CACHE_LOCK = threading.Lock()
_READ_CONNS: dict[tuple[int, str], sqlite3.Connection] = {}


def resolve_paths(
    db_path: str | Path | None = None,
    formal_papers_dir: str | Path | None = None,
    corpus_dir: str | Path | None = None,
    hub_dir: str | Path | None = None,
    oai_math_dir: str | Path | None = None,
) -> dict[str, Path]:
    env_db = os.environ.get("PF_FP_INDEX_DB", "").strip()
    env_fp = os.environ.get("PF_FORMAL_PAPERS_DIR", "").strip()
    env_cp = os.environ.get("PF_FORMAL_PAPERS_CORPUS_DIR", "").strip()
    env_hub = os.environ.get("PF_LEAN_HUB_DIR", "").strip()
    env_oai = os.environ.get("PF_OPENAI_MATH_DIR", "").strip()
    resolved_hub = Path(hub_dir or env_hub or _default_hub_dir()).expanduser().resolve()
    return {
        "db": Path(db_path or env_db or DEFAULT_INDEX_DB).expanduser().resolve(),
        "formal_papers": Path(formal_papers_dir or env_fp or DEFAULT_FORMAL_PAPERS_DIR).expanduser().resolve(),
        "corpus": Path(corpus_dir or env_cp or DEFAULT_CORPUS_DIR).expanduser().resolve(),
        "hub": resolved_hub,
        "openai_math": Path(oai_math_dir or env_oai or DEFAULT_OPENAI_MATH_DIR).expanduser().resolve(),
    }


def normalize_math_tokens(text: str, *, max_tokens: int = 80) -> str:
    """Normalize mathematical Lean symbols, camelCase, snake_case, and dots into searchable ASCII tokens."""
    if not text:
        return ""
    buf = text
    for sym, repl in _UNICODE_SYMBOL_TOKENS.items():
        if sym in buf:
            buf = buf.replace(sym, repl)
    out: list[str] = []
    seen: set[str] = set()
    for raw in _TOKEN_EXTRACT_RE.findall(buf):
        raw_clean = raw.strip("'")
        if not raw_clean:
            continue
        low_full = raw_clean.lower()
        if len(low_full) >= 2 and low_full not in seen:
            seen.add(low_full)
            out.append(low_full)
        # Split snake_case and camelCase
        for seg in raw_clean.split("_"):
            if not seg:
                continue
            parts = _CAMEL_RE.sub(" ", seg).split()
            for p in parts:
                pl = p.lower()
                if len(pl) >= 2 and pl not in seen:
                    seen.add(pl)
                    out.append(pl)
        if len(out) >= max_tokens:
            break
    return " ".join(out[:max_tokens])


def _split_lean_name(raw: str) -> list[str]:
    return [
        seg.replace("«", "").replace("»", "")
        for m in _MOD_SEG_RE.finditer(raw.strip())
        for seg in [m.group(1) if m.group(1) is not None else m.group(2)]
        if seg
    ]


def _normalize_fqn(raw: str) -> str:
    s = raw.strip()
    if s.startswith("_root_."):
        s = s[len("_root_.") :]
    return ".".join(_split_lean_name(s))


def strip_comments_and_strings(src: str) -> str:
    """Mask Lean comments and strings while preserving newlines and `«...»` identifiers."""
    if "/-" not in src and "--" not in src and '"' not in src:
        return src
    out: list[str] = []
    i, n = 0, len(src)
    while i < n:
        cands = [x for x in (src.find("--", i), src.find("/-", i), src.find('"', i)) if x >= 0]
        if not cands:
            out.append(src[i:])
            break
        nxt = min(cands)
        if nxt > i:
            out.append(src[i:nxt])
        if src.startswith("--", nxt):
            nl = src.find("\n", nxt + 2)
            if nl < 0:
                break
            out.append("\n")
            i = nl + 1
        elif src.startswith("/-", nxt):
            depth, j, nls = 1, nxt + 2, 0
            while j < n and depth > 0:
                o, c = src.find("/-", j), src.find("-/", j)
                if c < 0:
                    nls += src.count("\n", j)
                    j = n
                    break
                step = o + 2 if 0 <= o < c else c + 2
                nls += src.count("\n", j, step)
                depth += 1 if 0 <= o < c else -1
                j = step
            out.append("\n" * nls if nls else " ")
            i = j
        elif 0 < nxt < n - 1 and src[nxt - 1] == "'" and src[nxt + 1] == "'":
            out.append('"')
            i = nxt + 1
        else:
            j, nls = nxt + 1, 0
            while j < n:
                if src[j] == "\\":
                    if j + 1 < n and src[j + 1] == "\n":
                        nls += 1
                    j += 2
                elif src[j] == '"':
                    j += 1
                    break
                else:
                    if src[j] == "\n":
                        nls += 1
                    j += 1
            out.append('""' + "\n" * nls)
            i = j
    return "".join(out)


def _is_ident_ch(ch: str) -> bool:
    return ch.isalnum() or ch in "_'"


def _truncate_signature(raw_sig: str, max_len: int = 512) -> str:
    depth, n, end = 0, len(raw_sig), len(raw_sig)
    for i, ch in enumerate(raw_sig):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == ":" and raw_sig[i + 1 : i + 2] == "=":
                end = i
                break
            if ch == "|" and (i == 0 or raw_sig[i - 1].isspace()):
                arrow, assign = raw_sig.find("=>", i + 1), raw_sig.find(":=", i + 1)
                if arrow >= 0 and (assign < 0 or arrow < assign):
                    if not re.search(r"[≤≥≠=<>→↔∀∃∈⊆∧∨]|\b(?:fun|match|with|by)\b", raw_sig[i + 1 : arrow]):
                        end = i
                        break
            if ch == "w" and raw_sig.startswith("where", i):
                if (i == 0 or not _is_ident_ch(raw_sig[i - 1])) and (i + 5 >= n or not _is_ident_ch(raw_sig[i + 5])):
                    end = i
                    break
            if ch == "d" and raw_sig.startswith("deriving", i):
                if (i == 0 or raw_sig[i - 1].isspace()) and (i + 8 >= n or raw_sig[i + 8].isspace()):
                    end = i
                    break
    compact = " ".join(raw_sig[:end].replace("\t", " ").split())
    if len(compact) > max_len:
        return compact[: max_len - 1].rstrip() + "…"
    return compact


def _extract_header_imports(masked: str) -> list[str]:
    end = min((pos + 1 for mk in _HEADER_STOP_MARKERS if (pos := masked.find(mk)) >= 0), default=len(masked))
    out: list[str] = []
    seen: set[str] = set()
    for m in _IMPORT_RE.finditer(masked, 0, end):
        for tok in m.group(1).split():
            norm = _normalize_fqn(tok)
            if norm and norm not in seen:
                seen.add(norm)
                out.append(norm)
    return out


def _pop_scope_end(scopes: list[Any], ns_segments: list[str], end_raw: str | None) -> None:
    if not scopes:
        return
    if not end_raw:
        scopes.pop()
    else:
        rem = _split_lean_name(end_raw)
        while scopes and rem:
            top = scopes[-1]
            tag, segs = top[0], top[1]
            if tag == "mut":
                scopes.pop()
            elif not segs:
                scopes.pop()
                break
            elif len(segs) <= len(rem) and rem[-len(segs) :] == segs:
                rem = rem[: -len(segs)]
                scopes.pop()
            elif len(segs) > len(rem) and segs[-len(rem) :] == rem:
                scopes[-1] = (tag, segs[: -len(rem)], *top[2:])
                break
            else:
                scopes.pop()
                break
    ns_segments.clear()
    for entry in scopes:
        if entry[0] == "ns_root":
            ns_segments.clear()
        elif entry[0] == "ns":
            ns_segments.extend(entry[1])


def _qualify_lean_name(raw_name: str, ns_segments: Sequence[str]) -> str:
    segs = _split_lean_name(raw_name)
    is_root = raw_name.startswith(("_root_.", "«_root_».")) or segs[:1] == ["_root_"]
    if segs[:1] == ["_root_"]:
        segs = segs[1:]
    if not segs:
        return ""
    return ".".join(segs if is_root else (*ns_segments, *segs))


def _gather_sig_lines(masked: str, first: str, end_pos: int, cur_line: int, max_lines: int = 24) -> list[str]:
    chunks = [first]
    has_where = bool(re.search(r"\bwhere\b", first))
    n, pos = len(masked), end_pos
    if ":=" not in first and not has_where:
        for _ in range(max_lines):
            if pos >= n or masked[pos] != "\n":
                break
            nl = masked.find("\n", pos + 1)
            nxt_end = n if nl < 0 else nl
            stripped = masked[pos + 1 : nxt_end].strip()
            if not stripped or _NEXT_CMD_LINE_RE.match(stripped):
                break
            chunks.append(stripped)
            pos = nxt_end
            if re.search(r"\bwhere\b", stripped):
                break
            if ":=" in stripped or (stripped.startswith("|") and "=>" in stripped):
                break
    return chunks


def _extract_docstring_tokens(lines: list[str], lineno: int, max_tokens: int = 12) -> str:
    idx = lineno - 2
    steps = 0
    while idx >= 0 and steps < 5:
        st = lines[idx].strip()
        if not st or st.startswith("@[") or st in {"public", "noncomputable", "protected", "scoped"}:
            idx -= 1
            steps += 1
            continue
        break
    if idx < 0 or not lines[idx].rstrip().endswith("-/"):
        return ""
    start = -1
    for k in range(idx, max(-1, idx - 16), -1):
        ls = lines[k].lstrip()
        if ls.startswith("/--"):
            start = k
            break
        if ls.startswith("/-!"):
            return ""
    if start < 0:
        return ""
    snippet = " ".join(lines[start : min(idx + 1, start + 6)])
    snippet = snippet.strip()
    if snippet.startswith("/--"):
        snippet = snippet[3:]
    if snippet.endswith("-/"):
        snippet = snippet[:-2]
    words: list[str] = []
    seen: set[str] = set()
    for m in _DOC_WORD_RE.finditer(snippet):
        w = m.group(0).lower()
        if len(w) >= 4 and w not in _DOC_STOPWORDS and w not in seen:
            seen.add(w)
            words.append(w)
            if len(words) >= max_tokens:
                break
    return " ".join(words)


def _extract_proof_body_after_decl(
    raw_lines: list[str],
    masked_lines: list[str],
    start_line_1: int,
    max_body_lines: int = 12,
) -> tuple[str, int, str]:
    """Extract clean tactic proof body (`by ...`) after top-level `:=` for a theorem/lemma, if 1..12 lines and <= 600 chars."""
    n = len(raw_lines)
    idx0 = start_line_1 - 1
    if idx0 < 0 or idx0 >= n:
        return "", 0, ""

    end_idx = idx0 + 1
    limit_idx = min(n, idx0 + 25)
    while end_idx < limit_idx:
        ml = masked_lines[end_idx]
        if _NEXT_CMD_LINE_RE.match(ml.lstrip()):
            break
        end_idx += 1

    masked_block = "\n".join(masked_lines[idx0:end_idx])
    raw_block = "\n".join(raw_lines[idx0:end_idx])
    # Find depth-0 `:=` in masked_block
    depth = 0
    assign_pos = -1
    i = 0
    mb_len = len(masked_block)
    while i < mb_len - 1:
        ch = masked_block[i]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and masked_block[i : i + 2] == ":=":
            assign_pos = i
            break
        i += 1
    if assign_pos < 0:
        return "", 0, ""

    body_masked = masked_block[assign_pos + 2 :].strip()
    if not body_masked or _FORBIDDEN_PROOF_RE.search(body_masked):
        return "", 0, ""

    body_raw = raw_block[assign_pos + 2 :].strip()
    if not body_raw.startswith("by") or len(body_raw) > 600:
        return "", 0, ""
    body_lines = [ln for ln in body_raw.splitlines() if ln.strip()]
    if not body_lines or len(body_lines) > max_body_lines:
        return "", 0, ""

    tactics = []
    seen_t: set[str] = set()
    for m in _TACTIC_RE.finditer(body_masked):
        t = m.group(1)
        if t not in seen_t:
            seen_t.add(t)
            tactics.append(t)
    return body_raw, len(body_lines), " ".join(tactics)


def _infer_topics(layer: str, rel_parts: tuple[str, ...]) -> tuple[str, str]:
    if layer == "PaperLib" and len(rel_parts) >= 3:
        return rel_parts[0], rel_parts[1]
    if layer == "PaperLib" and len(rel_parts) == 2:
        return rel_parts[0], ""
    if len(rel_parts) >= 2:
        return rel_parts[0], rel_parts[1]
    if len(rel_parts) == 1:
        return rel_parts[0], ""
    return layer, ""


def parse_lean_file_full(
    file_path: Path,
    layer: str,
    root_dir: Path,
    *,
    module_prefix: str | None = None,
    extract_proofs: bool = True,
    force_purity: str | None = None,
    paper_id: str = "",
    arxiv_cats: str = "",
    max_decls: int | None = None,
    max_proofs: int = 8,
) -> dict[str, Any]:
    """Parse one Lean file into header imports, public decls, megatheorem status, and candidate proof patterns."""
    try:
        src = file_path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return {"imports": [], "decls": [], "proofs": [], "has_mega": False, "has_mega_cor": False, "has_custom_ax": False}

    masked = strip_comments_and_strings(src)
    imports = _extract_header_imports(masked)
    rel = file_path.relative_to(root_dir)
    rel_parts = rel.parts
    if layer == "Paper":
        # Papers/arxiv_2601_00032/Section1.lean -> Papers.arxiv_2601_00032.Section1
        module = ".".join(rel.with_suffix("").parts)
    else:
        mod_root = module_prefix or layer
        module = ".".join((mod_root, *rel.with_suffix("").parts))
    topic_l1, topic_l2 = _infer_topics(layer, rel_parts)

    root_pub = not bool(_MODULE_KW_RE.match(masked))
    scopes: list[tuple[str, list[str], bool]] = []
    ns_segments: list[str] = []

    def _vis(mod_str: str) -> bool:
        smods = set(_MOD_TOKEN_RE.findall(mod_str))
        if smods & {"private", "meta"}:
            return False
        if "public" in smods:
            return True
        return scopes[-1][2] if scopes else root_pub

    raw_lines = src.splitlines()
    masked_lines = masked.splitlines()
    has_doc = "/--" in src

    decls: list[tuple[Any, ...]] = []
    proofs: list[tuple[Any, ...]] = []
    has_mega = False
    has_mega_cor = False
    has_custom_ax = False

    last_pos, cur_line = 0, 1
    for m in _COMMAND_RE.finditer(masked):
        cur_line += masked.count("\n", last_pos, m.start())
        last_pos = m.start()
        cur_pub = scopes[-1][2] if scopes else root_pub

        if (ns_name := m.group("ns_name")) is not None:
            segs = _split_lean_name(ns_name)
            if segs == ["_root_"]:
                scopes.append(("ns_root", [], cur_pub))
                ns_segments.clear()
            elif segs:
                segs = segs[1:] if segs[0] == "_root_" else segs
                scopes.append(("ns", segs, cur_pub))
                ns_segments.extend(segs)
        elif (sec_mods := m.group("sec_mods")) is not None:
            sraw = m.group("sec_name") or ""
            scopes.append(("sec", _split_lean_name(sraw) if sraw else [], _vis(sec_mods)))
        elif (mut_mods := m.group("mutual")) is not None:
            scopes.append(("mut", [], _vis(mut_mods)))
        elif (kind := m.group("kind")) is None:
            _pop_scope_end(scopes, ns_segments, m.group("end_name"))
        else:
            attrs = m.group("attrs") or ""
            mods_raw = m.group("mods") or ""
            mods = set(_MOD_TOKEN_RE.findall(mods_raw))
            raw_name = m.group("name") or ""
            is_mega_cmd = kind == "megatheorem" or "megatheorem" in attrs and "megatheorem_corollary" not in attrs
            is_mega_cor = "megatheorem_corollary" in attrs
            is_mega_ax = kind == "axiom" and raw_name.endswith(".megatheoremAx")
            if is_mega_cmd or is_mega_ax:
                has_mega = True
            if is_mega_cor:
                has_mega_cor = True
            if kind == "axiom" and not is_mega_ax and layer in ("PaperLib", "Paper"):
                has_custom_ax = True

            # Include public decls and explicit megatheorems/axioms
            if (mods & {"private", "local", "meta"}) and not (is_mega_cmd or is_mega_ax):
                continue
            if kind != "megatheorem" and kind != "axiom" and "public" not in mods and not cur_pub:
                continue

            if max_decls is not None and len(decls) >= max_decls and not (is_mega_cmd or is_mega_ax):
                continue

            norm_kind = (
                "def" if kind == "irreducible_def"
                else ("instance" if kind.startswith("instance") else kind)
            )
            fqn = _qualify_lean_name(raw_name, ns_segments)
            if not fqn:
                continue
            short_name = fqn.rsplit(".", 1)[-1]
            chunks = _gather_sig_lines(masked, m.group("rest") or "", m.end(), cur_line, 24)
            sig = _truncate_signature(" ".join(chunks), max_len=280)
            doc_kw = _extract_docstring_tokens(raw_lines, cur_line) if has_doc else ""
            toks = normalize_math_tokens(f"{fqn} {sig} {doc_kw}", max_tokens=28)

            if is_mega_cmd or is_mega_ax:
                decl_purity = "MEGATHEOREM"
            elif is_mega_cor:
                decl_purity = "MEGATHEOREM_COROLLARY"
            elif kind == "axiom":
                decl_purity = "AXIOM"
            elif force_purity is not None:
                decl_purity = force_purity
            else:
                decl_purity = "PURE"

            decls.append(
                (
                    layer,
                    norm_kind,
                    short_name,
                    fqn,
                    module,
                    str(file_path),
                    cur_line,
                    sig,
                    toks,
                    decl_purity,
                    topic_l1,
                    topic_l2,
                    paper_id,
                    arxiv_cats,
                )
            )

            if (
                extract_proofs
                and len(proofs) < max_proofs
                and decl_purity == "PURE"
                and norm_kind in ("theorem", "lemma")
            ):
                pbody, lcnt, tactics = _extract_proof_body_after_decl(raw_lines, masked_lines, cur_line)
                if pbody and lcnt >= 1:
                    sig_toks = normalize_math_tokens(f"{fqn} {sig} {doc_kw}", max_tokens=24)
                    proofs.append(
                        (
                            layer,
                            fqn,
                            module,
                            str(file_path),
                            cur_line,
                            " ".join(imports[:12]),
                            sig,
                            sig_toks,
                            tactics,
                            pbody,
                            lcnt,
                            arxiv_cats,
                        )
                    )

    return {
        "module": module,
        "imports": imports,
        "decls": decls,
        "proofs": proofs,
        "has_mega": has_mega,
        "has_mega_cor": has_mega_cor,
        "has_custom_ax": has_custom_ax,
    }


def _parse_library_batch(args: tuple[Any, ...]) -> list[dict[str, Any]]:
    if len(args) == 6:
        layer, module_prefix, root_str, files, extract_proofs, force_purity = args
    else:
        layer, module_prefix, root_str, files, extract_proofs = args
        force_purity = None
    root_dir = Path(root_str)
    out: list[dict[str, Any]] = []
    for fp_str in files:
        out.append(
            parse_lean_file_full(
                Path(fp_str),
                layer,
                root_dir,
                module_prefix=module_prefix,
                extract_proofs=extract_proofs,
                force_purity=force_purity,
                max_decls=None,
                max_proofs=8,
            )
        )
    return out


_QUICK_TAINT_HINT_RE = re.compile(r"\b(?:megatheorem|megatheorem_corollary|axiom)\b")


def _quick_scan_imports_and_taint(file_path: Path, root_dir: Path) -> dict[str, Any]:
    """Fast header-import & megatheorem/axiom scan without full declaration indexing."""
    try:
        src = file_path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return {"imports": [], "decls": [], "proofs": [], "has_mega": False, "has_mega_cor": False, "has_custom_ax": False}
    header_masked = strip_comments_and_strings(src[:16384])
    imports = _extract_header_imports(header_masked)
    has_mega = False
    has_mega_cor = False
    has_custom_ax = False
    if _QUICK_TAINT_HINT_RE.search(src):
        masked = strip_comments_and_strings(src) if len(src) > 16384 else header_masked
        for m in _COMMAND_RE.finditer(masked):
            kind = m.group("kind")
            if not kind:
                continue
            attrs = m.group("attrs") or ""
            raw_name = m.group("name") or ""
            is_mega_cmd = kind == "megatheorem" or ("megatheorem" in attrs and "megatheorem_corollary" not in attrs)
            is_mega_cor = "megatheorem_corollary" in attrs
            is_mega_ax = kind == "axiom" and raw_name.endswith(".megatheoremAx")
            if is_mega_cmd or is_mega_ax:
                has_mega = True
            if is_mega_cor:
                has_mega_cor = True
            if kind == "axiom" and not is_mega_ax:
                has_custom_ax = True
    return {
        "imports": imports,
        "decls": [],
        "proofs": [],
        "has_mega": has_mega,
        "has_mega_cor": has_mega_cor,
        "has_custom_ax": has_custom_ax,
    }


# --- Fast Zero-Dependency formalization.yaml Parser ---
def _unquote_yaml_scalar(val: str) -> str:
    s = val.strip()
    if len(s) >= 2 and ((s[0] == '"' and s[-1] == '"') or (s[0] == "'" and s[-1] == "'")):
        inner = s[1:-1]
        if s[0] == '"':
            inner = inner.replace('\\"', '"').replace("\\\\", "\\")
        return inner
    return s


def parse_formalization_yaml_light(yaml_text: str) -> dict[str, Any]:
    """Fast stdlib parser extracting key fields from Formal Papers formalization.yaml v0.4."""
    res: dict[str, Any] = {
        "project_name": "",
        "description": "",
        "title": "",
        "authors": [],
        "year": None,
        "arxiv": "",
        "license": "",
        "arxiv_cats": [],
        "axioms": [],
        "sorry_count": 0,
        "sorry_in_definitions": 0,
        "divergences": "",
        "review_notes": "",
    }
    section = ""
    sublist_key = ""
    for raw_ln in yaml_text.splitlines():
        if not raw_ln.strip() or raw_ln.lstrip().startswith("#"):
            continue
        indent = len(raw_ln) - len(raw_ln.lstrip(" "))
        s = raw_ln.strip()
        if indent == 0:
            sublist_key = ""
            if s.endswith(":"):
                section = s[:-1].strip()
            elif ":" in s:
                section = ""
            continue
        if s.startswith("- "):
            item = _unquote_yaml_scalar(s[2:].strip())
            if section == "sources" and item.startswith("title:"):
                res["title"] = _unquote_yaml_scalar(item[6:])
                sublist_key = ""
            elif sublist_key == "authors" and section == "sources":
                res["authors"].append(item)
            elif sublist_key == "arxiv" and section == "classification":
                if item and item not in res["arxiv_cats"]:
                    res["arxiv_cats"].append(item)
            elif sublist_key == "axioms" and section == "status":
                if item and item not in res["axioms"]:
                    res["axioms"].append(item)
            continue
        if ":" in s:
            k, v = s.split(":", 1)
            k = k.strip()
            v = v.strip()
            if not v:
                sublist_key = k
                continue
            sublist_key = ""
            uv = _unquote_yaml_scalar(v)
            if section == "project":
                if k == "name":
                    res["project_name"] = uv
                elif k == "description":
                    res["description"] = uv
            elif section == "sources":
                if k == "title" and not res["title"]:
                    res["title"] = uv
                elif k == "year" and res["year"] is None:
                    try:
                        res["year"] = int(uv)
                    except ValueError:
                        pass
                elif k == "arxiv" and not res["arxiv"]:
                    res["arxiv"] = uv
                elif k == "license" and not res["license"]:
                    res["license"] = uv
                elif k == "venue":
                    # e.g. "arXiv cs.CG (2026)" or "arXiv math.RA (2025)"
                    for cat in re.findall(r"\b(?:math|cs|physics|quant-ph|math-ph|cond-mat|hep-th|hep-ph|stat|nlin)(?:\.[A-Za-z-]+)?\b", uv):
                        if cat not in res["arxiv_cats"]:
                            res["arxiv_cats"].append(cat)
            elif section == "status":
                if k == "sorry_count":
                    try:
                        res["sorry_count"] = int(uv)
                    except ValueError:
                        pass
                elif k == "sorry_in_definitions":
                    try:
                        res["sorry_in_definitions"] = int(uv)
                    except ValueError:
                        pass
            elif section == "fidelity" and k == "divergences":
                res["divergences"] = uv
            elif section == "review" and k == "notes":
                res["review_notes"] = uv
    return res


_BOILERPLATE_DIV_RE = re.compile(
    r"^(?:none\.?|n/?a\.?|no\s+(?:known\s+)?(?:divergences?|discrepancies|issues)\.?"
    r"|see\s+readme(?:\.md)?(?:\s*#?[a-z0-9_-]*|\s*\([^)]*\))?\.?)$",
    re.IGNORECASE,
)
_NOTES_NONE_RE = re.compile(
    r"^(?:none\b|no\s+(?:mathematical\s+)?(?:discrepancies|divergences|errata|issues|modifications)\s+"
    r"(?:were\s+)?(?:found|encountered|identified|recorded|noted))",
    re.IGNORECASE,
)
_NOTES_REAL_DIV_RE = re.compile(
    r"\b(?:counterexamples?|errat(?:um|a)|discrepanc(?:y|ies)|false\s+as\s+stated|"
    r"fails?\s+as\s+(?:literally\s+)?stated|sign\s+error|typo|missing\s+(?:hypothesis|assumption|condition)|"
    r"amended\s+(?:theorem|statement)|corrected\s+(?:statement|theorem|formula)|disproved)\b",
    re.IGNORECASE,
)


def _extract_readme_notes(readme_path: Path) -> tuple[bool, str]:
    if not readme_path.is_file():
        return False, ""
    try:
        txt = readme_path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return False, ""
    m = re.search(
        r"^##\s+Formalization\s+Notes[ \t]*(?:\r?\n|$)(.*)$",
        txt,
        flags=re.MULTILINE | re.DOTALL | re.IGNORECASE,
    )
    if not m:
        has_div = bool(re.search(r"\b(?:errat(?:um|a)|counterexamples?|discrepanc(?:y|ies))\b", txt, re.IGNORECASE))
        return has_div, ""
    notes_body = m.group(1).strip()
    # Stop at next top-level `## ` if any
    m_next = re.search(r"^##\s+(?!#)", notes_body, flags=re.MULTILINE)
    if m_next:
        notes_body = notes_body[: m_next.start()].strip()
    excerpt = re.sub(r"\s+", " ", notes_body)[:1200]
    if not notes_body or _NOTES_NONE_RE.match(notes_body):
        return False, excerpt
    has_div = bool(_NOTES_REAL_DIV_RE.search(notes_body))
    return has_div, excerpt


def _parse_paper_batch(args: tuple[list[tuple[str, str, str]], set[str]]) -> dict[str, Any]:
    paper_dirs, tainted_paperlib_mods = args
    paper_rows: list[tuple[Any, ...]] = []
    decl_rows: list[tuple[Any, ...]] = []
    proof_rows: list[tuple[Any, ...]] = []

    for repo_name, rel_path, dir_str in paper_dirs:
        pdir = Path(dir_str)
        yaml_fp = pdir / "formalization.yaml"
        if not yaml_fp.is_file():
            continue
        meta = parse_formalization_yaml_light(yaml_fp.read_text(encoding="utf-8", errors="replace"))
        paper_id = f"{repo_name}/{rel_path}"
        arxiv_id = meta["arxiv"] or (rel_path.split("/", 1)[-1] if rel_path.startswith("arxiv/") else "")
        arxiv_cats_list = meta["arxiv_cats"]
        arxiv_cats = " ".join(arxiv_cats_list)
        axioms_list = meta["axioms"]
        extra_axioms = [a for a in axioms_list if a not in STANDARD_AXIOMS]
        sorry_cnt = int(meta["sorry_count"] or 0) + int(meta["sorry_in_definitions"] or 0)

        has_div, notes_excerpt = _extract_readme_notes(pdir / "README.md")
        if meta["divergences"] and not _BOILERPLATE_DIV_RE.match(meta["divergences"]):
            has_div = True

        lean_files = list(pdir.glob("Papers/**/*.lean"))
        if not lean_files:
            lean_files = [
                lf for lf in pdir.rglob("*.lean")
                if ".lake" not in lf.parts and "lakefile" not in lf.name
            ]
        lean_files.sort(key=lambda p: (0 if "main" in p.stem.lower() else 1, len(p.parts), str(p)))

        all_pl_imports: list[str] = []
        seen_pl: set[str] = set()
        imports_tainted = False

        # First pass to collect PaperLib imports and determine paper purity (capped per paper for speed & DB compactness)
        parsed_files: list[dict[str, Any]] = []
        # Preliminary purity from formalization.yaml
        prelim_purity = "PURE"
        if sorry_cnt > 0:
            prelim_purity = "SORRY"
        elif extra_axioms:
            prelim_purity = "MEGATHEOREM"

        cap_decls = 25
        cap_proofs = 6
        paper_decls_collected = 0
        paper_proofs_collected = 0

        for lf in lean_files:
            rem_decls = max(0, cap_decls - paper_decls_collected)
            rem_proofs = max(0, cap_proofs - paper_proofs_collected)
            if rem_decls > 0 or (prelim_purity == "PURE" and rem_proofs > 0):
                pf = parse_lean_file_full(
                    lf,
                    "Paper",
                    pdir,
                    extract_proofs=(prelim_purity == "PURE" and rem_proofs > 0),
                    force_purity=None,
                    paper_id=paper_id,
                    arxiv_cats=arxiv_cats,
                    max_decls=rem_decls,
                    max_proofs=rem_proofs,
                )
                paper_decls_collected += len(pf["decls"])
                paper_proofs_collected += len(pf["proofs"])
            else:
                pf = _quick_scan_imports_and_taint(lf, pdir)
            for imp in pf["imports"]:
                if imp.startswith("PaperLib.") or imp.startswith("TauCeti."):
                    if imp not in seen_pl:
                        seen_pl.add(imp)
                        all_pl_imports.append(imp)
                if imp in tainted_paperlib_mods:
                    imports_tainted = True
            if pf["has_mega"] or pf["has_mega_cor"]:
                imports_tainted = True
            if pf["has_custom_ax"] and prelim_purity == "PURE":
                prelim_purity = "AXIOM"
            parsed_files.append(pf)

        has_custom_ax = any(pf["has_custom_ax"] for pf in parsed_files)
        if sorry_cnt > 0:
            purity = "SORRY"
        elif extra_axioms:
            purity = "MEGATHEOREM"
        elif has_custom_ax:
            purity = "AXIOM"
        elif imports_tainted:
            purity = "MEGATHEOREM_COROLLARY"
        else:
            purity = "PURE"

        decl_cnt = 0
        decl_override = "MEGATHEOREM_COROLLARY" if purity == "MEGATHEOREM" else purity
        for pf in parsed_files:
            for d in pf["decls"]:
                # Override decl purity if paper itself is tainted (never promote ordinary decls to MEGATHEOREM)
                if purity != "PURE" and d[9] == "PURE":
                    d_fixed = (*d[:9], decl_override, *d[10:])
                    decl_rows.append(d_fixed)
                else:
                    decl_rows.append(d)
                decl_cnt += 1
            if purity == "PURE":
                proof_rows.extend(pf["proofs"])

        mega_cnt = len(extra_axioms)
        paper_rows.append(
            (
                paper_id,
                repo_name,
                rel_path,
                meta["title"] or meta["project_name"] or paper_id,
                ", ".join(meta["authors"]),
                meta["year"],
                arxiv_id,
                arxiv_cats,
                meta["license"],
                json.dumps(axioms_list),
                purity,
                mega_cnt,
                sorry_cnt,
                " ".join(all_pl_imports),
                1 if has_div else 0,
                notes_excerpt,
                decl_cnt,
            )
        )
    return {"papers": paper_rows, "decls": decl_rows, "proofs": proof_rows}


# --- Build Pipeline ---
def _strip_html_md(raw: str) -> str:
    txt = re.sub(r"<[^>]+>", "", raw or "")
    txt = txt.replace("&emsp;", " ").replace("&gt;", ">").replace("&lt;", "<").replace("&amp;", "&")
    return re.sub(r"\s+", " ", txt).strip()


def _parse_oai_catalog(oai_root: Path) -> tuple[list[dict[str, Any]], dict[str, str]]:
    """Parse OpenAI math `CONTENTS.md`, `lean/formalization.yaml`, `lean/docs/`, and `ComparatorChallenges/`.

    Returns `(catalog_entries, oai_mod_prefix_to_paper_id)` where every manuscript is tagged `UNREVIEWED_OAI`.
    """
    lean_dir = oai_root / "lean"
    comp_dir = lean_dir / "ComparatorChallenges"
    docs_dir = lean_dir / "docs"

    comp_map: dict[str, dict[str, Any]] = {}
    if comp_dir.is_dir():
        for jp in sorted(comp_dir.glob("*.json")):
            try:
                comp_map[jp.stem] = json.loads(jp.read_text(encoding="utf-8", errors="replace"))
            except Exception:
                continue

    # Map preprint slug -> metadata dict
    by_rel_dir: dict[str, dict[str, Any]] = {}
    mod_prefix_to_paper: dict[str, str] = {}

    def _ensure_entry(rel_dir: str, title: str = "") -> dict[str, Any]:
        norm_rel = rel_dir.strip("/")
        if norm_rel not in by_rel_dir:
            by_rel_dir[norm_rel] = {
                "paper_id": f"openai-math/{norm_rel}",
                "rel_path": norm_rel,
                "title": title or norm_rel.rsplit("/", 1)[-1],
                "family_id": "",
                "family_title": "",
                "abstract": "",
                "doc_rel": "",
                "modules": [],
                "decls": [],
                "comparator_configs": [],
            }
        elif title and (not by_rel_dir[norm_rel]["title"] or by_rel_dir[norm_rel]["title"] == norm_rel.rsplit("/", 1)[-1]):
            by_rel_dir[norm_rel]["title"] = title
        return by_rel_dir[norm_rel]

    def _register_mod(entry: dict[str, Any], mod: str, decl: str = "", comp_cfg: str = "") -> None:
        if mod and mod not in entry["modules"]:
            entry["modules"].append(mod)
        if decl and decl not in entry["decls"]:
            entry["decls"].append(decl)
        if comp_cfg and comp_cfg not in entry["comparator_configs"]:
            entry["comparator_configs"].append(comp_cfg)
        parts = mod.split(".")
        if len(parts) >= 3 and parts[0] == "OAI":
            for plen in (4, 3):
                if len(parts) >= plen:
                    mod_prefix_to_paper.setdefault(".".join(parts[:plen]), entry["paper_id"])
            mod_prefix_to_paper.setdefault(".".join(parts[:3]), entry["paper_id"])

    # 1. Parse CONTENTS.md (736 manuscripts in ~373 families)
    contents_fp = oai_root / "CONTENTS.md"
    if contents_fp.is_file():
        c_txt = contents_fp.read_text(encoding="utf-8", errors="replace")
        cur_fam_id = ""
        cur_fam_title = ""
        cur_doc_rel = ""
        for blk in re.findall(r"<tbody><tr>\s*<td>(.*?)</td>\s*</tr></tbody>", c_txt, flags=re.S):
            m_fam = re.match(r"\s*\*\*(\d+)\.\s*(.*?)\*\*\s*(.*)", blk, flags=re.S)
            if m_fam:
                cur_fam_id = m_fam.group(1).strip()
                cur_fam_title = _strip_html_md(m_fam.group(2))
                m_doc = re.search(r"\((lean/docs/[^)]+\.md)\)", blk)
                cur_doc_rel = m_doc.group(1).strip() if m_doc else ""
                continue
            m_p = re.search(r"\[([^\]]+)\]\((preprints/([^/\s)]+)/[^)]+)\)(.*)", blk, flags=re.S)
            if m_p:
                p_title = _strip_html_md(m_p.group(1))
                rel_dir = f"preprints/{m_p.group(3).strip()}"
                abstract = _strip_html_md(m_p.group(4))
                ent = _ensure_entry(rel_dir, title=p_title)
                if cur_fam_id and not ent["family_id"]:
                    ent["family_id"] = cur_fam_id
                    ent["family_title"] = cur_fam_title
                if cur_doc_rel and not ent["doc_rel"]:
                    ent["doc_rel"] = cur_doc_rel
                if abstract and not ent["abstract"]:
                    ent["abstract"] = abstract

    # 2. Link lean/docs/*.md -> ComparatorChallenges/*.json -> OAI modules
    if docs_dir.is_dir():
        for doc_fp in sorted(docs_dir.glob("*.md")):
            doc_txt = doc_fp.read_text(encoding="utf-8", errors="replace")
            doc_rel = f"lean/docs/{doc_fp.name}"
            slugs = sorted(set(re.findall(r"preprints/([^/\s)]+)/", doc_txt)))
            comp_stems = re.findall(r"ComparatorChallenges/([A-Za-z0-9_.-]+)\.lean", doc_txt)
            target_entries = [by_rel_dir[f"preprints/{sl}"] for sl in slugs if f"preprints/{sl}" in by_rel_dir]
            if not target_entries:
                target_entries = [e for e in by_rel_dir.values() if e.get("doc_rel") == doc_rel]
            for stem in comp_stems:
                cj = comp_map.get(stem)
                if not cj:
                    continue
                sol_mod = str(cj.get("solution_module") or "").strip()
                thms = [str(t) for t in (cj.get("theorem_names") or []) if t]
                for ent in target_entries:
                    _register_mod(ent, sol_mod, decl=(thms[0] if thms else ""), comp_cfg=f"ComparatorChallenges/{stem}.json")

    # 3. Parse lean/formalization.yaml sources & main_results
    fy_fp = lean_dir / "formalization.yaml"
    if fy_fp.is_file():
        fy_txt = fy_fp.read_text(encoding="utf-8", errors="replace")
        sec = ""
        cur_src_title = ""
        cur_comp_cfg = ""
        cur_decl = ""
        for raw_ln in fy_txt.splitlines():
            s = raw_ln.strip()
            if not s or s.startswith("#"):
                continue
            indent = len(raw_ln) - len(raw_ln.lstrip(" "))
            if indent == 0 and s.endswith(":"):
                sec = s[:-1].strip()
                cur_src_title = ""
                cur_comp_cfg = ""
                cur_decl = ""
                continue
            if sec == "sources":
                if s.startswith("- title:"):
                    cur_src_title = _unquote_yaml_scalar(s.split(":", 1)[1])
                elif s.startswith("id:"):
                    raw_id = _unquote_yaml_scalar(s.split(":", 1)[1])
                    m_pre = re.search(r"(preprints/[^/\s]+)/", raw_id)
                    if m_pre:
                        _ensure_entry(m_pre.group(1), title=cur_src_title)
            elif sec == "status":
                if s.startswith("- comparator_config:"):
                    cur_comp_cfg = _unquote_yaml_scalar(s.split(":", 1)[1])
                    cur_decl = ""
                elif s.startswith("declaration:"):
                    cur_decl = _unquote_yaml_scalar(s.split(":", 1)[1])
                elif s.startswith("file:"):
                    f_rel = _unquote_yaml_scalar(s.split(":", 1)[1])
                    if f_rel.startswith("OAI/") and f_rel.endswith(".lean"):
                        mod = f_rel[:-5].replace("/", ".")
                        stem = Path(cur_comp_cfg).stem if cur_comp_cfg else ""
                        # Attach to matching doc/entry if known via ComparatorChallenges or slug overlap
                        if stem:
                            for ent in by_rel_dir.values():
                                if f"ComparatorChallenges/{stem}.json" in ent["comparator_configs"]:
                                    _register_mod(ent, mod, decl=cur_decl, comp_cfg=cur_comp_cfg)

    return list(by_rel_dir.values()), mod_prefix_to_paper


def _collect_lean_files(root_dir: Path) -> list[str]:
    if not root_dir.is_dir():
        return []
    return sorted(str(p) for p in root_dir.rglob("*.lean"))


def _chunked(seq: list[Any], chunk_size: int) -> list[list[Any]]:
    return [seq[i : i + chunk_size] for i in range(0, len(seq), chunk_size)]


def build_index(
    *,
    db_path: str | Path | None = None,
    formal_papers_dir: str | Path | None = None,
    corpus_dir: str | Path | None = None,
    hub_dir: str | Path | None = None,
    oai_math_dir: str | Path | None = None,
    workers: int = 12,
    skip_mathlib: bool = False,
    skip_papers: bool = False,
    skip_oai: bool = False,
) -> dict[str, Any]:
    t0 = time.monotonic()
    paths = resolve_paths(db_path, formal_papers_dir, corpus_dir, hub_dir, oai_math_dir)
    out_db = paths["db"]
    out_db.parent.mkdir(parents=True, exist_ok=True)
    tmp_db = out_db.with_suffix(".sqlite.building")
    if tmp_db.exists():
        tmp_db.unlink()

    fp_dir = paths["formal_papers"]
    resolved_hub_dir = paths["hub"]
    cp_dir = paths["corpus"]
    oai_dir = paths["openai_math"]

    layer_dirs: list[tuple[str, str, Path]] = []
    if not skip_mathlib:
        mathlib_src = resolved_hub_dir / ".lake" / "packages" / "mathlib" / "Mathlib"
        if not mathlib_src.is_dir():
            mathlib_src = fp_dir / ".lake" / "packages" / "mathlib" / "Mathlib"
        if mathlib_src.is_dir():
            layer_dirs.append(("Mathlib", "Mathlib", mathlib_src))
    for sub in ("Physlib", "QuantumInfo"):
        p_src = resolved_hub_dir / ".lake" / "packages" / "Physlib" / sub
        if p_src.is_dir():
            layer_dirs.append(("Physlib", sub, p_src))
    for l_name, rel_pkg in (
        ("TauCeti", fp_dir / ".lake" / "packages" / "TauCeti" / "TauCeti"),
        ("Cslib", fp_dir / ".lake" / "packages" / "cslib" / "Cslib"),
        ("CslibFrontier", fp_dir / ".lake" / "packages" / "cslib-frontier" / "CslibFrontier"),
        ("PaperLib", fp_dir / "PaperLib"),
    ):
        if rel_pkg.is_dir():
            layer_dirs.append((l_name, l_name, rel_pkg))

    conn = sqlite3.connect(str(tmp_db))
    conn.execute("PRAGMA synchronous = OFF")
    conn.execute("PRAGMA journal_mode = MEMORY")
    conn.execute("PRAGMA temp_store = MEMORY")
    conn.execute("PRAGMA cache_size = -512000")

    conn.executescript(
        """
        CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT);

        CREATE TABLE papers (
            paper_id TEXT PRIMARY KEY,
            repo TEXT NOT NULL,
            rel_path TEXT NOT NULL,
            title TEXT NOT NULL,
            authors TEXT NOT NULL,
            year INTEGER,
            arxiv_id TEXT NOT NULL,
            arxiv_cats TEXT NOT NULL,
            license TEXT NOT NULL,
            axioms TEXT NOT NULL,
            purity TEXT NOT NULL,
            megatheorem_count INTEGER NOT NULL,
            sorry_count INTEGER NOT NULL,
            paperlib_imports TEXT NOT NULL,
            has_divergences INTEGER NOT NULL,
            notes_excerpt TEXT NOT NULL,
            decl_count INTEGER NOT NULL
        );

        CREATE TABLE decls (
            id INTEGER PRIMARY KEY,
            layer TEXT NOT NULL,
            kind TEXT NOT NULL,
            name TEXT NOT NULL,
            full_name TEXT NOT NULL,
            module TEXT NOT NULL,
            file_path TEXT NOT NULL,
            line INTEGER NOT NULL,
            signature TEXT NOT NULL,
            tokens TEXT NOT NULL,
            purity TEXT NOT NULL,
            topic_l1 TEXT NOT NULL,
            topic_l2 TEXT NOT NULL,
            paper_id TEXT NOT NULL,
            arxiv_cats TEXT NOT NULL
        );

        CREATE TABLE proof_patterns (
            id INTEGER PRIMARY KEY,
            layer TEXT NOT NULL,
            full_name TEXT NOT NULL,
            module TEXT NOT NULL,
            file_path TEXT NOT NULL,
            line INTEGER NOT NULL,
            imports TEXT NOT NULL,
            signature TEXT NOT NULL,
            sig_tokens TEXT NOT NULL,
            tactics TEXT NOT NULL,
            proof_body TEXT NOT NULL,
            line_count INTEGER NOT NULL,
            arxiv_cats TEXT NOT NULL
        );
        """
    )

    # 1. Parse library layers in parallel
    lib_results: list[dict[str, Any]] = []
    lib_tasks: list[tuple[Any, ...]] = []
    for l_name, mod_prefix, l_root in layer_dirs:
        files = _collect_lean_files(l_root)
        # Keep proof patterns for Physlib, TauCeti, Cslib, CslibFrontier, PaperLib, and Mathlib
        for chunk in _chunked(files, 400):
            lib_tasks.append((l_name, mod_prefix, str(l_root), chunk, True, None))

    max_w = max(1, int(workers))
    with ProcessPoolExecutor(max_workers=max_w) as ex:
        for res_list in ex.map(_parse_library_batch, lib_tasks):
            lib_results.extend(res_list)

    # 2. Propagate megatheorem taint across PaperLib (and library) import DAG
    rev_imports: dict[str, list[str]] = {}
    directly_tainted: set[str] = set()
    for item in lib_results:
        mod = item["module"]
        for imp in item["imports"]:
            rev_imports.setdefault(imp, []).append(mod)
        if item["has_mega"] or item["has_mega_cor"] or item["has_custom_ax"]:
            directly_tainted.add(mod)

    tainted_mods: set[str] = set(directly_tainted)
    dq = deque(directly_tainted)
    while dq:
        cur = dq.popleft()
        for child in rev_imports.get(cur, ()):
            if child not in tainted_mods:
                tainted_mods.add(child)
                dq.append(child)

    # 3. Insert library decls & ONLY PURE proofs (drop proofs from tainted modules)
    decl_batch: list[tuple[Any, ...]] = []
    proof_batch: list[tuple[Any, ...]] = []
    for item in lib_results:
        mod = item["module"]
        is_tainted = mod in tainted_mods
        for d in item["decls"]:
            if is_tainted and d[9] == "PURE":
                d = (*d[:9], "MEGATHEOREM_COROLLARY", *d[10:])
            decl_batch.append(d)
        if not is_tainted:
            proof_batch.extend(item["proofs"])
        if len(decl_batch) >= 25000:
            conn.executemany(
                "INSERT INTO decls (layer,kind,name,full_name,module,file_path,line,signature,tokens,purity,topic_l1,topic_l2,paper_id,arxiv_cats) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                decl_batch,
            )
            decl_batch.clear()
        if len(proof_batch) >= 15000:
            conn.executemany(
                "INSERT INTO proof_patterns (layer,full_name,module,file_path,line,imports,signature,sig_tokens,tactics,proof_body,line_count,arxiv_cats) VALUES (?,?,?,?,?,?,?,?,?,?,?,?)",
                proof_batch,
            )
            proof_batch.clear()

    if decl_batch:
        conn.executemany(
            "INSERT INTO decls (layer,kind,name,full_name,module,file_path,line,signature,tokens,purity,topic_l1,topic_l2,paper_id,arxiv_cats) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            decl_batch,
        )
        decl_batch.clear()
    if proof_batch:
        conn.executemany(
            "INSERT INTO proof_patterns (layer,full_name,module,file_path,line,imports,signature,sig_tokens,tactics,proof_body,line_count,arxiv_cats) VALUES (?,?,?,?,?,?,?,?,?,?,?,?)",
            proof_batch,
        )
        proof_batch.clear()

    # 4. Parse all corpus papers (~24k papers across 42 period repos)
    if not skip_papers and cp_dir.is_dir():
        paper_dirs: list[tuple[str, str, str]] = []
        for repo_dir in sorted(cp_dir.iterdir()):
            if not repo_dir.is_dir() or repo_dir.name.startswith("."):
                continue
            for yaml_fp in repo_dir.rglob("formalization.yaml"):
                pdir = yaml_fp.parent
                rel_p = str(pdir.relative_to(repo_dir))
                paper_dirs.append((repo_dir.name, rel_p, str(pdir)))
        paper_tasks = [(chunk, tainted_mods) for chunk in _chunked(paper_dirs, 250)]
        with ProcessPoolExecutor(max_workers=max_w) as ex:
            for res_dict in ex.map(_parse_paper_batch, paper_tasks):
                if res_dict["papers"]:
                    conn.executemany(
                        "INSERT OR REPLACE INTO papers VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                        res_dict["papers"],
                    )
                if res_dict["decls"]:
                    conn.executemany(
                        "INSERT INTO decls (layer,kind,name,full_name,module,file_path,line,signature,tokens,purity,topic_l1,topic_l2,paper_id,arxiv_cats) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                        res_dict["decls"],
                    )
                if res_dict["proofs"]:
                    conn.executemany(
                        "INSERT INTO proof_patterns (layer,full_name,module,file_path,line,imports,signature,sig_tokens,tactics,proof_body,line_count,arxiv_cats) VALUES (?,?,?,?,?,?,?,?,?,?,?,?)",
                        res_dict["proofs"],
                    )

    # 4B. Parse OpenAI math repository (`OAI` layer & ~736 manuscripts, strictly tagged UNREVIEWED_OAI; ZERO proof_patterns)
    explicit_custom_roots = any(x is not None for x in (formal_papers_dir, corpus_dir, hub_dir))
    effective_skip_oai = bool(skip_oai) or (
        oai_math_dir is None and not os.environ.get("PF_OPENAI_MATH_DIR") and explicit_custom_roots
    )
    oai_lean_src = oai_dir / "lean" / "OAI"
    if not effective_skip_oai and oai_dir.is_dir():
        oai_entries, oai_mod_to_paper = _parse_oai_catalog(oai_dir)
        oai_decl_counts: dict[str, int] = {}
        oai_topics_by_paper: dict[str, set[str]] = {}
        if oai_lean_src.is_dir():
            oai_files = _collect_lean_files(oai_lean_src)
            oai_tasks = [
                ("OAI", "OAI", str(oai_lean_src), chunk, False, "UNREVIEWED_OAI")
                for chunk in _chunked(oai_files, 400)
            ]
            oai_decl_batch: list[tuple[Any, ...]] = []
            with ProcessPoolExecutor(max_workers=max_w) as ex:
                for res_list in ex.map(_parse_library_batch, oai_tasks):
                    for item in res_list:
                        mod = item["module"]
                        pid = oai_mod_to_paper.get(mod, "")
                        if not pid:
                            parts = mod.split(".")
                            for plen in (4, 3, 2):
                                if len(parts) >= plen:
                                    cand_pid = oai_mod_to_paper.get(".".join(parts[:plen]))
                                    if cand_pid:
                                        pid = cand_pid
                                        break
                        for d in item["decls"]:
                            t1 = str(d[10] or "").strip()
                            oai_cat = f"oai.{t1}" if t1 else "oai"
                            if pid:
                                oai_decl_counts[pid] = oai_decl_counts.get(pid, 0) + 1
                                if t1:
                                    oai_topics_by_paper.setdefault(pid, set()).add(oai_cat)
                            oai_decl_batch.append((*d[:12], pid, oai_cat))
                        if len(oai_decl_batch) >= 25000:
                            conn.executemany(
                                "INSERT INTO decls (layer,kind,name,full_name,module,file_path,line,signature,tokens,purity,topic_l1,topic_l2,paper_id,arxiv_cats) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                                oai_decl_batch,
                            )
                            oai_decl_batch.clear()
            if oai_decl_batch:
                conn.executemany(
                    "INSERT INTO decls (layer,kind,name,full_name,module,file_path,line,signature,tokens,purity,topic_l1,topic_l2,paper_id,arxiv_cats) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                    oai_decl_batch,
                )
                oai_decl_batch.clear()

        oai_paper_rows: list[tuple[Any, ...]] = []
        for ent in oai_entries:
            pid = ent["paper_id"]
            cats_set = set(oai_topics_by_paper.get(pid, set()))
            for mod in ent["modules"]:
                ps = mod.split(".")
                if len(ps) >= 2 and ps[0] == "OAI":
                    cats_set.add(f"oai.{ps[1]}")
            cats_str = " ".join(sorted(cats_set))
            imp_tokens = [*ent["modules"], *ent["decls"]]
            notes_parts = ["[UNREVIEWED_OAI]"]
            if ent["family_id"]:
                notes_parts.append(f"Family {ent['family_id']}: {ent['family_title']}")
            if ent["comparator_configs"]:
                notes_parts.append("Comparator: " + ", ".join(ent["comparator_configs"][:4]))
            if ent["abstract"]:
                notes_parts.append(ent["abstract"])
            notes_excerpt = " | ".join(notes_parts)[:1200]
            oai_paper_rows.append(
                (
                    pid,
                    "openai-math",
                    ent["rel_path"],
                    ent["title"],
                    "OpenAI",
                    2026,
                    "",
                    cats_str,
                    "Apache-2.0",
                    json.dumps(["propext", "Classical.choice", "Quot.sound"]),
                    "UNREVIEWED_OAI",
                    0,
                    0,
                    " ".join(imp_tokens),
                    0,
                    notes_excerpt,
                    int(oai_decl_counts.get(pid, 0)),
                )
            )
        if oai_paper_rows:
            conn.executemany(
                "INSERT OR REPLACE INTO papers VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                oai_paper_rows,
            )

    # 5. Build B-tree indexes & FTS5 virtual tables
    conn.executescript(
        """
        CREATE INDEX idx_papers_purity ON papers(purity);
        CREATE INDEX idx_papers_year ON papers(year);
        CREATE INDEX idx_papers_arxiv ON papers(arxiv_id);

        CREATE INDEX idx_decls_layer_purity ON decls(layer, purity);
        CREATE INDEX idx_decls_name ON decls(name);
        CREATE INDEX idx_decls_full_name ON decls(full_name);
        CREATE INDEX idx_decls_paper ON decls(paper_id);

        CREATE INDEX idx_proofs_layer ON proof_patterns(layer);

        CREATE VIRTUAL TABLE papers_fts USING fts5(
            paper_id UNINDEXED,
            title,
            authors,
            arxiv_id,
            arxiv_cats,
            paperlib_imports,
            notes_excerpt,
            tokenize='unicode61 remove_diacritics 2'
        );
        INSERT INTO papers_fts (paper_id, title, authors, arxiv_id, arxiv_cats, paperlib_imports, notes_excerpt)
        SELECT paper_id, title, authors, arxiv_id, arxiv_cats, paperlib_imports, notes_excerpt FROM papers;

        CREATE VIRTUAL TABLE decls_fts USING fts5(
            name,
            full_name,
            module,
            signature,
            tokens,
            topic_l1,
            topic_l2,
            arxiv_cats,
            content='decls',
            content_rowid='id',
            tokenize='unicode61'
        );
        INSERT INTO decls_fts(decls_fts) VALUES('rebuild');

        CREATE VIRTUAL TABLE proof_patterns_fts USING fts5(
            full_name,
            signature,
            sig_tokens,
            tactics,
            arxiv_cats,
            content='proof_patterns',
            content_rowid='id',
            tokenize='unicode61'
        );
        INSERT INTO proof_patterns_fts(proof_patterns_fts) VALUES('rebuild');
        """
    )

    elapsed_s = round(time.monotonic() - t0, 2)
    counts_by_layer = dict(conn.execute("SELECT layer, COUNT(*) FROM decls GROUP BY layer").fetchall())
    counts_by_purity = dict(conn.execute("SELECT purity, COUNT(*) FROM decls GROUP BY purity").fetchall())
    papers_by_purity = dict(conn.execute("SELECT purity, COUNT(*) FROM papers GROUP BY purity").fetchall())
    proofs_count = int(conn.execute("SELECT COUNT(*) FROM proof_patterns").fetchone()[0])

    meta_items = [
        ("schema_version", SCHEMA_VERSION),
        ("built_at_utc", time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())),
        ("build_elapsed_s", str(elapsed_s)),
        ("tainted_paperlib_modules", str(len(tainted_mods))),
        ("directly_tainted_modules", str(len(directly_tainted))),
        ("counts_by_layer", json.dumps(counts_by_layer)),
        ("counts_by_purity", json.dumps(counts_by_purity)),
        ("papers_by_purity", json.dumps(papers_by_purity)),
        ("proofs_count", str(proofs_count)),
    ]
    conn.executemany("INSERT OR REPLACE INTO meta (key, value) VALUES (?, ?)", meta_items)
    conn.execute("ANALYZE")
    conn.execute("PRAGMA optimize")
    conn.commit()
    conn.execute("PRAGMA journal_mode = DELETE")
    conn.close()

    os.replace(tmp_db, out_db)
    with _QUERY_CACHE_LOCK:
        for k in list(_READ_CONNS.keys()):
            if k[1] == str(out_db):
                try:
                    _READ_CONNS.pop(k).close()
                except Exception:
                    pass
    return get_stats(db_path=out_db)


# --- Read-Only Fast Query Layer ---
def _get_read_conn(db_path: Path) -> sqlite3.Connection:
    resolved = str(db_path.resolve())
    tid = threading.get_ident()
    key = (tid, resolved)
    with _QUERY_CACHE_LOCK:
        conn = _READ_CONNS.get(key)
        if conn is not None:
            return conn
    if not db_path.is_file():
        raise FileNotFoundError(f"Formal-papers unified index DB not found: {db_path}")
    uri = f"file:{resolved}?mode=ro"
    conn = sqlite3.connect(uri, uri=True, check_same_thread=False)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA query_only = ON")
    conn.execute("PRAGMA mmap_size = 2147483648")
    conn.execute("PRAGMA temp_store = MEMORY")
    with _QUERY_CACHE_LOCK:
        _READ_CONNS[key] = conn
    return conn


_FTS_ENGLISH_STOPWORDS = frozenset({
    "of", "is", "to", "in", "by", "at", "on", "for", "as", "be", "an", "with", "from", "the",
})

_FTS_LOW_INFO_TOKENS = _FTS_ENGLISH_STOPWORDS | frozenset({
    "simp", "only", "rw", "ext", "have", "exact", "apply", "refine", "intro", "rfl",
    "cases", "rcases", "obtain", "omega", "ring", "linarith", "nlinarith", "norm", "num",
    "decide", "positivity", "aesop", "grind", "fin", "real", "nat", "int", "rat", "complex",
    "type", "prop", "fun", "forall", "exists", "and", "or", "not", "le", "ge", "lt", "gt",
    "eq", "ne", "mem", "notmem", "imp", "iff", "mul", "add", "sub", "div", "zero", "one",
    "def", "theorem", "lemma",
})


def _build_fts_match(
    query: str,
    *,
    mode: str = "and",
    max_terms: int = 8,
    drop_common: bool = False,
) -> str:
    norm = normalize_math_tokens(query, max_tokens=max_terms * 3)
    raw_terms = [t for t in norm.split() if len(t) >= 2]
    if not raw_terms:
        raw_terms = [t.lower() for t in _TOKEN_EXTRACT_RE.findall(query) if t]
    dedup: list[str] = []
    for t in raw_terms:
        safe = re.sub(r"[^a-z0-9_]", "", t.lower())
        if safe and safe not in dedup:
            dedup.append(safe)
    if dedup:
        no_fillers = [t for t in dedup if t not in _FTS_ENGLISH_STOPWORDS]
        if no_fillers:
            dedup = no_fillers
    if drop_common and dedup:
        informative = [t for t in dedup if t not in _FTS_LOW_INFO_TOKENS and len(t) >= 3]
        if informative:
            # Prefer specific/longer mathematical identifiers first to keep FTS5 selective.
            informative.sort(key=lambda t: -len(t))
            dedup = informative
        else:
            dedup.sort(key=lambda t: -len(t))
    elif mode == "and" and len(dedup) > 3 and len(query.split()) == 1:
        # Single long identifier: sort longest-first so full identifier & key subtokens intersect first
        dedup.sort(key=lambda t: -len(t))
        max_terms = min(max_terms, 3)
    dedup = dedup[:max_terms]
    if not dedup:
        return ""
    escaped = [f'"{t}"' for t in dedup]
    if mode == "or":
        return " OR ".join(escaped)
    return " AND ".join(escaped)


def _fts_all_low_info(query: str) -> bool:
    norm = normalize_math_tokens(query, max_tokens=24)
    terms = [re.sub(r"[^a-z0-9_]", "", t.lower()) for t in norm.split() if len(t) >= 2]
    if not terms:
        return True
    return not any(t and len(t) >= 3 and t not in _FTS_LOW_INFO_TOKENS for t in terms)


def _purity_clause(purity: str, col: str = "d.purity") -> tuple[str, list[Any]]:
    p = (purity or "pure").strip().lower()
    if p == "pure":
        return f"{col} = 'PURE'", []
    if p == "megatheorem":
        return f"{col} IN ('MEGATHEOREM', 'MEGATHEOREM_COROLLARY')", []
    if p in ("oai", "unreviewed_oai"):
        return f"{col} = 'UNREVIEWED_OAI'", []
    return "1=1", []


def _layer_list_norm(layers: str | Sequence[str] | None) -> list[str]:
    if not layers:
        return []
    if isinstance(layers, str):
        items = [x.strip() for x in layers.split(",") if x.strip()]
    else:
        items = [str(x).strip() for x in layers if str(x).strip()]
    canonical = {x.lower(): x for x in LAYER_ORDER}
    canonical["papers"] = "Paper"
    out: list[str] = []
    for it in items:
        c = canonical.get(it.lower(), it)
        if c not in out:
            out.append(c)
    return out


def _tier_for_layer(layer: str) -> tuple[str, str]:
    """Classify a declaration layer into reuse tier and recommended compilation host."""
    ly = str(layer or "")
    if ly in ("Mathlib", "Physlib"):
        return "L1_DIRECT_IMPORT", "lean_hub"
    if ly in ("PaperLib", "TauCeti", "Cslib", "CslibFrontier"):
        return "L1_DIRECT_IMPORT", "formal-papers"
    if ly == "Paper":
        return "L2_SLICE_SAME_TOOLCHAIN", "formal-papers"
    if ly == "OAI":
        return "L3_PORT_CROSS_TOOLCHAIN", "openai-math/lean"
    return "L2_SLICE_SAME_TOOLCHAIN", "formal-papers"


_MATH_QUERY_EXPANSIONS: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("s-procedure", ("sprocedure", "dotProduct_mulVec")),
    ("sprocedure", ("sprocedure", "dotProduct_mulVec")),
    ("cauchy schwarz", ("inner_mul_le_norm_mul_norm", "cauchy_schwarz")),
    ("positive definite", ("PosDef", "IsHermitian")),
    ("spd", ("PosDef", "IsSymm")),
    ("positive semidefinite", ("PosSemidef", "Loewner")),
    ("psd", ("PosSemidef", "Loewner")),
    ("exact sequence", ("ShortComplex", "Exact")),
    ("integral lattice", ("IntegralLattice", "Gram")),
    ("loewner", ("Loewner", "PosSemidef")),
    ("eigenvalue", ("eigenvalues", "IsHermitian")),
    ("spectral", ("eigenvalues", "spectrum")),
    ("lmi", ("sprocedure", "fromBlocks")),
    ("holder", ("Holder", "nnnorm_mul_le")),
    ("compact", ("IsCompact", "CompactSpace")),
    ("convex", ("ConvexOn", "Convex")),
    ("polynomial", ("Polynomial", "MvPolynomial")),
    ("homology", ("ShortComplex", "homology")),
    ("integral", ("integral", "Integrable")),
    ("prime", ("Prime", "Nat.Prime")),
    ("subgroup", ("Subgroup", "Group")),
    ("group", ("Group", "Subgroup")),
    ("lattice", ("IntegralLattice", "Gram")),
    ("fourier", ("fourierIntegral", "Fourier")),
    ("hilbert", ("InnerProductSpace", "Hilbert")),
    ("schur", ("fromBlocks", "PosDef")),
)

_STRUCT_TRIVIAL_TOKENS = frozenset({
    "fun", "let", "in", "by", "have", "show", "where", "with", "match",
    "Prop", "Type", "Sort", "sorry", "theorem", "lemma", "def", "abbrev",
})
_STRUCT_OP_TOKENS: tuple[str, ...] = (
    "∀", "∃", "≤", "≥", "≠", "↔", "→", "->", "∑", "∏", "∫", "‖", "ᵀ", "⁻¹", "=", "<", ">", "+", "*", "-", "/",
)
_STRUCT_TOK_RE = re.compile(
    r"->|[∀∃≤≥=≠↔→∑∏∫‖ᵀ⁻¹<>+\-*/():\[\]{}]|[A-Za-z_][A-Za-z0-9_'\.]*"
)


def _expand_math_query(query: str) -> list[str]:
    """Expand shorthand/natural-language math phrases into canonical Lean identifiers."""
    q_low = (query or "").lower()
    if not q_low:
        return []
    out: list[str] = []
    seen: set[str] = set()
    for phrase, targets in _MATH_QUERY_EXPANSIONS:
        if re.search(rf"(?<![a-z0-9_]){re.escape(phrase)}(?![a-z0-9_])", q_low):
            for t in targets:
                if t not in seen:
                    seen.add(t)
                    out.append(t)
                if len(out) >= 4:
                    return out
    return out


def _is_alpha_invariant_const(tok: str) -> bool:
    if tok in _STRUCT_TRIVIAL_TOKENS:
        return False
    if tok in _STRUCT_OP_TOKENS:
        return True
    if len(tok) == 1 and tok.islower():
        return False
    if len(tok) == 2 and tok[0] == "h" and tok[1].isalnum():
        return False
    return tok[0].isupper() or "." in tok or "_" in tok or len(tok) >= 3


def _parse_sig_structure(text: str) -> tuple[set[str], dict[str, int]]:
    """Extract alpha-invariant constant tokens and O(N) parent-child WL structural bigrams."""
    if not text:
        return set(), {}
    consts: set[str] = set()
    wl: dict[str, int] = {}
    stack: list[str] = []
    prev_head: str | None = None
    last_tok: str | None = None

    for m in _STRUCT_TOK_RE.finditer(text[:600]):
        tok = m.group(0)
        if tok in ("(", "[", "{"):
            stack.append(prev_head or "APP")
            prev_head = None
            last_tok = tok
            continue
        if tok in (")", "]", "}"):
            if stack:
                parent = stack.pop()
                prev_head = parent
            last_tok = tok
            continue
        if tok == ":":
            prev_head = ":"
            last_tok = tok
            continue
        if tok in ("→", "->", "↔"):
            key = f"imp:{prev_head or 'T'}>{tok}"
            wl[key] = wl.get(key, 0) + 1
            consts.add("→" if tok == "->" else tok)
            prev_head = None
            last_tok = tok
            continue

        norm_tok = tok.split(".")[-1] if "." in tok else tok
        if _is_alpha_invariant_const(tok):
            consts.add(norm_tok.lower())
            if norm_tok != tok:
                consts.add(tok.lower())
            cur_sym = norm_tok.lower()
            if stack:
                p_head = stack[-1]
                k1 = f"in:{p_head}>{cur_sym}"
                wl[k1] = wl.get(k1, 0) + 1
            if prev_head and prev_head != ":":
                k2 = f"hd:{prev_head}>{cur_sym}"
                wl[k2] = wl.get(k2, 0) + 1
            if last_tok in ("≤", "≥", "=", "<", ">", "+", "*", "-", "/"):
                k3 = f"op:{last_tok}>{cur_sym}"
                wl[k3] = wl.get(k3, 0) + 1
            prev_head = cur_sym
        last_tok = tok

    return consts, wl


def _structural_similarity(
    q_consts: set[str],
    q_wl: dict[str, int],
    cand_sig: str,
    cand_name: str,
) -> float:
    """Training-free structural similarity combining constant-set Jaccard and WL bigram cosine."""
    if not q_consts and not q_wl:
        return 0.0
    c_consts, c_wl = _parse_sig_structure(f"{cand_name} : {cand_sig}")
    jacc = 0.0
    if q_consts and c_consts:
        inter = len(q_consts & c_consts)
        if inter > 0:
            jacc = inter / len(q_consts | c_consts)
    cos = 0.0
    if q_wl and c_wl:
        dot = sum(v * c_wl[k] for k, v in q_wl.items() if k in c_wl)
        if dot > 0:
            nq = math.sqrt(sum(v * v for v in q_wl.values()))
            nc = math.sqrt(sum(v * v for v in c_wl.values()))
            if nq > 0 and nc > 0:
                cos = dot / (nq * nc)
    if not q_wl or not c_wl:
        return min(1.0, jacc)
    return min(1.0, 0.65 * jacc + 0.35 * cos)


def _find_python312_executable() -> str | None:
    if sys.version_info >= (3, 12):
        return sys.executable
    env_py = os.environ.get("PF_PYTHON312", "").strip()
    if env_py and Path(env_py).exists():
        return env_py
    for name in ("python3.12", "python3.13"):
        cand = shutil.which(name)
        if cand and Path(cand).exists():
            return str(cand)
    return None


def search_paperlib_carriers(carrier_query: str, *, limit: int = 15, db_path: str | Path | None = None) -> dict[str, Any]:
    """Search canonical PaperLib/Mathlib/TauCeti/Cslib carriers via search_paper_lib.py --carriers (with FTS5 fallback)."""
    paths = resolve_paths(db_path=db_path)
    fp_dir = paths["formal_papers"]
    spl_script = fp_dir / "scripts" / "search_paper_lib.py"
    py312 = _find_python312_executable()
    if spl_script.is_file() and py312:
        try:
            proc = subprocess.run(
                [py312, str(spl_script), "--repo-root", str(fp_dir), "--carriers", carrier_query, "--limit", str(int(limit)), "--json"],
                cwd=str(fp_dir),
                capture_output=True,
                text=True,
                timeout=15,
            )
            if proc.returncode == 0 and proc.stdout.strip():
                data = json.loads(proc.stdout)
                return {"ok": True, "backend": "search_paper_lib", "data": data}
        except Exception:
            pass
    fb = search_decls(carrier_query, layers="PaperLib,TauCeti,Cslib,CslibFrontier,Mathlib", kind="structure,class,inductive,def,abbrev", limit=limit, db_path=db_path)
    return {"ok": fb.get("ok", True), "backend": "fp_unified_fts5", "data": fb}


def get_stats(db_path: str | Path | None = None) -> dict[str, Any]:
    paths = resolve_paths(db_path=db_path)
    p = paths["db"]
    if not p.is_file():
        return {"ok": False, "exists": False, "db_path": str(p)}
    conn = _get_read_conn(p)
    meta = {r["key"]: r["value"] for r in conn.execute("SELECT key, value FROM meta").fetchall()}
    decls_total = int(conn.execute("SELECT COUNT(*) FROM decls").fetchone()[0])
    papers_total = int(conn.execute("SELECT COUNT(*) FROM papers").fetchone()[0])
    proofs_total = int(conn.execute("SELECT COUNT(*) FROM proof_patterns").fetchone()[0])
    return {
        "ok": True,
        "exists": True,
        "db_path": str(p),
        "db_size_mb": round(p.stat().st_size / (1024 * 1024), 2),
        "schema_version": meta.get("schema_version", SCHEMA_VERSION),
        "built_at_utc": meta.get("built_at_utc"),
        "build_elapsed_s": float(meta.get("build_elapsed_s", "0") or 0),
        "decls_total": decls_total,
        "papers_total": papers_total,
        "pure_proofs_total": proofs_total,
        "tainted_paperlib_modules": int(meta.get("tainted_paperlib_modules", "0") or 0),
        "counts_by_layer": json.loads(meta.get("counts_by_layer", "{}")),
        "counts_by_purity": json.loads(meta.get("counts_by_purity", "{}")),
        "papers_by_purity": json.loads(meta.get("papers_by_purity", "{}")),
    }


def search_decls(
    query: str,
    *,
    layers: str | Sequence[str] | None = None,
    kind: str | None = None,
    purity: str = "pure",
    topic: str | None = None,
    arxiv_cat: str | None = None,
    limit: int = 30,
    rerank: str = "auto",
    db_path: str | Path | None = None,
) -> dict[str, Any]:
    t0 = time.monotonic()
    p = resolve_paths(db_path=db_path)["db"]
    conn = _get_read_conn(p)

    layer_list = _layer_list_norm(layers)
    eff_purity = purity
    if layer_list == ["OAI"] and (purity or "pure").strip().lower() == "pure":
        eff_purity = "oai"
    p_sql, p_params = _purity_clause(eff_purity, col="d.purity")
    filters = [p_sql]
    params: list[Any] = list(p_params)

    if layer_list:
        ph = ",".join("?" for _ in layer_list)
        filters.append(f"d.layer IN ({ph})")
        params.extend(layer_list)
    if kind:
        ks = [x.strip().lower() for x in kind.split(",") if x.strip()]
        if ks:
            filters.append(f"d.kind IN ({','.join('?' for _ in ks)})")
            params.extend(ks)
    if topic:
        filters.append("(LOWER(d.topic_l1) LIKE ? OR LOWER(d.topic_l2) LIKE ?)")
        tp = f"%{topic.strip().lower()}%"
        params.extend([tp, tp])
    if arxiv_cat:
        filters.append("LOWER(d.arxiv_cats) LIKE ?")
        params.append(f"%{arxiv_cat.strip().lower()}%")

    where_extra = " AND ".join(filters)
    q_stripped = (query or "").strip()
    lim = max(1, min(200, int(limit)))
    raw_limit = min(200, max(lim * 4, 60))

    rows: list[sqlite3.Row] = []
    seen_ids: set[int] = set()
    expanded_terms: list[str] = []
    if not q_stripped:
        sql = f"""
            SELECT d.*, 0.0 AS fts_rank
            FROM decls d
            WHERE {where_extra}
            ORDER BY CASE d.layer WHEN 'Mathlib' THEN 1 WHEN 'Physlib' THEN 2 WHEN 'TauCeti' THEN 3 WHEN 'Cslib' THEN 4 WHEN 'CslibFrontier' THEN 5 WHEN 'PaperLib' THEN 6 WHEN 'Paper' THEN 7 ELSE 8 END, d.id
            LIMIT ?
        """
        rows = conn.execute(sql, [*params, lim]).fetchall()
    else:
        # 1. Exact short-name or full-name fast probe
        q_norm_id = q_stripped.lstrip("_root_.")
        exact_sql = f"""
            SELECT d.*, -1000.0 AS fts_rank
            FROM decls d
            WHERE ({where_extra}) AND (d.name = ? OR d.full_name = ?)
            LIMIT ?
        """
        exact_rows = conn.execute(exact_sql, [*params, q_norm_id, q_norm_id, lim]).fetchall()
        seen_ids = {r["id"] for r in exact_rows}
        rows.extend(exact_rows)

        # 2. FTS5 search: exact AND first; selective fallbacks only when AND finds nothing
        fts_and = _build_fts_match(q_stripped, mode="and")
        if fts_and:
            sql = f"""
                SELECT d.*, bm25(decls_fts, 8.0, 5.0, 2.0, 3.0, 1.5, 1.0, 1.0, 1.0) AS fts_rank
                FROM decls_fts
                JOIN decls d ON d.id = decls_fts.rowid
                WHERE decls_fts MATCH ? AND {where_extra}
                ORDER BY fts_rank
                LIMIT ?
            """
            for r in conn.execute(sql, [fts_and, *params, raw_limit]).fetchall():
                if r["id"] not in seen_ids:
                    seen_ids.add(r["id"])
                    rows.append(r)

        if not rows:
            all_low = _fts_all_low_info(q_stripped)
            for mode, dc, mt in (("and", True, 2), ("or", True, 4)):
                if rows:
                    break
                fts_q = _build_fts_match(q_stripped, mode=mode, max_terms=mt, drop_common=dc)
                if not fts_q:
                    continue
                if mode == "or" and all_low:
                    sql = f"""
                        SELECT d.*, 0.0 AS fts_rank
                        FROM decls d
                        WHERE d.id IN (SELECT rowid FROM decls_fts WHERE decls_fts MATCH ? LIMIT 250)
                          AND {where_extra}
                        LIMIT ?
                    """
                else:
                    sql = f"""
                        SELECT d.*, bm25(decls_fts, 8.0, 5.0, 2.0, 3.0, 1.5, 1.0, 1.0, 1.0) AS fts_rank
                        FROM decls_fts
                        JOIN decls d ON d.id = decls_fts.rowid
                        WHERE decls_fts MATCH ? AND {where_extra}
                        ORDER BY fts_rank
                        LIMIT ?
                    """
                for r in conn.execute(sql, [fts_q, *params, raw_limit]).fetchall():
                    if r["id"] not in seen_ids:
                        seen_ids.add(r["id"])
                        rows.append(r)

        # 3. Lean Finder V2 style secondary disambiguation expansion (strictly capped, fast subquery)
        expanded_terms = _expand_math_query(q_stripped)
        if expanded_terms and len(rows) < min(raw_limit, max(lim * 3, 25)) and rerank != "bm25":
            for exp_tok in expanded_terms[:2]:
                fts_exp = _build_fts_match(exp_tok, mode="and", max_terms=3)
                if not fts_exp:
                    continue
                sql_exp = f"""
                    SELECT d.*, -2.0 AS fts_rank
                    FROM decls d
                    WHERE d.id IN (SELECT rowid FROM decls_fts WHERE decls_fts MATCH ? LIMIT 80)
                      AND {where_extra}
                    LIMIT 40
                """
                for r in conn.execute(sql_exp, [fts_exp, *params]).fetchall():
                    if r["id"] not in seen_ids:
                        seen_ids.add(r["id"])
                        rows.append(r)
                        if len(rows) >= raw_limit:
                            break
                if len(rows) >= raw_limit:
                    break

    rerank_mode = str(rerank or "auto").strip().lower()
    use_structural = False
    if rerank_mode == "structural":
        use_structural = bool(q_stripped)
    elif rerank_mode == "auto" and q_stripped:
        use_structural = bool(
            expanded_terms
            or any(ch in q_stripped for ch in (" ", ".", ":", "→", "->", "∀", "∃", "≤", "≥", "("))
        )

    q_consts, q_wl = (
        _parse_sig_structure(f"{q_stripped} {' '.join(expanded_terms)}")
        if use_structural
        else (set(), {})
    )

    q_low = q_stripped.lower()
    scored: list[tuple[float, float, sqlite3.Row]] = []
    for r in rows[:200]:
        base_bm25 = float(r["fts_rank"])
        bonus = 0.0
        nm = str(r["name"]).lower()
        fnm = str(r["full_name"]).lower()
        if nm == q_low or fnm == q_low:
            bonus -= 50.0
        elif nm.startswith(q_low) or fnm.endswith("." + q_low):
            bonus -= 18.0
        elif q_low and q_low in nm:
            bonus -= 8.0
        lp = LAYER_PRIORITY.get(str(r["layer"]), 0.5)
        bonus -= lp * 6.0
        if r["purity"] == "PURE":
            bonus -= 5.0
        if r["kind"] in ("structure", "class", "inductive", "def", "abbrev"):
            bonus -= 1.5
        s_sim = (
            _structural_similarity(q_consts, q_wl, str(r["signature"] or ""), str(r["name"] or ""))
            if use_structural
            else 0.0
        )
        bonus -= 28.0 * s_sim
        scored.append((base_bm25 + bonus, s_sim, r))

    scored.sort(key=lambda x: x[0])
    matches = []
    for sc, s_sim, r in scored[:lim]:
        reuse_tier, rec_host = _tier_for_layer(str(r["layer"]))
        matches.append(
            {
                "layer": r["layer"],
                "reuse_tier": reuse_tier,
                "recommended_host": rec_host,
                "kind": r["kind"],
                "name": r["name"],
                "full_name": r["full_name"],
                "module": r["module"],
                "file": r["file_path"],
                "line": r["line"],
                "signature": r["signature"],
                "purity": r["purity"],
                "topic_l1": r["topic_l1"],
                "topic_l2": r["topic_l2"],
                "paper_id": r["paper_id"],
                "arxiv_cats": r["arxiv_cats"],
                "struct_sim": round(s_sim, 4),
                "score": round(-sc, 3),
            }
        )

    return {
        "ok": True,
        "query": query,
        "purity": eff_purity,
        "rerank": "structural" if use_structural else "bm25",
        "expanded_terms": expanded_terms,
        "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
        "count": len(matches),
        "matches": matches,
    }


def search_papers(
    query: str = "",
    *,
    arxiv_cat: str | None = None,
    year_min: int | None = None,
    purity: str = "pure",
    with_notes: bool = False,
    only_divergences: bool = False,
    limit: int = 20,
    db_path: str | Path | None = None,
) -> dict[str, Any]:
    t0 = time.monotonic()
    p = resolve_paths(db_path=db_path)["db"]
    conn = _get_read_conn(p)

    p_sql, p_params = _purity_clause(purity, col="p.purity")
    filters = [p_sql]
    params: list[Any] = list(p_params)

    if arxiv_cat:
        filters.append("LOWER(p.arxiv_cats) LIKE ?")
        params.append(f"%{arxiv_cat.strip().lower()}%")
    if year_min is not None:
        filters.append("p.year >= ?")
        params.append(int(year_min))
    if only_divergences:
        filters.append("p.has_divergences = 1")

    where_extra = " AND ".join(filters)
    lim = max(1, min(100, int(limit)))
    q_stripped = (query or "").strip()

    if not q_stripped:
        sql = f"""
            SELECT p.*, 0.0 AS fts_rank
            FROM papers p
            WHERE {where_extra}
            ORDER BY COALESCE(p.year, 0) DESC, p.decl_count DESC
            LIMIT ?
        """
        rows = conn.execute(sql, [*params, lim]).fetchall()
    else:
        fts_q = _build_fts_match(q_stripped, mode="and") or _build_fts_match(q_stripped, mode="or")
        if not fts_q:
            rows = []
        else:
            sql = f"""
                SELECT p.*, bm25(papers_fts, 0.0, 6.0, 2.0, 8.0, 3.0, 2.0, 1.5) AS fts_rank
                FROM papers_fts
                JOIN papers p ON p.paper_id = papers_fts.paper_id
                WHERE papers_fts MATCH ? AND {where_extra}
                ORDER BY fts_rank
                LIMIT ?
            """
            rows = conn.execute(sql, [fts_q, *params, lim]).fetchall()
            if not rows:
                fts_or = _build_fts_match(q_stripped, mode="or")
                if fts_or and fts_or != fts_q:
                    rows = conn.execute(sql, [fts_or, *params, lim]).fetchall()

    results = []
    for r in rows:
        item: dict[str, Any] = {
            "paper_id": r["paper_id"],
            "repo": r["repo"],
            "rel_path": r["rel_path"],
            "title": r["title"],
            "authors": r["authors"],
            "year": r["year"],
            "arxiv_id": r["arxiv_id"],
            "arxiv_cats": r["arxiv_cats"].split() if r["arxiv_cats"] else [],
            "license": r["license"],
            "axioms": json.loads(r["axioms"]),
            "purity": r["purity"],
            "sorry_count": r["sorry_count"],
            "has_divergences": bool(r["has_divergences"]),
            "decl_count": r["decl_count"],
            "paperlib_imports": r["paperlib_imports"].split() if r["paperlib_imports"] else [],
        }
        if with_notes:
            item["notes_excerpt"] = r["notes_excerpt"]
        results.append(item)

    return {
        "ok": True,
        "query": query,
        "purity": purity,
        "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
        "count": len(results),
        "papers": results,
    }


def search_proofs(
    goal_or_sig: str,
    *,
    layers: str | Sequence[str] | None = None,
    arxiv_cat: str | None = None,
    limit: int = 10,
    db_path: str | Path | None = None,
) -> dict[str, Any]:
    """Retrieve strictly PURE Lean 4.36 proof patterns matching a target goal/signature."""
    t0 = time.monotonic()
    p = resolve_paths(db_path=db_path)["db"]
    conn = _get_read_conn(p)

    filters = ["1=1"]
    params: list[Any] = []
    layer_list = _layer_list_norm(layers)
    if layer_list:
        filters.append(f"pp.layer IN ({','.join('?' for _ in layer_list)})")
        params.extend(layer_list)
    if arxiv_cat:
        filters.append("LOWER(pp.arxiv_cats) LIKE ?")
        params.append(f"%{arxiv_cat.strip().lower()}%")
    where_extra = " AND ".join(filters)
    lim = max(1, min(50, int(limit)))

    rows: list[sqlite3.Row] = []
    seen_ids: set[int] = set()
    all_low = _fts_all_low_info(goal_or_sig)
    for mode, dc, max_t in (("and", False, 5), ("and", True, 2), ("or", True, 4)):
        if rows:
            break
        fts_q = _build_fts_match(goal_or_sig, mode=mode, max_terms=max_t, drop_common=dc)
        if not fts_q:
            continue
        if mode == "or" and all_low:
            sql = f"""
                SELECT pp.*, 0.0 AS fts_rank
                FROM proof_patterns pp
                WHERE pp.id IN (SELECT rowid FROM proof_patterns_fts WHERE proof_patterns_fts MATCH ? LIMIT 250)
                  AND {where_extra}
                ORDER BY pp.line_count ASC
                LIMIT ?
            """
        else:
            sql = f"""
                SELECT pp.*, bm25(proof_patterns_fts, 3.0, 4.0, 5.0, 1.5, 1.0) AS fts_rank
                FROM proof_patterns_fts
                JOIN proof_patterns pp ON pp.id = proof_patterns_fts.rowid
                WHERE proof_patterns_fts MATCH ? AND {where_extra}
                ORDER BY fts_rank, pp.line_count ASC
                LIMIT ?
            """
        for r in conn.execute(sql, [fts_q, *params, lim * 3]).fetchall():
            if r["id"] not in seen_ids:
                seen_ids.add(r["id"])
                rows.append(r)

    matches = []
    for r in rows[:lim]:
        matches.append(
            {
                "layer": r["layer"],
                "full_name": r["full_name"],
                "module": r["module"],
                "file": r["file_path"],
                "line": r["line"],
                "imports": r["imports"].split() if r["imports"] else [],
                "signature": r["signature"],
                "tactics": r["tactics"].split() if r["tactics"] else [],
                "proof_body": r["proof_body"],
                "line_count": r["line_count"],
                "arxiv_cats": r["arxiv_cats"].split() if r["arxiv_cats"] else [],
                "purity": "PURE",
            }
        )

    return {
        "ok": True,
        "query": goal_or_sig,
        "purity": "PURE",
        "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
        "count": len(matches),
        "proofs": matches,
    }


def list_megatheorems(
    query: str = "",
    *,
    topic: str | None = None,
    layer: str | None = "PaperLib",
    limit: int = 50,
    db_path: str | Path | None = None,
) -> dict[str, Any]:
    t0 = time.monotonic()
    p = resolve_paths(db_path=db_path)["db"]
    conn = _get_read_conn(p)
    lim = max(1, min(2000, int(limit)))

    filters = ["d.purity = 'MEGATHEOREM'"]
    params: list[Any] = []
    if layer and str(layer).strip().lower() != "all":
        layer_list = _layer_list_norm(layer)
        if layer_list:
            filters.append(f"d.layer IN ({','.join('?' for _ in layer_list)})")
            params.extend(layer_list)
    if topic:
        filters.append("(LOWER(d.topic_l1) LIKE ? OR LOWER(d.topic_l2) LIKE ?)")
        tp = f"%{topic.strip().lower()}%"
        params.extend([tp, tp])
    where_extra = " AND ".join(filters)
    q_stripped = (query or "").strip()

    if not q_stripped:
        sql = f"""
            SELECT d.*
            FROM decls d
            WHERE {where_extra}
            ORDER BY d.topic_l1, d.topic_l2, d.full_name
            LIMIT ?
        """
        rows = conn.execute(sql, [*params, lim]).fetchall()
    else:
        fts_q = _build_fts_match(q_stripped, mode="and") or _build_fts_match(q_stripped, mode="or")
        if not fts_q:
            rows = []
        else:
            sql = f"""
                SELECT d.*, bm25(decls_fts) AS fts_rank
                FROM decls_fts
                JOIN decls d ON d.id = decls_fts.rowid
                WHERE decls_fts MATCH ? AND {where_extra}
                ORDER BY fts_rank
                LIMIT ?
            """
            rows = conn.execute(sql, [fts_q, *params, lim]).fetchall()

    items = [
        {
            "layer": r["layer"],
            "kind": r["kind"],
            "name": r["name"],
            "full_name": r["full_name"],
            "module": r["module"],
            "file": r["file_path"],
            "line": r["line"],
            "signature": r["signature"],
            "topic_l1": r["topic_l1"],
            "topic_l2": r["topic_l2"],
        }
        for r in rows
    ]
    return {
        "ok": True,
        "query": query,
        "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
        "count": len(items),
        "megatheorems": items,
    }


def get_paper_info(
    paper_id_or_arxiv: str,
    *,
    with_lean: bool = False,
    db_path: str | Path | None = None,
    corpus_dir: str | Path | None = None,
    oai_math_dir: str | Path | None = None,
) -> dict[str, Any]:
    paths = resolve_paths(db_path=db_path, corpus_dir=corpus_dir, oai_math_dir=oai_math_dir)
    conn = _get_read_conn(paths["db"])
    key = paper_id_or_arxiv.strip()
    if not key:
        return {"ok": False, "error": "Provide a non-empty paper_id or arXiv ID."}
    row = conn.execute(
        "SELECT * FROM papers WHERE paper_id = ? OR (arxiv_id != '' AND arxiv_id = ?) OR rel_path = ? OR rel_path = ? LIMIT 1",
        (key, key, key, f"preprints/{key}"),
    ).fetchone()
    if row is None:
        return {"ok": False, "error": f"Paper not found: {key!r}"}

    decls = conn.execute(
        "SELECT kind, name, full_name, module, file_path, line, signature, purity FROM decls WHERE paper_id = ? ORDER BY file_path, line LIMIT 200",
        (row["paper_id"],),
    ).fetchall()

    is_oai = row["repo"] == "openai-math"
    pdir = (paths["openai_math"] / row["rel_path"]) if is_oai else (paths["corpus"] / row["repo"] / row["rel_path"])
    readme_txt = ""
    readme_fp = pdir / "README.md"
    if readme_fp.is_file():
        readme_txt = readme_fp.read_text(encoding="utf-8", errors="replace")[:8000]
    elif is_oai:
        readme_txt = row["notes_excerpt"]

    imports_list = row["paperlib_imports"].split() if row["paperlib_imports"] else []
    payload: dict[str, Any] = {
        "ok": True,
        "paper_id": row["paper_id"],
        "path": str(pdir),
        "repo": row["repo"],
        "rel_path": row["rel_path"],
        "title": row["title"],
        "authors": row["authors"],
        "year": row["year"],
        "arxiv_id": row["arxiv_id"],
        "arxiv_cats": row["arxiv_cats"].split() if row["arxiv_cats"] else [],
        "license": row["license"],
        "axioms": json.loads(row["axioms"]),
        "purity": row["purity"],
        "sorry_count": row["sorry_count"],
        "has_divergences": bool(row["has_divergences"]),
        "paperlib_imports": imports_list,
        "readme_excerpt": readme_txt,
        "decls": [dict(d) for d in decls],
    }
    if is_oai:
        oai_lean_root = paths["openai_math"] / "lean"
        payload["preprint_dir"] = str(pdir)
        payload["lean_modules"] = [
            tok
            for tok in imports_list
            if tok.startswith("OAI.") and (oai_lean_root / (tok.replace(".", "/") + ".lean")).is_file()
        ]
    if with_lean:
        if is_oai:
            oai_lean_root = paths["openai_math"] / "lean"
            cand_files: list[Path] = []
            seen_f: set[Path] = set()
            for tok in imports_list:
                if tok.startswith("OAI."):
                    lf = oai_lean_root / (tok.replace(".", "/") + ".lean")
                    if lf.is_file() and lf not in seen_f:
                        seen_f.add(lf)
                        cand_files.append(lf)
            for d in decls:
                lf = Path(d["file_path"])
                if lf.is_file() and lf not in seen_f:
                    seen_f.add(lf)
                    cand_files.append(lf)
            payload["lean_files"] = [
                {"file": str(lf), "content": lf.read_text(encoding="utf-8", errors="replace")[:16000]}
                for lf in cand_files[:6]
            ]
        elif pdir.is_dir():
            lean_files = sorted(pdir.glob("Papers/**/*.lean"))
            payload["lean_files"] = [
                {
                    "file": str(lf),
                    "content": lf.read_text(encoding="utf-8", errors="replace")[:16000],
                }
                for lf in lean_files[:6]
            ]
    return payload


_TOP_CMD_START_RE = re.compile(
    r"^(?:@\[|"
    r"/--|"
    r"(?:(?:public|private|protected|noncomputable|partial|unsafe|meta|local|scoped(?:\[[^\]\n]*\])?)\s+)*"
    r"(?:theorem|lemma|def|abbrev|irreducible_def|structure|class|inductive|instance|axiom|megatheorem|example)\b|"
    r"(?:prelude|module|public\s+import|meta\s+import|import|open|variable|universe|section|public\s+section|noncomputable\s+section|namespace|end|#check|#eval|#print)\b)"
)
_PROOF_DECL_START_RE = re.compile(
    r"^(?:@\[[^\]\n]*\]\s*)*"
    r"(?:(?:public|private|protected|noncomputable|partial|unsafe|meta|local|scoped(?:\[[^\]\n]*\])?)\s+)*"
    r"(?:theorem|lemma|example)\b"
)


def _builtin_strip_lean_api(
    file_path: Path,
    *,
    decl: str | None = None,
    lines: str | None = None,
    with_proofs: bool = False,
    no_comments: bool = False,
    max_lines: int = 240,
    max_bytes: int = 14000,
) -> str:
    """Pure-Python fallback API reader that strips tactic proof bodies when formal-papers read_lean.py is absent."""
    raw = file_path.read_text(encoding="utf-8", errors="replace")
    if no_comments:
        raw = re.sub(r"/-.*?-/", "", raw, flags=re.S)
        raw_lines = [ln for ln in raw.splitlines() if not ln.lstrip().startswith("--")]
    else:
        raw_lines = raw.splitlines()

    if lines:
        m_rng = re.match(r"^\s*(\d+)\s*(?:-\s*(\d+)\s*)?$", str(lines))
        if m_rng:
            lo = max(1, int(m_rng.group(1)))
            hi = int(m_rng.group(2)) if m_rng.group(2) else lo
            raw_lines = raw_lines[lo - 1 : hi]

    if decl:
        target_short = decl.split(".")[-1]
        blocks = extract_decl_blocks("\n".join(raw_lines))
        matched = [b for b in blocks if b["name"] == decl or b["name"].split(".")[-1] == target_short]
        if matched:
            selected: list[str] = []
            all_lns = raw.splitlines()
            for b in matched:
                s_idx = max(0, int(b["line"]) - 1)
                e_idx = min(len(all_lns), int(b["end_line"]))
                selected.extend(all_lns[s_idx:e_idx])
            raw_lines = selected

    if with_proofs:
        out_lines = raw_lines
    else:
        out_lines = []
        i = 0
        n = len(raw_lines)
        while i < n:
            ln = raw_lines[i]
            stripped = ln.strip()
            if _PROOF_DECL_START_RE.match(stripped):
                sig_lines: list[str] = []
                found_assign = False
                while i < n:
                    cur_ln = raw_lines[i]
                    if ":=" in cur_ln:
                        before_assign = cur_ln.split(":=", 1)[0].rstrip()
                        sig_lines.append(f"{before_assign} := by /- proof omitted -/")
                        found_assign = True
                        i += 1
                        break
                    sig_lines.append(cur_ln)
                    i += 1
                    if i < n and _TOP_CMD_START_RE.match(raw_lines[i].strip()):
                        break
                out_lines.extend(sig_lines)
                if found_assign:
                    while i < n:
                        nxt = raw_lines[i]
                        nxt_s = nxt.strip()
                        if not nxt_s:
                            i += 1
                            if i < n and not raw_lines[i].startswith((" ", "\t")):
                                out_lines.append("")
                                break
                            continue
                        if not nxt.startswith((" ", "\t")) and _TOP_CMD_START_RE.match(nxt_s):
                            break
                        i += 1
                continue
            out_lines.append(ln)
            i += 1

    if max_lines > 0 and len(out_lines) > max_lines:
        out_lines = [*out_lines[:max_lines], f"-- [truncated at {max_lines} lines]"]
    text = "\n".join(out_lines).strip()
    if max_bytes > 0 and len(text.encode("utf-8")) > max_bytes:
        text = text.encode("utf-8")[:max_bytes].decode("utf-8", errors="ignore").rstrip() + "\n-- [truncated]"
    return text


def read_lean_api(
    target: str,
    *,
    decl: str | None = None,
    lines: str | None = None,
    with_proofs: bool = False,
    no_comments: bool = False,
    max_lines: int = 240,
    max_bytes: int = 14000,
    db_path: str | Path | None = None,
) -> dict[str, Any]:
    """Read a Lean 4 file/module/declaration with proof bodies omitted (via DeepMind read_lean.py or builtin fallback)."""
    t0 = time.monotonic()
    paths = resolve_paths(db_path=db_path)
    fp_dir = paths["formal_papers"]
    read_script = fp_dir / "scripts" / "read_lean.py"

    t_str = (target or "").strip()
    if not t_str:
        return {"ok": False, "error": "Provide a non-empty Lean file path, module name, or declaration name."}

    file_path: Path | None = None
    resolved_decl = decl
    cand_p = Path(t_str).expanduser()
    if cand_p.is_file():
        file_path = cand_p.resolve()
    elif (fp_dir / t_str).is_file():
        file_path = (fp_dir / t_str).resolve()
    elif paths["db"].is_file():
        conn = _get_read_conn(paths["db"])
        norm_t = _normalize_fqn(t_str)
        row = conn.execute(
            """
            SELECT name, full_name, module, file_path, line
            FROM decls
            WHERE full_name = ? OR name = ?
            ORDER BY CASE layer
                WHEN 'Mathlib' THEN 1 WHEN 'Physlib' THEN 2 WHEN 'TauCeti' THEN 3
                WHEN 'Cslib' THEN 4 WHEN 'CslibFrontier' THEN 5 WHEN 'PaperLib' THEN 6
                WHEN 'Paper' THEN 7 ELSE 8 END
            LIMIT 1
            """,
            (norm_t, norm_t),
        ).fetchone()
        if row is not None:
            fp_cand = Path(str(row["file_path"]))
            if fp_cand.is_file():
                file_path = fp_cand
            if resolved_decl is None and lines is None:
                resolved_decl = str(row["name"])
        else:
            mod_row = conn.execute(
                "SELECT module, file_path FROM decls WHERE module = ? LIMIT 1",
                (norm_t,),
            ).fetchone()
            if mod_row is not None:
                fp_cand = Path(str(mod_row["file_path"]))
                if fp_cand.is_file():
                    file_path = fp_cand

    if not read_script.is_file():
        if file_path is None or not file_path.is_file():
            return {
                "ok": False,
                "target": target,
                "error": f"Target Lean file not found: {t_str}",
                "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
            }
        content = _builtin_strip_lean_api(
            file_path,
            decl=resolved_decl,
            lines=lines,
            with_proofs=with_proofs,
            no_comments=no_comments,
            max_lines=max_lines,
            max_bytes=max_bytes,
        )
        raw_bytes = file_path.stat().st_size
        emitted_bytes = len(content.encode("utf-8"))
        savings_pct = round((1.0 - (emitted_bytes / raw_bytes)) * 100.0, 1) if raw_bytes > 0 else None
        return {
            "ok": True,
            "target": target,
            "file_path": str(file_path),
            "decl": resolved_decl,
            "with_proofs": bool(with_proofs),
            "backend": "builtin",
            "raw_bytes": raw_bytes,
            "emitted_bytes": emitted_bytes,
            "savings_pct": savings_pct,
            "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
            "content": content,
        }

    def _is_within_dir(p_val: Path, root_val: Path) -> bool:
        ps = str(p_val.resolve())
        rs = str(root_val.resolve()).rstrip(os.sep)
        return ps == rs or ps.startswith(rs + os.sep)

    repo_root = fp_dir
    if file_path is not None:
        if _is_within_dir(file_path, fp_dir):
            repo_root = fp_dir
        elif _is_within_dir(file_path, paths["hub"]):
            repo_root = paths["hub"]
        elif _is_within_dir(file_path, paths["openai_math"]):
            oai_lean = paths["openai_math"] / "lean"
            repo_root = oai_lean if oai_lean.is_dir() else paths["openai_math"]
        else:
            cur = file_path.parent
            while cur != cur.parent:
                if (cur / "lakefile.toml").is_file() or (cur / "lakefile.lean").is_file():
                    repo_root = cur
                    break
                cur = cur.parent

    target_arg = str(file_path) if file_path is not None else t_str
    cmd = [
        sys.executable,
        str(read_script),
        "--repo-root",
        str(repo_root),
        "--max-lines",
        str(max(0, int(max_lines))),
        "--max-bytes",
        str(max(0, int(max_bytes))),
    ]
    if resolved_decl:
        cmd.extend(["--decl", str(resolved_decl)])
    if lines:
        cmd.extend(["-L", str(lines)])
    if with_proofs:
        cmd.append("--with-proofs")
    if no_comments:
        cmd.append("--no-comments")
    cmd.append(target_arg)

    proc = subprocess.run(cmd, cwd=str(repo_root), capture_output=True, text=True, timeout=30)
    content = proc.stdout.strip()
    if proc.returncode != 0:
        return {
            "ok": False,
            "target": target,
            "file_path": str(file_path) if file_path else "",
            "error": (proc.stderr or proc.stdout or f"read_lean.py exited {proc.returncode}").strip(),
            "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
        }

    if file_path is None and content.startswith("=== "):
        rel_hdr = content.splitlines()[0][4:].split(" (", 1)[0].strip()
        cand_hdr = repo_root / rel_hdr
        if cand_hdr.is_file():
            file_path = cand_hdr

    raw_bytes = file_path.stat().st_size if (file_path is not None and file_path.is_file()) else 0
    emitted_bytes = len(content.encode("utf-8"))
    savings_pct = round((1.0 - (emitted_bytes / raw_bytes)) * 100.0, 1) if raw_bytes > 0 else None
    return {
        "ok": True,
        "target": target,
        "file_path": str(file_path) if file_path else "",
        "decl": resolved_decl,
        "with_proofs": bool(with_proofs),
        "raw_bytes": raw_bytes,
        "emitted_bytes": emitted_bytes,
        "savings_pct": savings_pct,
        "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
        "content": content,
    }


def global_premise_scout(
    sketch_steps: Sequence[str] | str,
    *,
    target_goal: str = "",
    layers: str | Sequence[str] | None = None,
    purity: str = "pure",
    include_divergences: bool = True,
    include_oai_ideas: bool = False,
    per_step_limit: int = 8,
    db_path: str | Path | None = None,
) -> dict[str, Any]:
    """LeanSearch v2 style Global Premise Retrieval across sketch steps, tiered by reusability + divergence warnings."""
    t0 = time.monotonic()
    if isinstance(sketch_steps, str):
        raw_lines = [ln.strip() for ln in sketch_steps.splitlines() if ln.strip()]
        steps = [re.sub(r"^(?:\d+[.)]\s*|[-*]\s*)", "", ln).strip() for ln in raw_lines]
        steps = [s for s in steps if s]
    else:
        steps = [str(s).strip() for s in sketch_steps if str(s).strip()]

    queries: list[tuple[str, str]] = []
    if target_goal.strip():
        queries.append(("target_goal", target_goal.strip()))
    for idx, st in enumerate(steps):
        queries.append((f"step_{idx + 1}", st))
    if not queries:
        return {"ok": False, "error": "Provide non-empty sketch_steps or target_goal."}

    l1_map: dict[str, dict[str, Any]] = {}
    l2_map: dict[str, dict[str, Any]] = {}
    l3_map: dict[str, dict[str, Any]] = {}
    idiom_map: dict[str, dict[str, Any]] = {}
    per_step_hits: list[dict[str, Any]] = []

    eff_layers = layers
    if include_oai_ideas and eff_layers is None and purity == "pure":
        # Run primary pure query + supplementary OAI idea query separately so PURE default stays unpolluted
        pass

    for label, q in queries:
        res_d = search_decls(
            q,
            layers=eff_layers,
            purity=purity,
            limit=max(1, min(20, int(per_step_limit))),
            rerank="structural",
            db_path=db_path,
        )
        res_p = search_proofs(q, layers=eff_layers, limit=3, db_path=db_path)

        step_names: list[str] = []
        for m in res_d.get("matches", []):
            fn = str(m["full_name"])
            step_names.append(fn)
            tier = m.get("reuse_tier", "L2_SLICE_SAME_TOOLCHAIN")
            if tier == "L1_DIRECT_IMPORT":
                l1_map.setdefault(fn, m)
            elif tier == "L3_PORT_CROSS_TOOLCHAIN":
                l3_map.setdefault(fn, m)
            else:
                l2_map.setdefault(fn, m)

        if include_oai_ideas:
            res_oai = search_decls(
                q,
                layers="OAI",
                purity="oai",
                limit=min(4, max(1, int(per_step_limit))),
                rerank="structural",
                db_path=db_path,
            )
            for m in res_oai.get("matches", []):
                fn = str(m["full_name"])
                l3_map.setdefault(fn, m)

        for pr in res_p.get("proofs", []):
            pfn = str(pr["full_name"])
            idiom_map.setdefault(pfn, pr)

        per_step_hits.append(
            {
                "label": label,
                "query": q,
                "expanded_terms": res_d.get("expanded_terms", []),
                "top_decls": step_names[:5],
                "proof_idioms_count": len(res_p.get("proofs", [])),
            }
        )

    pitfall_warnings: list[dict[str, Any]] = []
    if include_divergences:
        kw_counts: Counter[str] = Counter()
        for _, q in queries:
            for tok in normalize_math_tokens(q, max_tokens=20).split():
                if len(tok) >= 4 and tok not in _FTS_LOW_INFO_TOKENS:
                    kw_counts[tok] += 1
        top_kws = [k for k, _ in kw_counts.most_common(4)]
        if top_kws:
            div_res = search_papers(
                " ".join(top_kws),
                only_divergences=True,
                with_notes=True,
                purity=purity,
                limit=5,
                db_path=db_path,
            )
            for p_item in div_res.get("papers", []):
                pitfall_warnings.append(
                    {
                        "paper_id": p_item["paper_id"],
                        "title": p_item["title"],
                        "arxiv_id": p_item["arxiv_id"],
                        "notes_excerpt": p_item.get("notes_excerpt", ""),
                    }
                )

    l1_list = sorted(l1_map.values(), key=lambda m: -float(m.get("score", 0.0)))
    l2_list = sorted(l2_map.values(), key=lambda m: -float(m.get("score", 0.0)))
    l3_list = sorted(l3_map.values(), key=lambda m: -float(m.get("score", 0.0))) if include_oai_ideas else []
    idioms_list = list(idiom_map.values())

    return {
        "ok": True,
        "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
        "steps_count": len(queries),
        "l1_direct_imports": l1_list[:30],
        "l2_slice_candidates": l2_list[:25],
        "l3_oai_ideas": l3_list[:15],
        "tactic_idioms": idioms_list[:12],
        "pitfall_warnings": pitfall_warnings,
        "per_step_hits": per_step_hits,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="pf_fp_index.py",
        description="Unified SQLite FTS5 Search & RAG Index for Formal Papers, PaperLib, Mathlib, Physlib & TauCeti.",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_build = sub.add_parser("build", help="Build unified SQLite FTS5 index.")
    p_build.add_argument("--db", default=None)
    p_build.add_argument("--formal-papers", default=None)
    p_build.add_argument("--corpus", default=None)
    p_build.add_argument("--hub-dir", default=None, help="Path to primary Mathlib/Physlib Lake workspace.")
    p_build.add_argument("--oai-math", default=None)
    p_build.add_argument("--workers", type=int, default=12)
    p_build.add_argument("--skip-mathlib", action="store_true")
    p_build.add_argument("--skip-papers", action="store_true")
    p_build.add_argument("--skip-oai", action="store_true")
    p_build.add_argument("--json", action="store_true")

    p_stats = sub.add_parser("stats", help="Show index statistics.")
    p_stats.add_argument("--db", default=None)
    p_stats.add_argument("--json", action="store_true")

    p_sd = sub.add_parser("search-decls", help="Search Lean declarations across indexed layers.")
    p_sd.add_argument("query", nargs="?", default="")
    p_sd.add_argument("--layer", default=None, help="Comma-separated layers (Mathlib,Physlib,TauCeti,Cslib,CslibFrontier,PaperLib,Paper,OAI).")
    p_sd.add_argument("--kind", default=None, help="Comma-separated decl kinds (theorem,lemma,def,structure,class,megatheorem,...).")
    p_sd.add_argument("--purity", choices=("pure", "all", "megatheorem", "oai"), default="pure")
    p_sd.add_argument("--topic", default=None)
    p_sd.add_argument("--arxiv-cat", default=None)
    p_sd.add_argument("--limit", type=int, default=30)
    p_sd.add_argument("--db", default=None)
    p_sd.add_argument("--json", action="store_true")

    p_sp = sub.add_parser("search-papers", help="Search formalized research papers.")
    p_sp.add_argument("query", nargs="?", default="")
    p_sp.add_argument("--arxiv-cat", default=None)
    p_sp.add_argument("--year-min", type=int, default=None)
    p_sp.add_argument("--purity", choices=("pure", "all", "megatheorem", "oai"), default="pure")
    p_sp.add_argument("--with-notes", action="store_true")
    p_sp.add_argument("--only-divergences", action="store_true")
    p_sp.add_argument("--limit", type=int, default=20)
    p_sp.add_argument("--db", default=None)
    p_sp.add_argument("--json", action="store_true")

    p_sr = sub.add_parser("search-proofs", help="Retrieve PURE Lean 4.36 proof patterns for a goal/signature.")
    p_sr.add_argument("goal")
    p_sr.add_argument("--layer", default=None)
    p_sr.add_argument("--arxiv-cat", default=None)
    p_sr.add_argument("--limit", type=int, default=10)
    p_sr.add_argument("--db", default=None)
    p_sr.add_argument("--json", action="store_true")

    p_mg = sub.add_parser("megatheorems", help="Search/list @megatheorem declarations in PaperLib.")
    p_mg.add_argument("query", nargs="?", default="")
    p_mg.add_argument("--topic", default=None)
    p_mg.add_argument("--limit", type=int, default=50)
    p_mg.add_argument("--db", default=None)
    p_mg.add_argument("--json", action="store_true")

    p_pi = sub.add_parser("paper-info", help="Show detailed metadata, declarations, and notes for one paper.")
    p_pi.add_argument("paper_id")
    p_pi.add_argument("--with-lean", action="store_true")
    p_pi.add_argument("--db", default=None)
    p_pi.add_argument("--corpus", default=None)
    p_pi.add_argument("--json", action="store_true")

    p_rl = sub.add_parser("read-api", help="Read Lean file/module/decl with proof bodies omitted via read_lean.py.")
    p_rl.add_argument("target")
    p_rl.add_argument("--decl", default=None)
    p_rl.add_argument("-L", "--lines", default=None)
    p_rl.add_argument("--with-proofs", action="store_true")
    p_rl.add_argument("--no-comments", action="store_true")
    p_rl.add_argument("--max-lines", type=int, default=240)
    p_rl.add_argument("--max-bytes", type=int, default=14000)
    p_rl.add_argument("--db", default=None)
    p_rl.add_argument("--json", action="store_true")

    p_gs = sub.add_parser("global-scout", help="Global premise retrieval across multiple proof-sketch steps.")
    p_gs.add_argument("steps", nargs="+", help="Sketch steps or goal statements.")
    p_gs.add_argument("--target-goal", default="")
    p_gs.add_argument("--layer", default=None)
    p_gs.add_argument("--purity", choices=("pure", "all", "megatheorem", "oai"), default="pure")
    p_gs.add_argument("--include-oai", action="store_true")
    p_gs.add_argument("--no-divergences", action="store_true")
    p_gs.add_argument("--limit", type=int, default=8)
    p_gs.add_argument("--db", default=None)
    p_gs.add_argument("--json", action="store_true")

    args = parser.parse_args(argv)
    if args.cmd == "build":
        res = build_index(
            db_path=args.db,
            formal_papers_dir=args.formal_papers,
            corpus_dir=args.corpus,
            hub_dir=args.hub_dir,
            oai_math_dir=args.oai_math,
            workers=args.workers,
            skip_mathlib=bool(args.skip_mathlib),
            skip_papers=bool(args.skip_papers),
            skip_oai=bool(args.skip_oai),
        )
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res.get("ok") else 1

    if args.cmd == "stats":
        res = get_stats(db_path=args.db)
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res.get("ok") else 1

    if args.cmd == "search-decls":
        res = search_decls(
            args.query,
            layers=args.layer,
            kind=args.kind,
            purity=args.purity,
            topic=args.topic,
            arxiv_cat=args.arxiv_cat,
            limit=args.limit,
            db_path=args.db,
        )
        if args.json:
            print(json.dumps(res, indent=2, ensure_ascii=False))
        else:
            print(f"Found {res['count']} decl(s) in {res['elapsed_ms']}ms [purity={args.purity}]:")
            for m in res["matches"]:
                print(f"  [{m['layer']}|{m['purity']}] {m['full_name']} ({m['module']}:{m['line']}) :: {m['signature'][:120]}")
        return 0

    if args.cmd == "search-papers":
        res = search_papers(
            args.query,
            arxiv_cat=args.arxiv_cat,
            year_min=args.year_min,
            purity=args.purity,
            with_notes=bool(args.with_notes),
            only_divergences=bool(args.only_divergences),
            limit=args.limit,
            db_path=args.db,
        )
        if args.json:
            print(json.dumps(res, indent=2, ensure_ascii=False))
        else:
            print(f"Found {res['count']} paper(s) in {res['elapsed_ms']}ms:")
            for p in res["papers"]:
                print(f"  [{p['purity']}] {p['paper_id']} ({p['year']}, {','.join(p['arxiv_cats'])}) - {p['title']}")
        return 0

    if args.cmd == "search-proofs":
        res = search_proofs(
            args.goal,
            layers=args.layer,
            arxiv_cat=args.arxiv_cat,
            limit=args.limit,
            db_path=args.db,
        )
        if args.json:
            print(json.dumps(res, indent=2, ensure_ascii=False))
        else:
            print(f"Found {res['count']} PURE proof pattern(s) in {res['elapsed_ms']}ms:")
            for pr in res["proofs"]:
                print(f"  [{pr['layer']}] {pr['full_name']} (tactics: {','.join(pr['tactics'])})")
                print(f"    sig: {pr['signature'][:140]}")
        return 0

    if args.cmd == "megatheorems":
        res = list_megatheorems(args.query, topic=args.topic, limit=args.limit, db_path=args.db)
        if args.json:
            print(json.dumps(res, indent=2, ensure_ascii=False))
        else:
            print(f"Found {res['count']} megatheorem(s) in {res['elapsed_ms']}ms:")
            for mg in res["megatheorems"]:
                print(f"  [{mg['topic_l1']}/{mg['topic_l2']}] {mg['full_name']} ({mg['module']}:{mg['line']})")
        return 0

    if args.cmd == "paper-info":
        res = get_paper_info(
            args.paper_id,
            with_lean=bool(args.with_lean),
            db_path=args.db,
        )
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res.get("ok") else 1

    if args.cmd == "read-api":
        res = read_lean_api(
            args.target,
            decl=args.decl,
            lines=args.lines,
            with_proofs=bool(args.with_proofs),
            no_comments=bool(args.no_comments),
            max_lines=args.max_lines,
            max_bytes=args.max_bytes,
            db_path=args.db,
        )
        if args.json:
            print(json.dumps(res, indent=2, ensure_ascii=False))
        else:
            print(res.get("content") or res.get("error", ""))
        return 0 if res.get("ok") else 1

    if args.cmd == "global-scout":
        res = global_premise_scout(
            args.steps,
            target_goal=args.target_goal,
            layers=args.layer,
            purity=args.purity,
            include_divergences=not args.no_divergences,
            include_oai_ideas=bool(args.include_oai),
            per_step_limit=args.limit,
            db_path=args.db,
        )
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res.get("ok") else 1

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
