#!/usr/bin/env python3
"""Lean 4 Terminal Purity, Surface Residue & Honesty Auditor.

Combines fast source-level residue/honesty checks with a live Lean 4 `CollectAxioms`
metaprogram to verify:
1. Zero forbidden source tokens (`sorry`, `admit`, `axiom`, `opaque`, `native_decide`,
   `implemented_by`, `unsafe`).
2. Zero empty `structure ... where` blocks.
3. Zero suspicious carrier/oracle hypothesis tokens or tautological `(h : T) : T` caps.
4. Transitive axiom closure of every audited declaration is a subset of
   `[propext, Classical.choice, Quot.sound]`.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import pf_env  # noqa: E402


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_ALL_RE = re.compile(
    r"(#exit\b|"
    r"\bimport\s+all\b|"
    r"@\[(?:[^\[\]]|\[[^\]]*\])*\b(?:csimp|extern|implemented_by|init|builtin_init)\b(?:[^\[\]]|\[[^\]]*\])*\]|"
    r"\battribute\s+\[(?:[^\[\]]|\[[^\]]*\])*\b(?:csimp|extern|implemented_by|init|builtin_init)\b|"
    r"\b(?:sorry|sorryAx|admit|axiom|opaque|native_decide|implemented_by|unsafe|partial)\b|"
    r"\b(?:elab|elab_rules|macro|macro_rules|run_cmd|run_tac|initialize|addDecl|axiomDecl|Declaration\.axiomDecl)\b|"
    r"\bdecide\b[^\n]*\+native\b|"
    r"\b(?:Lean\.)?(?:ofReduceBool|trustCompiler)\b|"
    r"\bset_option\s+warn\.sorry\b)"
)
FORBIDDEN_NO_SORRY_RE = re.compile(
    r"(#exit\b|"
    r"\bimport\s+all\b|"
    r"@\[(?:[^\[\]]|\[[^\]]*\])*\b(?:csimp|extern|implemented_by|init|builtin_init)\b(?:[^\[\]]|\[[^\]]*\])*\]|"
    r"\battribute\s+\[(?:[^\[\]]|\[[^\]]*\])*\b(?:csimp|extern|implemented_by|init|builtin_init)\b|"
    r"\b(?:sorryAx|admit|axiom|opaque|native_decide|implemented_by|unsafe|partial)\b|"
    r"\b(?:elab|elab_rules|macro|macro_rules|run_cmd|run_tac|initialize|addDecl|axiomDecl|Declaration\.axiomDecl)\b|"
    r"\bdecide\b[^\n]*\+native\b|"
    r"\b(?:Lean\.)?(?:ofReduceBool|trustCompiler)\b|"
    r"\bset_option\s+warn\.sorry\b)"
)

STRUCT_RE = re.compile(r"^\s*structure\s+((?:«[^»]+»|[A-Za-z_][A-Za-z0-9_']*)(?:\.(?:«[^»]+»|[A-Za-z0-9_']+))*)\b.*\bwhere\s*$")
STRUCT_STOP_RE = re.compile(
    r"^\s*(?:structure|class|inductive|def|abbrev|theorem|lemma|instance|namespace|section|end)\b"
)
FIELD_RE = re.compile(
    r"^\s+(?:(?:private|protected)\s+)?(?:«[^»]+»|[^\W\d][A-Za-z0-9_'α-ωΑ-Ω]*)(?:\s+(?:«[^»]+»|[^\W\d][A-Za-z0-9_'α-ωΑ-Ω]*))*\s*:(?!=)"
)

_ATTR_ONE_RE = r"@\[(?:[^\[\]]|\[[^\]]*\])*\]"
_DECL_MOD_RE = rf"(?:(?:{_ATTR_ONE_RE}|public|noncomputable|private|protected|partial|unsafe|local|scoped)\s+)*"
_IDENT_PART_RE = r"(?:«[^»]+»|[A-Za-z_][A-Za-z0-9_']*)"
_DECL_NAME_RE = rf"({_IDENT_PART_RE}(?:\.{_IDENT_PART_RE})*)"
DECL_START_RE = re.compile(rf"^\s*{_DECL_MOD_RE}(?:theorem|lemma|def|abbrev)\s+{_DECL_NAME_RE}")
_DECL_KIND_AND_NAME_RE = re.compile(rf"^(theorem|lemma|def|abbrev)\s+{_DECL_NAME_RE}")
_DECL_MODIFIER_STEP_RE = re.compile(r"^(?:public|noncomputable|private|protected|partial|unsafe|local|scoped)(?=\s|$)")
_STOP_BODY_RE = re.compile(
    r"^\s*(?:end(?:\s|$)|namespace\s|section(?:\s|$)|mutual(?:\s|$)|"
    r"(?:private\s+|protected\s+)?(?:structure|class|inductive|instance|example|attribute)\b|#)"
)

SUSPICIOUS_HYP_RE = re.compile(
    r"\b(Postulate|Axiom|Assumption|Premise|Oracle|Opaque|Admitted|Placeholder|Fake)\b"
)


def strip_comments_and_strings(text: str) -> str:
    """Strip Lean comments, strings, raw strings `r#\"...\"#`, and keep `{...}` inside `s!`/`m!`/`f!` strings."""
    out: list[str] = []
    n = len(text)

    def _emit_blank(seg_start: int, seg_end: int) -> None:
        for idx_b in range(seg_start, seg_end):
            out.append("\n" if text[idx_b] == "\n" else " ")

    def _scan_interp(start: int) -> int:
        # start points at `s`, `m`, or `f` followed by `!"`
        out.extend((" ", " ", " "))
        idx = start + 3
        while idx < n:
            ch = text[idx]
            if ch == "\\":
                if idx + 1 < n:
                    _emit_blank(idx, idx + 2)
                    idx += 2
                else:
                    out.append(" ")
                    idx += 1
                continue
            if ch == "{":
                out.append(" ")
                idx = _scan_code(idx + 1, stop_on_rbrace=True)
                if idx < n and text[idx] == "}":
                    out.append(" ")
                    idx += 1
                continue
            if ch == '"':
                out.append(" ")
                return idx + 1
            out.append("\n" if ch == "\n" else " ")
            idx += 1
        return idx

    def _scan_code(start: int, stop_on_rbrace: bool = False) -> int:
        i = start
        block_depth = 0
        brace_depth = 0

        while i < n:
            ch = text[i]
            nxt = text[i + 1] if i + 1 < n else ""

            if block_depth:
                if ch == "/" and nxt == "-":
                    block_depth += 1
                    out.extend((" ", " "))
                    i += 2
                    continue
                if ch == "-" and nxt == "/":
                    block_depth -= 1
                    out.extend((" ", " "))
                    i += 2
                    continue
                out.append("\n" if ch == "\n" else " ")
                i += 1
                continue

            if ch == "/" and nxt == "-":
                block_depth = 1
                out.extend((" ", " "))
                i += 2
                continue
            if ch == "-" and nxt == "-":
                out.extend((" ", " "))
                i += 2
                while i < n and text[i] != "\n":
                    out.append(" ")
                    i += 1
                continue

            # Char literals `'a'` or `'\n'`
            if ch == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'")):
                if nxt == "\\":
                    j = i + 2
                    if j < n and text[j] != "\n":
                        j += 1
                        while j < n and text[j] not in ("'", "\n") and j - i <= 8:
                            j += 1
                        if j < n and text[j] == "'":
                            _emit_blank(i, j + 1)
                            i = j + 1
                            continue
                elif nxt not in ("'", "\n", "") and i + 2 < n and text[i + 2] == "'":
                    out.extend((" ", " ", " "))
                    i += 3
                    continue

            # Raw strings `r#"..."#`, `r##"..."##`, etc.
            if ch == "r" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'")):
                h = i + 1
                while h < n and text[h] == "#":
                    h += 1
                if h > i + 1 and h < n and text[h] == '"':
                    closer = '"' + ("#" * (h - (i + 1)))
                    _emit_blank(i, h + 1)
                    i = h + 1
                    end_pos = text.find(closer, i)
                    if end_pos == -1:
                        _emit_blank(i, n)
                        return n
                    _emit_blank(i, end_pos + len(closer))
                    i = end_pos + len(closer)
                    continue

            # Interpolated strings `s!"..."`, `m!"..."`, `f!"..."`
            if ch in ("s", "m", "f") and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'")) and text[i + 1 : i + 3] == '!"':
                i = _scan_interp(i)
                continue

            # Regular string literal `"..."`
            if ch == '"':
                out.append(" ")
                i += 1
                escape = False
                while i < n:
                    sc = text[i]
                    if escape:
                        escape = False
                        out.append("\n" if sc == "\n" else " ")
                        i += 1
                        continue
                    if sc == "\\":
                        escape = True
                        out.append(" ")
                        i += 1
                        continue
                    if sc == '"':
                        out.append(" ")
                        i += 1
                        break
                    out.append("\n" if sc == "\n" else " ")
                    i += 1
                continue

            if stop_on_rbrace:
                if ch == "{":
                    brace_depth += 1
                elif ch == "}":
                    if brace_depth == 0:
                        return i
                    brace_depth -= 1

            out.append(ch)
            i += 1

        return i

    _scan_code(0, stop_on_rbrace=False)
    return "".join(out)


def _strip_leading_attrs_offset(line: str) -> int:
    """Return index in `line` past leading whitespace and balanced `@[...]` attribute blocks."""
    i = 0
    n = len(line)
    while i < n:
        while i < n and line[i].isspace():
            i += 1
        if line[i : i + 2] == "@[":
            depth = 1
            j = i + 2
            while j < n and depth > 0:
                if line[j] == "[":
                    depth += 1
                elif line[j] == "]":
                    depth -= 1
                j += 1
            if depth == 0:
                i = j
                continue
        break
    return i


def match_decl_start(line: str) -> tuple[str, str, int] | None:
    """Parse declaration start on `line`, returning `(kind, name, after_name_offset)` or None."""
    i = _strip_leading_attrs_offset(line)
    n = len(line)
    while i < n:
        m_mod = _DECL_MODIFIER_STEP_RE.match(line[i:])
        if not m_mod:
            break
        i += m_mod.end()
        while i < n and line[i].isspace():
            i += 1
    m = _DECL_KIND_AND_NAME_RE.match(line[i:])
    if not m:
        return None
    kind = m.group(1)
    name = m.group(2)
    after_off = i + m.end()
    # Skip optional universe binders `.{u, v}` immediately attached to decl name
    rest = line[after_off:]
    m_univ = re.match(r"\.\{[^}]*\}", rest)
    if m_univ:
        after_off += m_univ.end()
    return kind, name, after_off


def _normalize_expr(s: str) -> str:
    s = re.sub(r"\s+", " ", s.strip())
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        balanced = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    balanced = False
                    break
        if balanced and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _split_decl_binders_detailed(sig: str) -> tuple[list[tuple[str, str, str]], str]:
    """Extract top-level `( )`, `{ }`, `[ ]` binders with bracket kind and return type before `:=` or `where`."""
    binders: list[tuple[str, str, str]] = []
    i = 0
    n = len(sig)
    paren = 0
    bracket = 0
    brace = 0
    ret_colon_idx: int | None = None
    closer_for = {"(": ")", "{": "}", "[": "]"}

    while i < n:
        ch = sig[i]
        if paren == 0 and bracket == 0 and brace == 0:
            if ch in closer_for:
                opener = ch
                start = i + 1
                p_d = 1 if opener == "(" else 0
                b_d = 1 if opener == "[" else 0
                br_d = 1 if opener == "{" else 0
                j = start
                while j < n and (p_d > 0 or b_d > 0 or br_d > 0):
                    cj = sig[j]
                    if cj == "(":
                        p_d += 1
                    elif cj == ")":
                        p_d = max(0, p_d - 1)
                    elif cj == "[":
                        b_d += 1
                    elif cj == "]":
                        b_d = max(0, b_d - 1)
                    elif cj == "{":
                        br_d += 1
                    elif cj == "}":
                        br_d = max(0, br_d - 1)
                    j += 1
                inner = sig[start : j - 1] if (p_d == 0 and b_d == 0 and br_d == 0) else sig[start:j]
                d2 = 0
                found_colon = False
                for k, c2 in enumerate(inner):
                    if c2 in "([{":
                        d2 += 1
                    elif c2 in ")]}":
                        d2 = max(0, d2 - 1)
                    elif c2 == ":" and d2 == 0 and inner[k : k + 2] != ":=":
                        bnames = inner[:k].strip()
                        btype = inner[k + 1 :].strip()
                        binders.append((opener, bnames, btype))
                        found_colon = True
                        break
                if not found_colon and opener == "[" and inner.strip():
                    binders.append((opener, "", inner.strip()))
                i = j
                continue
            if ch == ":" and sig[i : i + 2] != ":=":
                ret_colon_idx = i
                break
            if sig[i : i + 2] == ":=":
                break
            if re.match(r"where\b", sig[i:]) and (i == 0 or not (sig[i - 1].isalnum() or sig[i - 1] == "_")):
                break
        if ch == "(":
            paren += 1
        elif ch == ")":
            paren = max(0, paren - 1)
        elif ch == "[":
            bracket += 1
        elif ch == "]":
            bracket = max(0, bracket - 1)
        elif ch == "{":
            brace += 1
        elif ch == "}":
            brace = max(0, brace - 1)
        i += 1

    ret_type = ""
    if ret_colon_idx is not None:
        rest = sig[ret_colon_idx + 1 :]
        p = b = br = 0
        end_idx = len(rest)
        for idx in range(len(rest)):
            c = rest[idx]
            if c == "(":
                p += 1
            elif c == ")":
                p = max(0, p - 1)
            elif c == "[":
                b += 1
            elif c == "]":
                b = max(0, b - 1)
            elif c == "{":
                br += 1
            elif c == "}":
                br = max(0, br - 1)
            elif p == 0 and b == 0 and br == 0:
                if rest[idx : idx + 2] == ":=":
                    end_idx = idx
                    break
                if re.match(r"where\b", rest[idx:]) and (idx == 0 or not (rest[idx - 1].isalnum() or rest[idx - 1] == "_")):
                    end_idx = idx
                    break
        ret_type = rest[:end_idx].strip()
    return binders, ret_type


def _split_decl_binders_and_ret(sig: str) -> tuple[list[tuple[str, str]], str]:
    """Extract top-level `(names : type)` binders and return type before `:=` or `where`."""
    detailed, ret_type = _split_decl_binders_detailed(sig)
    return [(bnames, btype) for _, bnames, btype in detailed], ret_type


def audit_surface_text(text: str, filename: str = "<snippet>", allow_sorry: bool = False) -> dict[str, Any]:
    """Audit Lean source text for forbidden tokens, empty structures, and circular caps."""
    stripped = strip_comments_and_strings(text)
    lines = stripped.splitlines()

    forbidden_re = FORBIDDEN_NO_SORRY_RE if allow_sorry else FORBIDDEN_ALL_RE
    forbidden_hits: list[dict[str, Any]] = []
    for lno, line in enumerate(lines, start=1):
        for m in forbidden_re.finditer(line):
            forbidden_hits.append({"file": filename, "line": lno, "token": m.group(1)})

    empty_structures: list[dict[str, Any]] = []
    i = 0
    while i < len(lines):
        sm = STRUCT_RE.match(lines[i])
        if not sm:
            i += 1
            continue
        sname = sm.group(1)
        j = i + 1
        has_field = False
        while j < len(lines):
            if STRUCT_STOP_RE.match(lines[j]):
                break
            if FIELD_RE.match(lines[j]):
                has_field = True
                break
            j += 1
        if not has_field:
            empty_structures.append({"file": filename, "line": i + 1, "structure": sname})
        i += 1

    suspicious_hyps: list[dict[str, Any]] = []
    tautological_hyps: list[dict[str, Any]] = []

    idx = 0
    while idx < len(lines):
        parsed_decl = match_decl_start(lines[idx])
        if not parsed_decl:
            idx += 1
            continue
        decl_kind, decl_name, after_name_off = parsed_decl
        start_line = idx + 1
        chunk_lines = [lines[idx][after_name_off:]]
        k = idx + 1
        while k < len(lines) and k - idx < 40:
            if ":=" in chunk_lines[-1]:
                break
            if k > idx and match_decl_start(lines[k]):
                break
            chunk_lines.append(lines[k])
            if ":=" in lines[k]:
                break
            k += 1
        after_name = " ".join(chunk_lines)
        binders, ret_type = _split_decl_binders_and_ret(after_name)
        ret_norm = _normalize_expr(ret_type)

        for bnames, btype in binders:
            b_norm = _normalize_expr(btype)
            if SUSPICIOUS_HYP_RE.search(btype) or SUSPICIOUS_HYP_RE.search(decl_name):
                suspicious_hyps.append(
                    {
                        "file": filename,
                        "line": start_line,
                        "decl": decl_name,
                        "binder": bnames,
                        "type": btype.strip(),
                    }
                )
            if decl_kind in ("theorem", "lemma") and ret_norm and b_norm:
                if b_norm == ret_norm:
                    tautological_hyps.append(
                        {
                            "file": filename,
                            "line": start_line,
                            "decl": decl_name,
                            "binder": bnames,
                            "type": btype.strip(),
                            "conclusion": ret_type.strip(),
                        }
                    )
        idx = max(idx + 1, k)

    passed = (
        len(forbidden_hits) == 0
        and len(empty_structures) == 0
        and len(tautological_hyps) == 0
    )
    return {
        "ok": passed,
        "file": filename,
        "forbidden_hits": forbidden_hits,
        "empty_structures": empty_structures,
        "suspicious_hypotheses": suspicious_hyps,
        "tautological_hypotheses": tautological_hyps,
    }


_LEAN_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")


def _unclosed_scopes_detailed(stripped_text: str) -> list[tuple[str, str]]:
    """Return stack of unclosed `(kind, name)` scopes (`namespace`|`section`|`mutual`) in outer-to-inner order."""
    stack: list[tuple[str, str]] = []
    ns_rx = re.compile(r"^\s*(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*)*(?:public\s+)?namespace\s+([A-Za-z0-9_.']+)\s*$")
    sec_rx = re.compile(r"^\s*(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*)*(?:(?:public|private|noncomputable|meta)\s+)*section(?:\s+([A-Za-z0-9_.']+))?\s*$")
    mut_rx = re.compile(r"^\s*mutual\s*$")
    end_rx = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.']+))?\s*$")
    for line in stripped_text.splitlines():
        if ns_m := ns_rx.match(line):
            for part in ns_m.group(1).split("."):
                stack.append(("namespace", part))
        elif sec_m := sec_rx.match(line):
            tgt = sec_m.group(1) or ""
            parts = tgt.split(".") if tgt else [""]
            for part in parts:
                stack.append(("section", part))
        elif mut_rx.match(line):
            stack.append(("mutual", ""))
        elif end_m := end_rx.match(line):
            tgt = end_m.group(1) or ""
            pop_cnt = len(tgt.split(".")) if tgt and "." in tgt else 1
            for _ in range(pop_cnt):
                if stack:
                    stack.pop()
    return stack


def _unclosed_scope_ends(stripped_text: str) -> list[str]:
    """Return closing `end` commands for any unclosed `namespace`/`section`/`mutual` scopes."""
    closing: list[str] = []
    for _, nm in reversed(_unclosed_scopes_detailed(stripped_text)):
        closing.append(f"end {nm}" if nm else "end")
    return closing


def _build_file_axiom_audit_source(
    file_path: Path,
    nonce: str | None = None,
    allow_megatheorems: bool = False,
) -> tuple[str, str]:
    """Append a Lean 4 CollectAxioms check covering all declarations defined in file_path."""
    token = nonce or secrets.token_hex(8)
    raw = file_path.read_text(encoding="utf-8")
    stripped = strip_comments_and_strings(raw)
    lines = raw.splitlines()
    stripped_lines = stripped.splitlines()

    import_end = 0
    has_import_lean = False
    is_module = False
    for idx, line in enumerate(stripped_lines):
        s = line.strip()
        if s == "module" and import_end == 0:
            is_module = True
            import_end = idx + 1
        elif s.startswith("import ") or s.startswith("public import ") or s.startswith("meta import "):
            import_end = idx + 1
            if re.match(r"^(?:public\s+|meta\s+)*import\s+Lean(?:\s|$)", s):
                has_import_lean = True
        elif s == "":
            if import_end > 0:
                continue
        elif import_end > 0:
            break

    injected = list(lines)
    if not has_import_lean:
        injected.insert(import_end, "meta import Lean" if is_module else "import Lean")

    closing_ends = _unclosed_scope_ends(stripped)
    close_block = ("\n" + "\n".join(closing_ends)) if closing_ends else ""
    mega_gate_cond = "true" if allow_megatheorems else "directMega.isEmpty && megaAxioms.isEmpty"

    mega_forbid_log = (
        ""
        if allow_megatheorems
        else """    for ax in directMega do
      _root_.Lean.logError m!"PF_MEGATHEOREM_DIRECT_FORBIDDEN: {ax}"
    for ax in megaAxioms do
      _root_.Lean.logError m!"PF_MEGATHEOREM_AXIOM_FORBIDDEN: {ax}"
"""
    )

    audit_block = f"""{close_block}

-- === lean4-pathfinder terminal axiom audit ===
section PFPathfinderAxiomAudit_{token}
#eval show _root_.Lean.Elab.Command.CommandElabM _root_.Unit from do
  let env : _root_.Lean.Environment ← (_root_.Lean.MonadEnv.getEnv : _root_.Lean.Elab.Command.CommandElabM _root_.Lean.Environment)
  let allowed : _root_.List _root_.Lean.Name := [``_root_.propext, ``_root_.Classical.choice, ``_root_.Quot.sound]
  let isMegaAx (ax : _root_.Lean.Name) : _root_.Bool :=
    match ax with
    | .str _ "megatheoremAx" => true
    | _ => false
  let localConsts := (_root_.Lean.Environment.constants env).map₂.toList
  let mut directBad : _root_.Array (_root_.Lean.Name × _root_.String) := #[]
  let mut directMega : _root_.Array _root_.Lean.Name := #[]
  let mut badAxioms : _root_.Array _root_.Lean.Name := #[]
  let mut megaAxioms : _root_.Array _root_.Lean.Name := #[]
  let mut audited : _root_.Nat := 0
  for (n, ci) in localConsts do
    audited := audited + 1
    match ci with
    | _root_.Lean.ConstantInfo.axiomInfo _ =>
        if isMegaAx n then
          directMega := directMega.push n
        else if !(allowed.contains n) then
          directBad := directBad.push (n, "project axiom")
    | _root_.Lean.ConstantInfo.opaqueInfo _ =>
        directBad := directBad.push (n, "project opaque")
    | _ => _root_.Pure.pure ()
    let axs ← _root_.Lean.collectAxioms n
    for ax in axs do
      if !(allowed.contains ax) then
        if isMegaAx ax then
          if !(megaAxioms.contains ax) then
            megaAxioms := megaAxioms.push ax
        else if !(badAxioms.contains ax) then
          badAxioms := badAxioms.push ax
  _root_.IO.println s!"PF_AXIOM_AUDIT_COUNT={{audited}}"
  for ax in directMega do
    _root_.IO.println s!"PF_DIRECT_MEGA: {{ax}}"
  for ax in megaAxioms do
    _root_.IO.println s!"PF_MEGATHEOREM_AXIOM: {{ax}}"
  if directBad.isEmpty && badAxioms.isEmpty && {mega_gate_cond} then
    _root_.IO.println "PF_AXIOM_AUDIT_PASSED_{token}"
  else
    for (n, k) in directBad do
      _root_.Lean.logError m!"PF_DIRECT_BAD: {{n}} -> {{k}}"
    for ax in badAxioms do
      _root_.Lean.logError m!"PF_BAD_AXIOM: {{ax}}"
{mega_forbid_log}    _root_.Lean.throwError "PF_AXIOM_AUDIT_FAILED_{token}"
end PFPathfinderAxiomAudit_{token}
"""
    return "\n".join(injected) + audit_block, token


def _build_module_axiom_audit_source(
    module_name: str,
    prefix: str,
    nonce: str | None = None,
    allow_megatheorems: bool = False,
) -> tuple[str, str]:
    if not _LEAN_IDENT_RE.fullmatch(module_name):
        raise ValueError(f"Invalid Lean module name: {module_name!r}")
    if not _LEAN_IDENT_RE.fullmatch(prefix):
        raise ValueError(f"Invalid Lean namespace prefix: {prefix!r}")
    token = nonce or secrets.token_hex(8)
    mega_gate_cond = "true" if allow_megatheorems else "directMega.isEmpty && megaAxioms.isEmpty"
    mod_mega_forbid_log = (
        ""
        if allow_megatheorems
        else """    for ax in directMega do
      _root_.Lean.logError m!"PF_MEGATHEOREM_DIRECT_FORBIDDEN: {ax}"
    for ax in megaAxioms do
      _root_.Lean.logError m!"PF_MEGATHEOREM_AXIOM_FORBIDDEN: {ax}"
"""
    )
    src = f"""import {module_name}
import Lean

#eval show _root_.Lean.Elab.Command.CommandElabM _root_.Unit from do
  let env : _root_.Lean.Environment ← (_root_.Lean.MonadEnv.getEnv : _root_.Lean.Elab.Command.CommandElabM _root_.Lean.Environment)
  let allowed : _root_.List _root_.Lean.Name := [``_root_.propext, ``_root_.Classical.choice, ``_root_.Quot.sound]
  let isMegaAx (ax : _root_.Lean.Name) : _root_.Bool :=
    match ax with
    | .str _ "megatheoremAx" => true
    | _ => false
  let mods := env.header.moduleNames
  let pfx : _root_.Lean.Name := `{prefix}
  let metaPfx : _root_.Lean.Name := `PaperLib.Meta
  let targetConsts := (_root_.Lean.Environment.constants env).toList.filter fun (n, _) =>
    match env.getModuleIdxFor? n with
    | some idx =>
        if h : idx.toNat < mods.size then
          let m := mods[idx.toNat]
          pfx.isPrefixOf m && (!metaPfx.isPrefixOf m || metaPfx.isPrefixOf pfx)
        else
          false
    | none => false
  let mut directBad : _root_.Array (_root_.Lean.Name × _root_.String) := #[]
  let mut directMega : _root_.Array _root_.Lean.Name := #[]
  let mut badAxioms : _root_.Array _root_.Lean.Name := #[]
  let mut megaAxioms : _root_.Array _root_.Lean.Name := #[]
  let mut audited : _root_.Nat := 0
  for (n, ci) in targetConsts do
    audited := audited + 1
    match ci with
    | _root_.Lean.ConstantInfo.axiomInfo _ =>
        if isMegaAx n then
          directMega := directMega.push n
        else if !(allowed.contains n) then
          directBad := directBad.push (n, "project axiom")
    | _root_.Lean.ConstantInfo.opaqueInfo _ =>
        directBad := directBad.push (n, "project opaque")
    | _ => _root_.Pure.pure ()
    let axs ← _root_.Lean.collectAxioms n
    for ax in axs do
      if !(allowed.contains ax) then
        if isMegaAx ax then
          if !(megaAxioms.contains ax) then
            megaAxioms := megaAxioms.push ax
        else if !(badAxioms.contains ax) then
          badAxioms := badAxioms.push ax
  _root_.IO.println s!"PF_AXIOM_AUDIT_COUNT={{audited}}"
  for ax in directMega do
    _root_.IO.println s!"PF_DIRECT_MEGA: {{ax}}"
  for ax in megaAxioms do
    _root_.IO.println s!"PF_MEGATHEOREM_AXIOM: {{ax}}"
  if directBad.isEmpty && badAxioms.isEmpty && {mega_gate_cond} then
    _root_.IO.println "PF_AXIOM_AUDIT_PASSED_{token}"
  else
    for (n, k) in directBad do
      _root_.Lean.logError m!"PF_DIRECT_BAD: {{n}} -> {{k}}"
    for ax in badAxioms do
      _root_.Lean.logError m!"PF_BAD_AXIOM: {{ax}}"
{mod_mega_forbid_log}    _root_.Lean.throwError "PF_AXIOM_AUDIT_FAILED_{token}"
"""
    return src, token


def _parse_megatheorems_from_output(combined: str) -> list[str]:
    found: list[str] = []
    for m in re.finditer(r"PF_(?:MEGATHEOREM_AXIOM|DIRECT_MEGA):\s*([^\r\n]+)", combined):
        ax = m.group(1).strip()
        if ax and ax not in found:
            found.append(ax)
    return found


def _infer_audit_requirements(
    files: list[Path] | None = None,
    module: str | None = None,
    texts: list[str] | None = None,
) -> list[str]:
    inferred: list[str] = []
    for txt in texts or []:
        for cap in pf_env.infer_requirements_from_source(txt):
            if cap not in inferred:
                inferred.append(cap)
    for fp in files or []:
        try:
            src_t = fp.read_text(encoding="utf-8", errors="replace")
        except OSError:
            src_t = ""
        for cap in pf_env.infer_requirements_from_source(src_t):
            if cap not in inferred:
                inferred.append(cap)
    if module:
        for cap in pf_env.infer_requirements_from_source(f"import {module}"):
            if cap not in inferred:
                inferred.append(cap)
    return inferred


def run_axiom_audit(
    files: list[Path],
    module: str | None = None,
    prefix: str | None = None,
    project: str | None = None,
    timeout: int = 180,
    require: list[str] | None = None,
    allow_megatheorems: bool = False,
) -> dict[str, Any]:
    cwd = files[0].resolve().parent if files else Path.cwd()
    eff_req = list(require) if require is not None else (
        _infer_audit_requirements(files=files, module=module) or None if project is None else None
    )
    host = pf_env.select_host(project=project, cwd=cwd, require=eff_req)
    host_dir = Path(host["path"])

    reports: list[dict[str, Any]] = []
    all_ok = True
    all_mega: list[str] = []

    if module:
        pfx = prefix or module.split(".")[0]
        src, nonce = _build_module_axiom_audit_source(module, pfx, allow_megatheorems=allow_megatheorems)
        res = pf_env.run_lean_probe(src, host_dir, timeout=timeout, use_json_flag=False)
        combined = res["stdout"] + "\n" + res["stderr"]
        m_cnt = re.search(r"PF_AXIOM_AUDIT_COUNT=(\d+)", combined)
        audited_cnt = int(m_cnt.group(1)) if m_cnt else 0
        mega_axs = _parse_megatheorems_from_output(combined)
        for ax in mega_axs:
            if ax not in all_mega:
                all_mega.append(ax)
        ok = (
            res["ok"]
            and f"PF_AXIOM_AUDIT_PASSED_{nonce}" in combined
            and audited_cnt > 0
            and (allow_megatheorems or not mega_axs)
        )
        if not ok:
            all_ok = False
        reports.append(
            {
                "target": f"module:{module}",
                "ok": ok,
                "axiom_pure": len(mega_axs) == 0,
                "megatheorem_axioms": mega_axs,
                "audited_declarations": audited_cnt,
                "elapsed_s": res["elapsed_s"],
                "errors": [d["full_message"] for d in res["diagnostics"]["errors"]],
                "stdout": res["stdout"].strip(),
            }
        )

    for fp in files:
        src, nonce = _build_file_axiom_audit_source(fp.resolve(), allow_megatheorems=allow_megatheorems)
        res = pf_env.run_lean_probe(src, host_dir, timeout=timeout, use_json_flag=False)
        combined = res["stdout"] + "\n" + res["stderr"]
        m_cnt = re.search(r"PF_AXIOM_AUDIT_COUNT=(\d+)", combined)
        audited_cnt = int(m_cnt.group(1)) if m_cnt else 0
        mega_axs = _parse_megatheorems_from_output(combined)
        for ax in mega_axs:
            if ax not in all_mega:
                all_mega.append(ax)
        ok = (
            res["ok"]
            and f"PF_AXIOM_AUDIT_PASSED_{nonce}" in combined
            and audited_cnt > 0
            and (allow_megatheorems or not mega_axs)
        )
        if not ok:
            all_ok = False
        reports.append(
            {
                "target": str(fp),
                "ok": ok,
                "axiom_pure": len(mega_axs) == 0,
                "megatheorem_axioms": mega_axs,
                "audited_declarations": audited_cnt,
                "elapsed_s": res["elapsed_s"],
                "errors": [d["full_message"] for d in res["diagnostics"]["errors"]],
                "stdout": res["stdout"].strip(),
            }
        )

    return {
        "ok": all_ok,
        "host": str(host_dir),
        "allow_megatheorems": allow_megatheorems,
        "axiom_pure": len(all_mega) == 0,
        "megatheorem_axioms": all_mega,
        "reports": reports,
    }


def _split_imports_and_body(src: str) -> tuple[list[str], str]:
    stripped = strip_comments_and_strings(src)
    lines = src.splitlines()
    s_lines = stripped.splitlines()
    imps: list[str] = []
    body_start = 0
    for idx, sl in enumerate(s_lines):
        st = sl.strip()
        if st.startswith("import ") or st.startswith("public import ") or st.startswith("meta import "):
            imp_clean = re.sub(r"^(?:public|meta)\s+", "", lines[idx].strip())
            imps.append(imp_clean)
            body_start = idx + 1
        elif st == "" or st == "module":
            if body_start > 0 or st == "module":
                body_start = idx + 1
        else:
            break
    return imps, "\n".join(lines[body_start:])


def _extract_qualified_decl_kinds(body: str) -> list[tuple[str, str]]:
    """Extract `(kind, qualified_name)` pairs for public top-level/namespaced declarations."""
    stripped = strip_comments_and_strings(body)
    stack: list[tuple[str, str]] = []
    out: list[tuple[str, str]] = []
    decl_rx = re.compile(
        r"^\s*(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*)*"
        r"(?:(?:noncomputable|private|protected|partial|unsafe|local|scoped|public)\s+)*"
        r"(theorem|lemma|def|abbrev|structure|inductive|class)\s+"
        r"((?:«[^»]+»|[A-Za-z_][A-Za-z0-9_']*)(?:\.(?:«[^»]+»|[A-Za-z0-9_']+))*)"
    )
    ns_rx = re.compile(r"^\s*(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*)*(?:public\s+)?namespace\s+([A-Za-z0-9_.']+)\s*$")
    sec_rx = re.compile(r"^\s*(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*)*(?:(?:public|private|noncomputable|meta)\s+)*section(?:\s+([A-Za-z0-9_.']+))?\s*$")
    mut_rx = re.compile(r"^\s*mutual\s*$")
    end_rx = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.']+))?\s*$")
    for line in stripped.splitlines():
        if m := ns_rx.match(line):
            for part in m.group(1).split("."):
                stack.append(("ns", part))
            continue
        if m := sec_rx.match(line):
            tgt = m.group(1) or ""
            for part in (tgt.split(".") if tgt else [""]):
                stack.append(("sec", part))
            continue
        if mut_rx.match(line):
            stack.append(("mut", ""))
            continue
        if m := end_rx.match(line):
            tgt = m.group(1) or ""
            if tgt and "." in tgt:
                for _ in tgt.split("."):
                    if stack:
                        stack.pop()
            elif stack:
                stack.pop()
            continue
        if dm := decl_rx.match(line):
            if re.search(r"\bprivate\b", line.split(dm.group(1))[0]):
                continue
            kind, name = dm.group(1), dm.group(2)
            if name.startswith("_root_."):
                qname = name[len("_root_.") :]
            else:
                ns_parts = [nm for k, nm in stack if k == "ns" and nm]
                qname = ".".join([*ns_parts, name]) if ns_parts and not name.startswith("«") else name
            out.append((kind, qname))
    return out


def _split_preamble_and_rest(body: str) -> tuple[str, str]:
    """Split body before the first theorem/lemma/example (plus its doc comment) so structure preambles stay identical."""
    lines = body.splitlines(keepends=True)
    s_lines = strip_comments_and_strings(body).splitlines(keepends=True)
    if len(lines) != len(s_lines):
        s_lines = lines
    thm_rx = re.compile(
        r"^\s*(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|public)\s+)*(?:theorem|lemma|example)\b"
    )
    for idx, sl in enumerate(s_lines):
        if thm_rx.match(sl):
            split_idx = idx
            # Keep immediately preceding doc comment `/-- ... -/` with `rest`
            k = idx - 1
            while k >= 0 and not lines[k].strip():
                k -= 1
            if k >= 0 and lines[k].rstrip().endswith("-/"):
                for j in range(k, max(-1, k - 24), -1):
                    if lines[j].lstrip().startswith("/--"):
                        split_idx = j
                        break
                    if lines[j].lstrip().startswith("/-!"):
                        break
            return "".join(lines[:split_idx]), "".join(lines[split_idx:])
    return body, ""


def _strip_module_vis_modifiers(src_body: str) -> str:
    """Normalize Lean 4.36 module-only visibility modifiers for non-module baseline comparison wrappers."""
    out_lines: list[str] = []
    in_block_comment = 0
    for ln in src_body.splitlines():
        st = ln.lstrip()
        # Only rewrite command-leading lines outside comments
        if in_block_comment == 0 and not st.startswith("--") and not st.startswith("/-"):
            ln2 = re.sub(r"^(\s*)@\[expose\]\s*", r"\1", ln)
            ln2 = re.sub(r"^(\s*)public\s+(?=(?:section|namespace|def|abbrev|theorem|lemma|structure|inductive|class|noncomputable|private|protected)\b)", r"\1", ln2)
            out_lines.append(ln2)
        else:
            out_lines.append(ln)
        if "/-" in ln:
            in_block_comment += ln.count("/-")
        if "-/" in ln and in_block_comment > 0:
            in_block_comment = max(0, in_block_comment - ln.count("-/"))
    return "\n".join(out_lines)


def _lean_name_literal(parts: list[str]) -> str:
    lits = ", ".join(json.dumps(p.strip("«»")) for p in parts)
    return f"([{lits}].foldl _root_.Lean.Name.str _root_.Lean.Name.anonymous)"


def audit_kernel_baseline(
    baseline_file: Path,
    candidate_file: Path,
    project: str | None = None,
    require: list[str] | None = None,
    timeout: int = 120,
    allow_megatheorems: bool = False,
) -> dict[str, Any]:
    """Kernel-level declaration lock comparing baseline vs candidate (inspired by FormalPapers KernelCheck).

    Verifies candidate surface purity, standard axioms, non-deletion of baseline public
    declarations, exact universe-param counts, and kernel `Meta.isDefEq` equality of
    theorem/definition types and non-proof definition bodies.
    """
    base_fp = Path(baseline_file).resolve()
    cand_fp = Path(candidate_file).resolve()
    if not base_fp.is_file():
        raise FileNotFoundError(f"Baseline file not found: {base_fp}")
    if not cand_fp.is_file():
        raise FileNotFoundError(f"Candidate file not found: {cand_fp}")

    base_src = base_fp.read_text(encoding="utf-8", errors="replace")
    cand_src = cand_fp.read_text(encoding="utf-8", errors="replace")
    eff_req = list(require) if require is not None else (
        _infer_audit_requirements(texts=[base_src, cand_src]) or None if project is None else None
    )

    # 1. Candidate must be surface-clean and pass axiom audit
    surf = audit_surface_text(cand_src, str(cand_fp), allow_sorry=False)
    adv_flags = audit_adversarial_static(cand_src, str(cand_fp))
    if not surf["ok"] or adv_flags:
        return {
            "ok": False,
            "status": "SURFACE_OR_ADVERSARIAL_FAILED",
            "surface": surf,
            "adversarial_flags": adv_flags,
        }

    ax = run_axiom_audit(
        [cand_fp],
        project=project,
        require=eff_req,
        timeout=timeout,
        allow_megatheorems=allow_megatheorems,
    )
    if not ax["ok"]:
        return {
            "ok": False,
            "status": "AXIOM_AUDIT_FAILED",
            "axioms": ax,
        }

    # 2. Extract imports, preamble, and declarations
    _, b_body = _split_imports_and_body(base_src)
    _, c_body = _split_imports_and_body(cand_src)
    b_pref, _ = _split_preamble_and_rest(_strip_module_vis_modifiers(b_body))
    c_pref, _ = _split_preamble_and_rest(_strip_module_vis_modifiers(c_body))

    # Check if preamble structures/inductives/classes exist and are shared verbatim
    b_pref_stripped = strip_comments_and_strings(b_pref)
    c_pref_stripped = strip_comments_and_strings(c_pref)
    has_type_preamble = bool(
        re.search(
            r"^\s*(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*)*(?:(?:private|protected|public)\s+)*(?:structure|inductive|class)\b",
            b_pref_stripped,
            re.MULTILINE,
        )
    )
    b_pref_norm = re.sub(r"\s+", " ", b_pref_stripped).strip()
    c_pref_norm = re.sub(r"\s+", " ", c_pref_stripped).strip()
    share_preamble = has_type_preamble and bool(b_pref_norm) and b_pref_norm == c_pref_norm
    if has_type_preamble and not share_preamble:
        return {
            "ok": False,
            "status": "PREAMBLE_TAMPERED",
            "error": "Baseline structure/inductive/class preamble was modified or deleted in candidate.",
        }

    b_decls = _extract_qualified_decl_kinds(b_body)
    if not b_decls:
        return {"ok": True, "status": "PASS", "checked_decls": [], "axioms": ax}

    host = pf_env.select_host(project=project, cwd=cand_fp.parent, require=eff_req)
    host_dir = Path(host["path"])
    env = pf_env.ensure_elan_path()
    tmp_root = Path(os.environ.get("PF_TMPDIR") or os.environ.get("TMPDIR") or (Path.home() / "temp"))
    if not tmp_root.is_dir():
        tmp_root = Path(tempfile.gettempdir())
    tmpd = Path(tempfile.mkdtemp(prefix="pf_kbase_", dir=str(tmp_root)))
    nonce = secrets.token_hex(6)
    per_timeout = max(60, int(timeout))

    try:
        base_dir = tmpd / "base"
        cand_dir = tmpd / "cand"
        base_dir.mkdir(parents=True, exist_ok=True)
        cand_dir.mkdir(parents=True, exist_ok=True)
        base_src_fp = base_dir / "PFTarget.lean"
        cand_src_fp = cand_dir / "PFTarget.lean"
        base_oln_fp = base_dir / "PFTarget.olean"
        cand_oln_fp = cand_dir / "PFTarget.olean"
        base_src_fp.write_text(base_src, encoding="utf-8")
        cand_src_fp.write_text(cand_src, encoding="utf-8")

        # Compile baseline & candidate natively in parallel to isolated .oleans (zero namespace shadowing)
        p_base = subprocess.Popen(
            ["lake", "env", "lean", "-o", str(base_oln_fp), "-R", str(base_dir), str(base_src_fp)],
            cwd=str(host_dir),
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        p_cand = subprocess.Popen(
            ["lake", "env", "lean", "-o", str(cand_oln_fp), "-R", str(cand_dir), str(cand_src_fp)],
            cwd=str(host_dir),
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        try:
            b_out, b_err = p_base.communicate(timeout=per_timeout)
            c_out, c_err = p_cand.communicate(timeout=per_timeout)
        except subprocess.TimeoutExpired:
            for p in (p_base, p_cand):
                try:
                    p.kill()
                    p.wait(timeout=2)
                except Exception:
                    pass
            return {
                "ok": False,
                "status": "BASELINE_MISMATCH",
                "host": str(host_dir),
                "checked_decls": [qnm for _, qnm in b_decls],
                "axioms": ax,
                "errors": [f"Timed out compiling baseline/candidate after {per_timeout}s"],
            }

        if p_base.returncode != 0 or p_cand.returncode != 0 or not base_oln_fp.is_file() or not cand_oln_fp.is_file():
            errs = []
            for label, rc, o, e in (("base", p_base.returncode, b_out, b_err), ("cand", p_cand.returncode, c_out, c_err)):
                if rc != 0:
                    msg = "\n".join(x for x in (o.strip(), e.strip()) if x)
                    errs.append(f"{label} compile failed (rc={rc}): {msg}")
            return {
                "ok": False,
                "status": "BASELINE_MISMATCH",
                "host": str(host_dir),
                "checked_decls": [qnm for _, qnm in b_decls],
                "axioms": ax,
                "errors": errs,
            }

        pair_items = [
            f"({json.dumps(kind)}, {_lean_name_literal(qnm.split('.'))})"
            for kind, qnm in b_decls
        ]
        cmp_fp = tmpd / "cmp.lean"
        cmp_fp.write_text(
            "import Lean\n\n"
            "def main (args : List String) : IO Unit := do\n"
            "  let [bDir, cDir] := args | throw (IO.userError \"PF_CMP_BAD_ARGS\")\n"
            "  Lean.initSearchPath (← Lean.findSysroot)\n"
            "  let baseSp ← Lean.searchPathRef.get\n"
            "  Lean.searchPathRef.set (System.FilePath.mk bDir :: baseSp)\n"
            "  let envB ← Lean.importModules #[{ module := `PFTarget, importAll := true }] {} (loadExts := false)\n"
            "  let eb := envB.setExporting false\n"
            "  let cPriv := System.FilePath.mk (cDir ++ \"/PFTarget.olean.private\")\n"
            "  let cLookup : _root_.Lean.Name → Option _root_.Lean.ConstantInfo ←\n"
            "    if ← cPriv.pathExists then\n"
            "      Lean.searchPathRef.set (System.FilePath.mk cDir :: baseSp)\n"
            "      let envC ← Lean.importModules #[{ module := `PFTarget, importAll := true }] {} (loadExts := false)\n"
            "      let ec := envC.setExporting false\n"
            "      pure ec.find?\n"
            "    else\n"
            "      let (modC, _) ← Lean.readModuleData (System.FilePath.mk (cDir ++ \"/PFTarget.olean\"))\n"
            "      let mut cMap : _root_.Lean.NameMap _root_.Lean.ConstantInfo := {}\n"
            "      for c in modC.constants do\n"
            "        cMap := cMap.insert c.name c\n"
            "      pure cMap.find?\n"
            f"  let decls : _root_.List (_root_.String × _root_.Lean.Name) := [{', '.join(pair_items)}]\n"
            "  for (knd, nm) in decls do\n"
            "    let some cb := eb.find? nm | throw (IO.userError s!\"PF_BASE_MISSING:{nm}\")\n"
            "    let some cc := cLookup nm | throw (IO.userError s!\"PF_CAND_MISSING:{nm}\")\n"
            "    if cb.levelParams.length != cc.levelParams.length then\n"
            "      throw (IO.userError s!\"PF_UNIV_MISMATCH:{nm}\")\n"
            "    let lvls := cb.levelParams.map _root_.Lean.Level.param\n"
            "    let cType := cc.type.instantiateLevelParams cc.levelParams lvls\n"
            "    let typeOk := match _root_.Lean.Kernel.isDefEq eb {} cb.type cType with\n"
            "      | .ok b => b | .error _ => false\n"
            "    if !typeOk then\n"
            "      throw (IO.userError s!\"PF_TYPE_MISMATCH:{nm}\")\n"
            "    if knd == \"def\" || knd == \"abbrev\" then\n"
            "      match cb, cc with\n"
            "      | .defnInfo bv, .defnInfo cv =>\n"
            "        let cVal := cv.value.instantiateLevelParams cv.levelParams lvls\n"
            "        let bodyOk := match _root_.Lean.Kernel.isDefEq eb {} bv.value cVal with\n"
            "          | .ok b => b | .error _ => false\n"
            "        if !bodyOk then\n"
            "          throw (IO.userError s!\"PF_DEF_BODY_MISMATCH:{nm}\")\n"
            "      | _, _ =>\n"
            "        throw (IO.userError s!\"PF_KIND_MISMATCH:{nm}\")\n"
            "    if knd == \"structure\" || knd == \"inductive\" || knd == \"class\" then\n"
            "      match cb, cc with\n"
            "      | .inductInfo bv, .inductInfo cv =>\n"
            "        if bv.ctors != cv.ctors || bv.numParams != cv.numParams || bv.numIndices != cv.numIndices then\n"
            "          throw (IO.userError s!\"PF_INDUCT_MISMATCH:{nm}\")\n"
            "        for ctorNm in bv.ctors do\n"
            "          let some bCtor := eb.find? ctorNm | throw (IO.userError s!\"PF_BASE_CTOR_MISSING:{ctorNm}\")\n"
            "          let some cCtor := cLookup ctorNm | throw (IO.userError s!\"PF_CAND_CTOR_MISSING:{ctorNm}\")\n"
            "          if bCtor.levelParams.length != cCtor.levelParams.length then\n"
            "            throw (IO.userError s!\"PF_CTOR_UNIV_MISMATCH:{ctorNm}\")\n"
            "          let cLvls := bCtor.levelParams.map _root_.Lean.Level.param\n"
            "          let cCtorType := cCtor.type.instantiateLevelParams cCtor.levelParams cLvls\n"
            "          let ctorOk := match _root_.Lean.Kernel.isDefEq eb {} bCtor.type cCtorType with\n"
            "            | .ok b => b | .error _ => false\n"
            "          if !ctorOk then\n"
            "            throw (IO.userError s!\"PF_CTOR_TYPE_MISMATCH:{ctorNm}\")\n"
            "      | _, _ =>\n"
            "        throw (IO.userError s!\"PF_KIND_MISMATCH:{nm}\")\n"
            f"  _root_.IO.println \"PF_BASELINE_OK_{nonce}\"\n",
            encoding="utf-8",
        )
        cmp_res = subprocess.run(
            ["lake", "env", "lean", "--run", str(cmp_fp), str(base_dir), str(cand_dir)],
            cwd=str(host_dir),
            env=env,
            capture_output=True,
            text=True,
            timeout=per_timeout,
        )
        combined = (cmp_res.stdout or "") + "\n" + (cmp_res.stderr or "")
        ok = cmp_res.returncode == 0 and f"PF_BASELINE_OK_{nonce}" in combined
        errs = [] if ok else [line for line in combined.splitlines() if line.strip()][:12]
        return {
            "ok": ok,
            "status": "PASS" if ok else "BASELINE_MISMATCH",
            "host": str(host_dir),
            "checked_decls": [qnm for _, qnm in b_decls],
            "axioms": ax,
            "errors": errs,
        }
    finally:
        shutil.rmtree(tmpd, ignore_errors=True)


def _collect_lean_files(paths: list[str]) -> list[Path]:
    out: list[Path] = []
    for p_str in paths:
        p = Path(p_str)
        if p.is_dir():
            out.extend(sorted(p.rglob("*.lean")))
        elif p.is_file():
            out.append(p)
        else:
            raise FileNotFoundError(f"Path not found: {p}")
    return out


def cmd_surface(args: argparse.Namespace) -> int:
    try:
        files = _collect_lean_files(args.paths)
    except FileNotFoundError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1
    results = [
        audit_surface_text(fp.read_text(encoding="utf-8", errors="replace"), str(fp), allow_sorry=args.allow_sorry)
        for fp in files
    ]
    all_ok = all(r["ok"] for r in results)
    if args.json:
        print(json.dumps({"ok": all_ok, "files": len(results), "results": results}, indent=2, ensure_ascii=False))
    else:
        for r in results:
            status = "PASS" if r["ok"] else "FAIL"
            print(
                f"[{status}] {r['file']}: forbidden={len(r['forbidden_hits'])} "
                f"empty_structs={len(r['empty_structures'])} "
                f"tautologies={len(r['tautological_hypotheses'])} "
                f"suspicious_hyps={len(r['suspicious_hypotheses'])}"
            )
            for h in r["forbidden_hits"]:
                print(f"  L{h['line']}: forbidden token `{h['token']}`")
            for s in r["empty_structures"]:
                print(f"  L{s['line']}: empty structure `{s['structure']}`")
            for t in r["tautological_hypotheses"]:
                print(f"  L{t['line']}: tautological binder `{t['binder']}` in `{t['decl']}`")
            for sh in r["suspicious_hypotheses"]:
                print(f"  L{sh['line']}: WARN suspicious name `{sh['decl']}.{sh['binder']}: {sh['type']}`")
    return 0 if all_ok else 1


def _top_level_body_after_assign(decl_text: str) -> str:
    """Return text after the declaration's own top-level `:=` (skipping nested binders/blocks)."""
    p = b = br = 0
    i = 0
    n = len(decl_text)
    while i < n - 1:
        ch = decl_text[i]
        if ch == "(":
            p += 1
        elif ch == ")":
            p = max(0, p - 1)
        elif ch == "[":
            b += 1
        elif ch == "]":
            b = max(0, b - 1)
        elif ch == "{":
            br += 1
        elif ch == "}":
            br = max(0, br - 1)
        elif decl_text[i : i + 2] == ":=" and p == 0 and b == 0 and br == 0:
            return decl_text[i + 2 :]
        i += 1
    return ""


def audit_adversarial_static(text: str, filename: str = "<snippet>") -> list[dict[str, Any]]:
    """Run fast pure-Python adversarial semantic checks (trivial conclusions, absurd or contradictory bounds)."""
    stripped = strip_comments_and_strings(text)
    lines = stripped.splitlines()
    adv_flags: list[dict[str, Any]] = []

    flip_op = {"<": ">", ">": "<", "<=": ">=", "≤": ">=", ">=": "<=", "≥": "<="}
    num_pat = r"(-?\d+(?:\.\d+)?(?:\s*/\s*-?\d+)?)"
    var_pat = r"([A-Za-z_][A-Za-z0-9_']*)"
    op_pat = r"(<=|>=|<|>|≤|≥)"

    idx = 0
    while idx < len(lines):
        parsed_decl = match_decl_start(lines[idx])
        if not parsed_decl:
            idx += 1
            continue
        decl_kind, decl_name, after_name_off = parsed_decl
        if decl_kind not in ("theorem", "lemma"):
            idx += 1
            continue
        start_line = idx + 1
        chunk_lines = [lines[idx][after_name_off:]]
        k = idx + 1
        while k < len(lines) and k - idx < 40 and ":=" not in chunk_lines[-1]:
            if k > idx and (match_decl_start(lines[k]) or _STOP_BODY_RE.match(lines[k])):
                break
            chunk_lines.append(lines[k])
            k += 1
        after_name = " ".join(chunk_lines)
        binders, ret_type = _split_decl_binders_and_ret(after_name)
        ret_norm = _normalize_expr(ret_type)

        body_end = k
        while body_end < len(lines) and not match_decl_start(lines[body_end]) and not _STOP_BODY_RE.match(lines[body_end]):
            body_end += 1
        body_txt = "\n".join(lines[idx:body_end])
        rhs_norm = re.sub(r"\s+", " ", _top_level_body_after_assign(body_txt).strip())

        if ret_norm == "True" or re.fullmatch(r"(?:by\s+)?trivial", rhs_norm):
            adv_flags.append(
                {"file": filename, "line": start_line, "decl": decl_name, "kind": "trivial_conclusion", "detail": ret_norm or "trivial"}
            )

        ineq_by_var: dict[str, dict[str, tuple[Fraction, bool]]] = {}
        for _, btype in binders:
            bt_norm = _normalize_expr(btype)
            if bt_norm in ("False", "0 = 1", "1 = 0") or re.fullmatch(r"([A-Za-z0-9_']+)\s*(?:≠|!=)\s*\1", bt_norm):
                adv_flags.append(
                    {"file": filename, "line": start_line, "decl": decl_name, "kind": "absurd_hypothesis", "detail": bt_norm}
                )
            v: str | None = None
            op_s: str | None = None
            num_raw: str | None = None
            m_var_num = re.fullmatch(rf"{var_pat}\s*{op_pat}\s*{num_pat}", bt_norm)
            if m_var_num:
                v, op_s, num_raw = m_var_num.group(1), m_var_num.group(2), m_var_num.group(3)
            else:
                m_num_var = re.fullmatch(rf"{num_pat}\s*{op_pat}\s*{var_pat}", bt_norm)
                if m_num_var:
                    num_raw, op_s, v = m_num_var.group(1), flip_op[m_num_var.group(2)], m_num_var.group(3)
            if v is not None and op_s is not None and num_raw is not None:
                try:
                    num_val = Fraction(num_raw.replace(" ", ""))
                except (ValueError, ZeroDivisionError):
                    continue
                is_strict = op_s in ("<", ">")
                st = ineq_by_var.setdefault(v, {})
                if op_s in (">", "≥", ">="):
                    cur_lo = st.get("lo")
                    cand = (num_val, is_strict)
                    if cur_lo is None or cand > cur_lo:
                        st["lo"] = cand
                else:
                    cur_hi = st.get("hi")
                    cand = (num_val, is_strict)
                    if cur_hi is None or (cand[0], not cand[1]) < (cur_hi[0], not cur_hi[1]):
                        st["hi"] = cand

        for v, st in ineq_by_var.items():
            if "lo" in st and "hi" in st:
                lo_val, lo_strict = st["lo"]
                hi_val, hi_strict = st["hi"]
                if lo_val > hi_val or (lo_val == hi_val and (lo_strict or hi_strict)):
                    adv_flags.append(
                        {"file": filename, "line": start_line, "decl": decl_name, "kind": "contradictory_bound_hyps", "detail": f"contradictory bounds on {v}"}
                    )
        idx = max(idx + 1, k)

    return adv_flags


def audit_adversarial(
    files: list[Path],
    project: str | None = None,
    require: list[str] | None = None,
    timeout: int = 120,
    probe_vacuity: bool = False,
    run_live_axioms: bool = True,
) -> dict[str, Any]:
    """Adversarial semantic audit checking vacuous hypotheses, trivial conclusions, native_decide & axiom closure."""
    surf_reports: list[dict[str, Any]] = []
    adv_flags: list[dict[str, Any]] = []
    vacuity_probes: list[dict[str, Any]] = []

    cwd = files[0].resolve().parent if files else Path.cwd()
    eff_req = list(require) if require is not None else (
        _infer_audit_requirements(files=files) or None if project is None else None
    )
    host_dir: Path | None = None
    if probe_vacuity or run_live_axioms:
        host = pf_env.select_host(project=project, cwd=cwd, require=eff_req)
        host_dir = Path(host["path"])

    for fp in files:
        raw = fp.read_text(encoding="utf-8", errors="replace")
        surf_reports.append(audit_surface_text(raw, str(fp), allow_sorry=False))
        adv_flags.extend(audit_adversarial_static(raw, str(fp)))
        if not probe_vacuity:
            continue

        raw_lines = raw.splitlines()
        stripped = strip_comments_and_strings(raw)
        lines = stripped.splitlines()

        idx = 0
        while idx < len(lines):
            parsed_decl = match_decl_start(lines[idx])
            if not parsed_decl:
                idx += 1
                continue
            decl_kind, decl_name, after_name_off = parsed_decl
            start_line = idx + 1
            chunk_lines = [lines[idx][after_name_off:]]
            k = idx + 1
            while k < len(lines) and k - idx < 40 and ":=" not in chunk_lines[-1]:
                if k > idx and match_decl_start(lines[k]):
                    break
                chunk_lines.append(lines[k])
                k += 1
            after_name = " ".join(chunk_lines)
            binders_det, ret_type = _split_decl_binders_detailed(after_name)
            ret_norm = _normalize_expr(ret_type)
            closer_for = {"(": ")", "{": "}", "[": "]"}
            binder_strs = [
                f"{op}{bnames} : {btype.strip()}{closer_for[op]}"
                if bnames
                else f"{op}{btype.strip()}{closer_for[op]}"
                for op, bnames, btype in binders_det
            ]
            if binder_strs and ret_norm != "False" and decl_kind in ("theorem", "lemma"):
                prefix_lines = [
                    raw_lines[p]
                    for p in range(idx)
                    if not lines[p].lstrip().startswith(("#eval", "#check", "#print", "#loogle", "#leansearch"))
                ]
                probe_code = "\n".join(prefix_lines) + f"\n\nexample {' '.join(binder_strs)} : False := by\n  first | contradiction | exfalso; contradiction | omega | linarith | simp_all | grind\n"
                assert host_dir is not None
                pr = pf_env.run_lean_probe(probe_code, host_dir, timeout=min(45, timeout))
                vacuous = bool(pr["ok"]) and not pr["diagnostics"]["has_sorry_warning"]
                vacuity_probes.append({"file": str(fp), "decl": decl_name, "vacuous": vacuous})
                if vacuous:
                    adv_flags.append(
                        {"file": str(fp), "line": start_line, "decl": decl_name, "kind": "vacuous_hypotheses_provable_False", "detail": "hypotheses entail False"}
                    )
            idx = max(idx + 1, k)

    if run_live_axioms:
        ax_res = run_axiom_audit(files=files, project=project, timeout=timeout, require=eff_req)
        ax_ok = bool(ax_res["ok"])
    else:
        ax_res = {"skipped": True, "ok": None, "reports": []}
        ax_ok = True
    surf_ok = all(r["ok"] for r in surf_reports)
    passed = surf_ok and ax_ok and len(adv_flags) == 0
    return {
        "ok": passed,
        "surface_ok": surf_ok,
        "axioms_ok": ax_res["ok"],
        "adversarial_ok": len(adv_flags) == 0,
        "adversarial_flags": adv_flags,
        "vacuity_probes": vacuity_probes,
        "surface": surf_reports,
        "axioms": ax_res,
    }


def run_lake_check(
    project: str | Path | None = None,
    from_export: str | Path | None = None,
    paranoid: bool = False,
    no_sandbox: bool = False,
    timeout: int = 300,
    require: list[str] | None = None,
) -> dict[str, Any]:
    """Run Lean 4.35+ `lake check` kernel verification inside a Lake project directory."""
    if project is not None:
        cand = Path(project).expanduser().resolve()
        if not pf_env.has_lakefile(cand):
            raise RuntimeError(f"Project '{cand}' has no lakefile.lean or lakefile.toml.")
        host_dir = cand
        toolchain = pf_env._read_text(host_dir / "lean-toolchain")
    else:
        host = pf_env.select_host(project=None, cwd=Path.cwd(), require=require or None)
        host_dir = Path(host["path"]).resolve()
        toolchain = str(host.get("toolchain", ""))
    env = pf_env.ensure_elan_path()

    help_proc = subprocess.run(
        ["lake", "check", "--help"],
        cwd=str(host_dir),
        env=env,
        capture_output=True,
        text=True,
        timeout=20,
    )
    if help_proc.returncode != 0 or "--from-export" not in help_proc.stdout:
        return {
            "ok": False,
            "supported": False,
            "status": "UNSUPPORTED_LEAN_VERSION",
            "host": str(host_dir),
            "toolchain": toolchain,
            "paranoid": paranoid,
            "no_sandbox": no_sandbox,
            "returncode": help_proc.returncode,
            "elapsed_s": 0.0,
            "stdout": help_proc.stdout,
            "stderr": help_proc.stderr or "Host Lean/Lake version does not support `lake check` (< v4.35).",
        }

    cmd = ["lake", "check"]
    if from_export is not None:
        cmd.append(f"--from-export={Path(from_export).expanduser().resolve()}")
    if paranoid:
        cmd.append("--paranoid")
    if no_sandbox:
        cmd.append("--inadvisably-no-sandbox")

    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(host_dir),
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        elapsed_s = round(time.monotonic() - t0, 3)
        combined = "\n".join(x for x in (proc.stdout, proc.stderr) if x)
        sandbox_err = ("bwrap" in combined.lower()) and (proc.returncode != 0)
        return {
            "ok": proc.returncode == 0,
            "supported": True,
            "status": "PASS" if proc.returncode == 0 else ("SANDBOX_ERROR" if sandbox_err else "FAIL"),
            "host": str(host_dir),
            "toolchain": toolchain,
            "paranoid": paranoid,
            "no_sandbox": no_sandbox,
            "returncode": proc.returncode,
            "elapsed_s": elapsed_s,
            "sandbox_error": sandbox_err,
            "stdout": proc.stdout,
            "stderr": proc.stderr,
        }
    except subprocess.TimeoutExpired as exc:
        elapsed_s = round(time.monotonic() - t0, 3)
        return {
            "ok": False,
            "supported": True,
            "status": "TIMEOUT",
            "host": str(host_dir),
            "toolchain": toolchain,
            "paranoid": paranoid,
            "no_sandbox": no_sandbox,
            "returncode": -1,
            "elapsed_s": elapsed_s,
            "sandbox_error": False,
            "stdout": (exc.stdout or "") if isinstance(exc.stdout, str) else "",
            "stderr": f"lake check timed out after {timeout}s",
        }


def build_fresh_review_packet(
    candidate_file: Path,
    baseline_file: Path | None = None,
    project: str | None = None,
    require: list[str] | None = None,
    timeout: int = 120,
    allow_megatheorems: bool = False,
    run_live_axioms: bool = True,
) -> dict[str, Any]:
    """Assemble a FORALL-LEAN-AGENT zero-history Fresh Reviewer verification packet."""
    cand_fp = Path(candidate_file).resolve()
    if not cand_fp.is_file():
        raise FileNotFoundError(f"Candidate file not found: {cand_fp}")

    raw = cand_fp.read_text(encoding="utf-8", errors="replace")
    original_bytes = len(raw.encode("utf-8"))

    api_view = raw
    api_meta: dict[str, Any] = {"compressed": False}
    try:
        import pf_fp_index

        api_res = pf_fp_index.read_lean_api(str(cand_fp), with_proofs=False, max_lines=500, max_bytes=32000)
        if isinstance(api_res, dict) and api_res.get("ok") and api_res.get("content"):
            api_view = str(api_res["content"])
            api_meta = {
                "compressed": True,
                "elapsed_ms": api_res.get("elapsed_ms"),
                "read_lean_savings_pct": api_res.get("savings_pct"),
            }
    except Exception as exc:
        api_meta = {"compressed": False, "error": str(exc)}

    api_bytes = len(api_view.encode("utf-8"))
    compression_ratio = round(1.0 - (api_bytes / original_bytes), 4) if original_bytes > 0 else 0.0

    surf = audit_surface_text(raw, str(cand_fp), allow_sorry=False)
    adv_static = audit_adversarial_static(raw, str(cand_fp))

    if run_live_axioms:
        axiom_report = run_axiom_audit(
            files=[cand_fp],
            project=project,
            require=require,
            timeout=timeout,
            allow_megatheorems=allow_megatheorems,
        )
    else:
        axiom_report = {"skipped": True, "ok": None}

    baseline_report: dict[str, Any] | None = None
    if baseline_file is not None:
        base_fp = Path(baseline_file).resolve()
        if not base_fp.is_file():
            raise FileNotFoundError(f"Baseline file not found: {base_fp}")
        if run_live_axioms:
            baseline_report = audit_kernel_baseline(
                base_fp,
                cand_fp,
                project=project,
                require=require,
                timeout=timeout,
                allow_megatheorems=allow_megatheorems,
            )
        else:
            baseline_report = {"skipped": True, "ok": None, "baseline_file": str(base_fp)}

    comp_path = Path.home() / ".local" / "bin" / "comparator"
    comp_bin = shutil.which("comparator") or (str(comp_path) if comp_path.is_file() else None)

    vac_signals = [f for f in adv_static if "vacu" in str(f.get("kind", "")).lower() or "false" in str(f.get("kind", "")).lower()]
    triv_signals = [f for f in adv_static if "triv" in str(f.get("kind", "")).lower() or "true" in str(f.get("kind", "")).lower()]
    smug_signals = list(surf.get("empty_structures", [])) + list(surf.get("tautological_hypotheses", [])) + list(surf.get("suspicious_hypotheses", []))
    ax_bad = bool(axiom_report.get("ok") is False or (not allow_megatheorems and axiom_report.get("megatheorems")))

    checklist = [
        {
            "id": "vacuity",
            "title": "Vacuity / Contradictory Hypotheses",
            "question": "Does any theorem assume False, 0 = 1, incompatible numeric bounds, or uninhabited hypotheses so conclusions hold vacuously?",
            "automated_signals": vac_signals,
        },
        {
            "id": "weakened_conclusion",
            "title": "Weakened / Trivial Conclusion",
            "question": "Does any target theorem prove True, a reflexive tautology, or drop required existential/non-degeneracy guarantees?",
            "automated_signals": triv_signals,
        },
        {
            "id": "definition_smuggling",
            "title": "Definition Smuggling / Carrier Drift",
            "question": "Do custom structures, empty where blocks, opaque helpers, or degenerate predicates quietly redefine standard objects?",
            "automated_signals": smug_signals,
        },
        {
            "id": "axiom_kernel_purity",
            "title": "Axiom & Kernel Purity",
            "question": "Are sorry/admit/axiom/native_decide/implemented_by/import all/*.megatheoremAx absent, with CollectAxioms subset of {propext, Classical.choice, Quot.sound}?",
            "automated_signals": {
                "forbidden_hits": surf.get("forbidden_hits", []),
                "axiom_ok": axiom_report.get("ok"),
                "megatheorems": axiom_report.get("megatheorems", []),
                "skipped": bool(axiom_report.get("skipped", False)),
            },
        },
        {
            "id": "baseline_fidelity",
            "title": "Baseline Statement Fidelity",
            "question": "If a baseline specification file exists, do public theorem types and non-proof definition bodies match under kernel Meta.isDefEq?",
            "automated_signals": baseline_report if baseline_report is not None else {"baseline": None, "status": "no_baseline_supplied"},
        },
    ]

    api_excerpt = api_view if len(api_view) <= 24000 else (api_view[:24000] + "\n... [truncated]")
    prompt_lines = [
        "# Fresh Reviewer Audit Task (Zero-History Independent Verification)",
        "",
        "You are an adversarial Fresh Reviewer with zero prior generation context.",
        "Inspect the proof-stripped Lean 4 API signature surface below together with automated static/kernel signals.",
        "Return an explicit verdict (`APPROVE` or `REJECT`) and cite specific theorem names / line evidence for each of the 5 Illusion-of-Rigor items:",
        "",
        "1. **Vacuity / Contradictory Hypotheses**",
        "2. **Weakened / Trivial Conclusion**",
        "3. **Definition Smuggling / Carrier Drift**",
        "4. **Axiom & Kernel Purity**",
        "5. **Baseline Statement Fidelity**",
        "",
        f"Candidate file: `{cand_fp}`",
        f"Surface OK: `{surf.get('ok')}` | Static Adversarial Flags: `{len(adv_static)}` | Axiom Check: `{axiom_report.get('ok')}` | Comparator: `{comp_bin or 'not_installed'}`",
        "",
        "## Proof-Stripped API Surface",
        "```lean",
        api_excerpt,
        "```",
        "",
        "## Automated Audit Signals",
        json.dumps(checklist, indent=2, ensure_ascii=False),
    ]
    fresh_reviewer_prompt = "\n".join(prompt_lines)

    ok = (
        bool(surf.get("ok"))
        and len(adv_static) == 0
        and (axiom_report.get("ok") is not False)
        and (baseline_report is None or baseline_report.get("ok") is not False)
    )
    if ax_bad:
        ok = False

    return {
        "ok": ok,
        "candidate_file": str(cand_fp),
        "baseline_file": str(Path(baseline_file).resolve()) if baseline_file is not None else None,
        "original_bytes": original_bytes,
        "api_bytes": api_bytes,
        "compression_ratio": compression_ratio,
        "api_meta": api_meta,
        "api_view": api_view,
        "surface": surf,
        "adversarial_static": adv_static,
        "axiom_report": axiom_report,
        "baseline_report": baseline_report,
        "comparator_available": bool(comp_bin),
        "comparator_bin": comp_bin,
        "checklist": checklist,
        "fresh_reviewer_prompt": fresh_reviewer_prompt,
    }


def cmd_review_packet(args: argparse.Namespace) -> int:
    try:
        pkt = build_fresh_review_packet(
            candidate_file=Path(args.candidate_file),
            baseline_file=Path(args.baseline) if args.baseline else None,
            project=args.project,
            require=args.require or None,
            timeout=args.timeout,
            allow_megatheorems=bool(args.allow_megatheorems),
            run_live_axioms=not bool(args.no_live_axioms),
        )
    except Exception as exc:
        if args.json:
            print(json.dumps({"ok": False, "error": str(exc)}, indent=2))
        else:
            print(f"REVIEW PACKET ERROR: {exc}", file=sys.stderr)
        return 1

    if args.out:
        out_p = Path(args.out).resolve()
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(
            json.dumps(pkt, indent=2, ensure_ascii=False) + "\n" if args.json else pkt["fresh_reviewer_prompt"] + "\n",
            encoding="utf-8",
        )

    if args.json:
        print(json.dumps(pkt, indent=2, ensure_ascii=False))
    else:
        print(
            f"FRESH REVIEW PACKET [{'OK' if pkt['ok'] else 'FLAGS'}] "
            f"bytes={pkt['original_bytes']}->{pkt['api_bytes']} "
            f"surface={pkt['surface']['ok']} adv_static={len(pkt['adversarial_static'])} "
            f"comparator={pkt['comparator_available']}"
        )
    return 0 if pkt["ok"] else 1


def cmd_axioms(args: argparse.Namespace) -> int:
    try:
        files = _collect_lean_files(args.paths) if args.paths else []
        res = run_axiom_audit(
            files=files,
            module=args.module,
            prefix=args.prefix,
            project=args.project,
            timeout=args.timeout,
            require=getattr(args, "require", None) or None,
            allow_megatheorems=bool(getattr(args, "allow_megatheorems", False)),
        )
    except Exception as exc:
        if args.json:
            print(json.dumps({"ok": False, "error": str(exc)}, indent=2))
        else:
            print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    if args.json:
        print(json.dumps(res, indent=2, ensure_ascii=False))
    else:
        for rep in res["reports"]:
            st = "PASS" if rep["ok"] else "FAIL"
            print(f"[{st}] {rep['target']}: audited={rep['audited_declarations']} ({rep['elapsed_s']}s)")
            for err in rep["errors"]:
                print(f"  {err}")
    return 0 if res["ok"] else 1


def cmd_adversarial(args: argparse.Namespace) -> int:
    try:
        files = _collect_lean_files(args.paths)
        res = audit_adversarial(
            files=files,
            project=args.project,
            require=getattr(args, "require", None) or None,
            timeout=args.timeout,
            probe_vacuity=bool(args.probe_vacuity),
            run_live_axioms=not bool(getattr(args, "no_live_axioms", False)),
        )
    except Exception as exc:
        if args.json:
            print(json.dumps({"ok": False, "error": str(exc)}, indent=2))
        else:
            print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    if args.json:
        print(json.dumps(res, indent=2, ensure_ascii=False))
    else:
        print(f"ADVERSARIAL AUDIT [{'PASS' if res['ok'] else 'FAIL'}] flags={len(res['adversarial_flags'])}")
        for fl in res["adversarial_flags"]:
            print(f"  L{fl['line']} {fl['decl']}: {fl['kind']} ({fl['detail']})")
    return 0 if res["ok"] else 1


def cmd_lake_check(args: argparse.Namespace) -> int:
    try:
        res = run_lake_check(
            project=args.project,
            from_export=getattr(args, "from_export", None),
            paranoid=bool(args.paranoid),
            no_sandbox=bool(args.no_sandbox),
            timeout=args.timeout,
            require=getattr(args, "require", None) or None,
        )
    except Exception as exc:
        if args.json:
            print(json.dumps({"ok": False, "error": str(exc)}, indent=2))
        else:
            print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    if args.json:
        print(json.dumps(res, indent=2, ensure_ascii=False))
    else:
        print(
            f"LAKE CHECK [{res['status']}] host={res['host']} ({res['toolchain']}) "
            f"paranoid={res['paranoid']} ({res['elapsed_s']}s)"
        )
        if res.get("stdout"):
            print(res["stdout"].rstrip())
        if res.get("stderr"):
            print(res["stderr"].rstrip(), file=sys.stderr)
    return 0 if res.get("ok") else 1


def cmd_gate(args: argparse.Namespace) -> int:
    try:
        files = _collect_lean_files(args.paths) if args.paths else []
    except FileNotFoundError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    surf = [
        audit_surface_text(fp.read_text(encoding="utf-8", errors="replace"), str(fp), allow_sorry=False)
        for fp in files
    ]
    surf_ok = all(r["ok"] for r in surf)

    allow_adv = bool(getattr(args, "allow_adversarial", False))
    adv_static: list[dict[str, Any]] = []
    if not allow_adv:
        for fp in files:
            adv_static.extend(
                audit_adversarial_static(fp.read_text(encoding="utf-8", errors="replace"), str(fp))
            )
    adv_ok = len(adv_static) == 0

    try:
        ax = run_axiom_audit(
            files=files,
            module=args.module,
            prefix=args.prefix,
            project=args.project,
            timeout=args.timeout,
            require=getattr(args, "require", None) or None,
            allow_megatheorems=bool(getattr(args, "allow_megatheorems", False)),
        )
    except Exception as exc:
        if args.json:
            print(json.dumps({"ok": False, "error": str(exc)}, indent=2))
        else:
            print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    lake_res: dict[str, Any] | None = None
    lake_ok = True
    if getattr(args, "lake_check", False):
        lake_res = run_lake_check(
            project=args.project or ax.get("host"),
            paranoid=bool(getattr(args, "paranoid", False)),
            no_sandbox=bool(getattr(args, "no_sandbox", False)),
            timeout=args.timeout,
            require=getattr(args, "require", None) or None,
        )
        lake_ok = bool(lake_res.get("ok"))

    gate_ok = surf_ok and adv_ok and ax["ok"] and lake_ok
    if args.json:
        out_payload: dict[str, Any] = {
            "ok": gate_ok,
            "surface_ok": surf_ok,
            "adversarial_ok": adv_ok,
            "adversarial_flags": adv_static,
            "axioms_ok": ax["ok"],
            "surface": surf,
            "axioms": ax,
        }
        if lake_res is not None:
            out_payload["lake_check_ok"] = lake_ok
            out_payload["lake_check"] = lake_res
        print(json.dumps(out_payload, indent=2, ensure_ascii=False))
    else:
        for r in surf:
            print(
                f"SURFACE [{'PASS' if r['ok'] else 'FAIL'}] {r['file']}: "
                f"forbidden={len(r['forbidden_hits'])}, empty_structs={len(r['empty_structures'])}, "
                f"tautologies={len(r['tautological_hypotheses'])}"
            )
        if not allow_adv:
            print(f"ADVERSARIAL [{'PASS' if adv_ok else 'FAIL'}]: flags={len(adv_static)}")
            for af in adv_static:
                print(f"  {af['file']}:{af['line']} `{af['decl']}` [{af['kind']}]: {af['detail']}")
        for rep in ax["reports"]:
            print(
                f"AXIOMS  [{'PASS' if rep['ok'] else 'FAIL'}] {rep['target']}: "
                f"audited={rep['audited_declarations']} ({rep['elapsed_s']}s)"
            )
            for err in rep["errors"]:
                print(f"  {err}")
        if lake_res is not None:
            print(
                f"LAKECHK [{lake_res['status']}] {lake_res['host']} "
                f"paranoid={lake_res['paranoid']} ({lake_res['elapsed_s']}s)"
            )
        if gate_ok:
            print("PATHFINDER AUDIT GATE: PASSED")
        else:
            print("PATHFINDER AUDIT GATE: FAILED")
    return 0 if gate_ok else 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="pf_audit.py",
        description="Audit Lean 4 source surfaces, circular hypotheses, and transitive axiom closure.",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_surf = sub.add_parser("surface", help="Static surface residue & honesty audit.")
    p_surf.add_argument("paths", nargs="+", help="Lean file(s) or directory(ies).")
    p_surf.add_argument("--allow-sorry", action="store_true", help="Allow `sorry` while flagging other forbidden tokens.")
    p_surf.add_argument("--json", action="store_true")

    p_ax = sub.add_parser("axioms", help="Run CollectAxioms closure verification in Lean 4.")
    p_ax.add_argument("paths", nargs="*", help="Standalone Lean file(s) to audit.")
    p_ax.add_argument("--module", default=None, help="Compiled Lake module to import and audit.")
    p_ax.add_argument("--prefix", default=None, help="Module prefix filter for `--module` (defaults to root segment).")
    p_ax.add_argument("--project", default=None, help="Explicit prebuilt Lean host project.")
    p_ax.add_argument("--require", action="append", default=[], help="Required host capability (e.g. leancert, smt, hammer, paperlib).")
    p_ax.add_argument("--allow-megatheorems", action="store_true", help="Allow PaperLib *.megatheoremAx axioms and report them as debt.")
    p_ax.add_argument("--timeout", type=int, default=180)
    p_ax.add_argument("--json", action="store_true")

    p_gate = sub.add_parser("gate", help="Combined surface + CollectAxioms terminal gate.")
    p_gate.add_argument("paths", nargs="*", help="Lean file(s) or directory(ies).")
    p_gate.add_argument("--module", default=None, help="Optional compiled Lake module to audit.")
    p_gate.add_argument("--prefix", default=None, help="Module prefix filter for `--module`.")
    p_gate.add_argument("--project", default=None, help="Explicit prebuilt Lean host project.")
    p_gate.add_argument("--require", action="append", default=[], help="Required host capability.")
    p_gate.add_argument("--allow-megatheorems", action="store_true", help="Allow PaperLib *.megatheoremAx axioms in draft gate.")
    p_gate.add_argument("--lake-check", action="store_true", help="Also run Lean 4.35+ `lake check` on the host project.")
    p_gate.add_argument("--paranoid", action="store_true", help="Pass `--paranoid` to `lake check`.")
    p_gate.add_argument("--no-sandbox", action="store_true", help="Pass `--inadvisably-no-sandbox` to `lake check`.")
    p_gate.add_argument("--allow-adversarial", action="store_true", help="Skip adversarial static checks in gate.")
    p_gate.add_argument("--timeout", type=int, default=180)
    p_gate.add_argument("--json", action="store_true")

    p_base = sub.add_parser("baseline", help="Kernel-level baseline declaration lock check (baseline.lean vs candidate.lean).")
    p_base.add_argument("baseline_file", help="Original baseline Lean file.")
    p_base.add_argument("candidate_file", help="Candidate proved Lean file.")
    p_base.add_argument("--project", default=None)
    p_base.add_argument("--require", action="append", default=[])
    p_base.add_argument("--allow-megatheorems", action="store_true")
    p_base.add_argument("--timeout", type=int, default=120)
    p_base.add_argument("--json", action="store_true")

    p_lc = sub.add_parser("lake-check", help="Run Lean 4.35+ `lake check` sandboxed kernel checker on a Lake host.")
    p_lc.add_argument("--project", default=None)
    p_lc.add_argument("--from-export", default=None, help="Optional NDJSON export file (`leanexport`) to check directly.")
    p_lc.add_argument("--require", action="append", default=[])
    p_lc.add_argument("--paranoid", action="store_true")
    p_lc.add_argument("--no-sandbox", action="store_true")
    p_lc.add_argument("--timeout", type=int, default=300)
    p_lc.add_argument("--json", action="store_true")

    p_adv = sub.add_parser("adversarial", help="Adversarial semantic audit (vacuity, trivial conclusions, axioms).")
    p_adv.add_argument("paths", nargs="+", help="Lean file(s) or directory(ies).")
    p_adv.add_argument("--project", default=None)
    p_adv.add_argument("--require", action="append", default=[])
    p_adv.add_argument("--probe-vacuity", action="store_true", help="Probe whether theorem hypotheses derive False.")
    p_adv.add_argument("--no-live-axioms", action="store_true", help="Run static surface & vacuity/tautology heuristics without requiring a prebuilt Lean host.")
    p_adv.add_argument("--timeout", type=int, default=120)
    p_adv.add_argument("--json", action="store_true")

    p_rp = sub.add_parser("review-packet", help="Build zero-history FORALL-LEAN-AGENT Fresh Reviewer packet.")
    p_rp.add_argument("candidate_file", help="Path to candidate .lean file.")
    p_rp.add_argument("--baseline", default=None, help="Optional baseline .lean file for statement lock.")
    p_rp.add_argument("--project", default=None)
    p_rp.add_argument("--require", action="append", default=[])
    p_rp.add_argument("--timeout", type=int, default=120)
    p_rp.add_argument("--allow-megatheorems", action="store_true")
    p_rp.add_argument("--no-live-axioms", action="store_true", help="Skip live Lean axiom/baseline subprocesses (static/API packet only).")
    p_rp.add_argument("--out", default=None, help="Optional output file for JSON packet or Markdown prompt.")
    p_rp.add_argument("--json", action="store_true")

    args = parser.parse_args(argv)
    if args.cmd == "surface":
        return cmd_surface(args)
    if args.cmd == "axioms":
        return cmd_axioms(args)
    if args.cmd == "gate":
        return cmd_gate(args)
    if args.cmd == "adversarial":
        return cmd_adversarial(args)
    if args.cmd == "review-packet":
        return cmd_review_packet(args)
    if args.cmd == "lake-check":
        return cmd_lake_check(args)
    if args.cmd == "baseline":
        res = audit_kernel_baseline(
            Path(args.baseline_file),
            Path(args.candidate_file),
            project=args.project,
            require=getattr(args, "require", None) or None,
            timeout=args.timeout,
            allow_megatheorems=bool(getattr(args, "allow_megatheorems", False)),
        )
        if args.json:
            print(json.dumps(res, indent=2, ensure_ascii=False))
        else:
            print(f"BASELINE LOCK [{'PASS' if res['ok'] else 'FAIL'}] status={res.get('status')}")
            for e in res.get("errors", []):
                print(f"  {e}")
        return 0 if res["ok"] else 1
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
