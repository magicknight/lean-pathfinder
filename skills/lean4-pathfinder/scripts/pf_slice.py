#!/usr/bin/env python3
"""Minimal Dependency Slicer & Cross-Version Porter for Lean 4 (PaperLib / Paper / OAI -> v4.36.0)."""

from __future__ import annotations

import argparse
from collections import deque
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
from typing import Any

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import pf_audit  # noqa: E402
import pf_env  # noqa: E402
import pf_fp_index  # noqa: E402

PROVER_PYTHON = Path(
    os.environ.get("PF_PROVER_PYTHON")
    or sys.executable
).expanduser()

BOUNDARY_ROOTS = frozenset({
    "Mathlib",
    "Physlib",
    "QuantumInfo",
    "PaperLib",
    "TauCeti",
    "Cslib",
    "CslibFrontier",
    "Batteries",
    "Init",
    "Std",
    "Lean",
    "LeanCert",
    "Smt",
    "Hammer",
    "PremiseSelection",
    "Architect",
    "Plausible",
    "Cli",
    "Aesop",
    "Auto",
    "Duper",
    "Qq",
    "ProofWidgets",
})

_OPEN_RE = re.compile(r"^[ \t]*(?:scoped[ \t]+)?open(?:\s+scoped)?[ \t]+([^\r\n]+)$")
_UNIVERSE_RE = re.compile(r"^[ \t]*universes?[ \t]+([^\r\n]+)$")
_VARIABLE_RE = re.compile(r"^[ \t]*(?:include|omit|variable|variables)[ \t]+([^\r\n]+)$")
_ATTR_LINE_RE = re.compile(r"^[ \t]*@\[[^\r\n]+\][ \t]*$")
_IDENT_SCAN_RE = re.compile(r"[A-Za-z_\u00a0-\uffff][A-Za-z0-9_'\u00a0-\uffff\.]*")
_STANDALONE_STOP_KW = frozenset({
    "theorem", "lemma", "def", "abbrev", "structure", "class", "inductive", "coinductive",
    "instance", "axiom", "opaque", "example", "megatheorem", "irreducible_def",
    "namespace", "section", "end", "mutual", "variable", "variables", "open", "export",
    "universe", "universes", "attribute", "notation", "infix", "infixl", "infixr",
    "prefix", "postfix", "syntax", "macro", "elab", "set_option", "#check", "#eval", "#print",
})
_LEAN_MOD_PREFIX_RE = re.compile(
    r"^([ \t]*(?:@\[[^\]]*\]\s*)*)(?:(?:private|public|protected|meta)\s+)+"
)


def _is_within(path: Path, parent: Path) -> bool:
    p_str = str(path.resolve())
    r_str = str(parent.resolve()).rstrip(os.sep)
    return p_str == r_str or p_str.startswith(r_str + os.sep)


def _find_source_root(file_path: Path, paths: dict[str, Path]) -> tuple[Path, str, str]:
    """Locate Lake package root, source layer, and toolchain string for `file_path`."""
    fp = file_path.resolve()
    layer = "Local"
    root: Path | None = None

    if _is_within(fp, paths["corpus"]):
        layer = "Paper"
    elif _is_within(fp, paths["formal_papers"]):
        root = paths["formal_papers"]
        layer = "PaperLib"
    elif _is_within(fp, paths["openai_math"]):
        oai_lean = paths["openai_math"] / "lean"
        root = oai_lean if oai_lean.is_dir() else paths["openai_math"]
        layer = "OAI"
    elif _is_within(fp, paths["hub"]):
        root = paths["hub"]
        layer = "Mathlib"

    if root is None:
        cur = fp.parent
        while cur != cur.parent:
            if (cur / "lakefile.toml").is_file() or (cur / "lakefile.lean").is_file():
                root = cur
                break
            cur = cur.parent
    if root is None:
        root = fp.parent

    tc = ""
    tc_file = root / "lean-toolchain"
    if tc_file.is_file():
        tc = tc_file.read_text(encoding="utf-8", errors="replace").strip()
    return root, layer, tc


def resolve_decl_source(
    decl_or_file: str,
    decl_name: str | None = None,
    *,
    db_path: str | Path | None = None,
) -> dict[str, Any]:
    """Resolve a Lean file path, module, or full declaration name to concrete source metadata."""
    paths = pf_fp_index.resolve_paths(db_path=db_path)
    key = (decl_or_file or "").strip()
    if not key:
        return {"ok": False, "error": "Provide a non-empty declaration name or file path."}

    cand_p = Path(key).expanduser()
    if cand_p.is_file():
        fp = cand_p.resolve()
        root, layer, tc = _find_source_root(fp, paths)
        try:
            mod = ".".join(fp.relative_to(root).with_suffix("").parts)
        except Exception:
            mod = fp.stem
        return {
            "ok": True,
            "file_path": str(fp),
            "decl_name": decl_name,
            "full_name": decl_name or "",
            "module": mod,
            "layer": layer,
            "source_root": str(root),
            "source_toolchain": tc,
        }

    if (paths["formal_papers"] / key).is_file():
        fp = (paths["formal_papers"] / key).resolve()
        root, layer, tc = _find_source_root(fp, paths)
        mod = ".".join(fp.relative_to(root).with_suffix("").parts)
        return {
            "ok": True,
            "file_path": str(fp),
            "decl_name": decl_name,
            "full_name": decl_name or "",
            "module": mod,
            "layer": layer,
            "source_root": str(root),
            "source_toolchain": tc,
        }

    if not paths["db"].is_file():
        return {"ok": False, "error": f"File not found and unified DB missing: {key!r}"}

    conn = pf_fp_index._get_read_conn(paths["db"])
    norm = pf_fp_index._normalize_fqn(key)
    row = conn.execute(
        """
        SELECT layer, kind, name, full_name, module, file_path, line
        FROM decls
        WHERE full_name = ? OR name = ?
        ORDER BY
            CASE WHEN full_name = ? THEN 0 ELSE 1 END,
            CASE layer
                WHEN 'PaperLib' THEN 1 WHEN 'Paper' THEN 2 WHEN 'OAI' THEN 3
                WHEN 'TauCeti' THEN 4 WHEN 'Cslib' THEN 5 WHEN 'CslibFrontier' THEN 6
                WHEN 'Physlib' THEN 7 ELSE 8 END
        LIMIT 1
        """,
        (norm, norm, norm),
    ).fetchone()
    if row is None:
        mod_row = conn.execute(
            "SELECT layer, module, file_path FROM decls WHERE module = ? LIMIT 1",
            (norm,),
        ).fetchone()
        if mod_row is None:
            return {"ok": False, "error": f"Declaration or module not found: {key!r}"}
        fp = Path(str(mod_row["file_path"])).resolve()
        if not fp.is_file():
            return {"ok": False, "error": f"Indexed file missing on disk: {fp}"}
        root, layer_fs, tc = _find_source_root(fp, paths)
        return {
            "ok": True,
            "file_path": str(fp),
            "decl_name": decl_name,
            "full_name": decl_name or "",
            "module": str(mod_row["module"]),
            "layer": str(mod_row["layer"] or layer_fs),
            "source_root": str(root),
            "source_toolchain": tc,
        }

    fp = Path(str(row["file_path"])).resolve()
    if not fp.is_file():
        return {"ok": False, "error": f"Indexed file missing on disk: {fp}"}
    root, layer_fs, tc = _find_source_root(fp, paths)
    return {
        "ok": True,
        "file_path": str(fp),
        "decl_name": decl_name or str(row["full_name"]),
        "full_name": str(row["full_name"]),
        "short_name": str(row["name"]),
        "module": str(row["module"]),
        "layer": str(row["layer"] or layer_fs),
        "source_root": str(root),
        "source_toolchain": tc,
    }


def _is_boundary_module(mod_name: str, source_layer: str) -> bool:
    root_seg = mod_name.split(".", 1)[0]
    if root_seg in BOUNDARY_ROOTS:
        if source_layer == "PaperLib" and root_seg == "PaperLib":
            # Keep PaperLib imports as boundary if they resolve cleanly in formal-papers host
            return True
        return True
    return False


def _module_to_local_path(mod_name: str, source_root: Path) -> Path | None:
    rel = Path(*pf_fp_index._split_lean_name(mod_name)).with_suffix(".lean")
    cand = (source_root / rel).resolve()
    if cand.is_file():
        return cand
    return None


def _parse_file_spans(
    file_path: Path,
    source_root: Path,
    source_layer: str,
) -> dict[str, Any]:
    """Parse one Lean file into header imports, boundary vs local deps, and declaration spans."""
    src = file_path.read_text(encoding="utf-8", errors="replace")
    masked = pf_fp_index.strip_comments_and_strings(src)
    raw_lines = src.splitlines()
    masked_lines = masked.splitlines()
    while len(masked_lines) < len(raw_lines):
        masked_lines.append("")

    header_imports = pf_fp_index._extract_header_imports(masked)
    boundary_imports: list[str] = []
    local_imports: list[tuple[str, Path]] = []
    for mod in header_imports:
        if _is_boundary_module(mod, source_layer):
            if mod not in boundary_imports:
                boundary_imports.append(mod)
        else:
            lpath = _module_to_local_path(mod, source_root)
            if lpath is not None:
                local_imports.append((mod, lpath))
            elif mod not in boundary_imports:
                boundary_imports.append(mod)

    try:
        mod_name = ".".join(file_path.relative_to(source_root).with_suffix("").parts)
    except Exception:
        mod_name = file_path.stem

    scopes: list[tuple[str, list[str], bool]] = []
    ns_segments: list[str] = []
    # Track active opens/universes/variables per scope stack depth (0 = file level)
    scope_opens: list[list[str]] = [[]]
    scope_univs: list[list[str]] = [[]]
    scope_vars: list[list[str]] = [[]]
    noncomputable_depth = 0
    scope_noncomp: list[bool] = [False]

    cmd_matches = list(pf_fp_index._COMMAND_RE.finditer(masked))
    n_lines = len(raw_lines)

    # First pass: locate line indices of every command match and file-level non-command scope directives
    cmd_lines: list[tuple[int, re.Match[str]]] = []
    last_pos, cur_line = 0, 1
    for m in cmd_matches:
        cur_line += masked.count("\n", last_pos, m.start())
        last_pos = m.start()
        cmd_lines.append((cur_line - 1, m))  # 0-based line index

    cmd_line_set = {ln for ln, _ in cmd_lines}

    # Scan line by line while consuming cmd_lines in order so opens/universes/variables stay synchronized
    cmd_by_line = {ln: m for ln, m in cmd_lines}
    decls: list[dict[str, Any]] = []

    def _push_scope(kind_tag: str, segs: list[str], pub: bool, is_noncomp: bool = False) -> None:
        nonlocal noncomputable_depth
        scopes.append((kind_tag, segs, pub))
        scope_opens.append([])
        scope_univs.append([])
        scope_vars.append([])
        scope_noncomp.append(is_noncomp)
        if is_noncomp:
            noncomputable_depth += 1

    def _pop_scope(end_raw: str | None) -> None:
        nonlocal noncomputable_depth
        before_len = len(scopes)
        pf_fp_index._pop_scope_end(scopes, ns_segments, end_raw)
        popped = max(0, before_len - len(scopes))
        for _ in range(popped):
            if len(scope_opens) > 1:
                scope_opens.pop()
                scope_univs.pop()
                scope_vars.pop()
                was_nc = scope_noncomp.pop()
                if was_nc:
                    noncomputable_depth = max(0, noncomputable_depth - 1)

    for idx_line in range(n_lines):
        ml_strip = masked_lines[idx_line].strip()
        if idx_line not in cmd_line_set:
            if _OPEN_RE.match(ml_strip):
                scope_opens[-1].append(raw_lines[idx_line].strip())
            elif _UNIVERSE_RE.match(ml_strip):
                scope_univs[-1].append(raw_lines[idx_line].strip())
            elif _VARIABLE_RE.match(ml_strip):
                scope_vars[-1].append(raw_lines[idx_line].strip())
            continue

        m = cmd_by_line[idx_line]
        if (ns_name := m.group("ns_name")) is not None:
            segs = pf_fp_index._split_lean_name(ns_name)
            if segs == ["_root_"]:
                _push_scope("ns_root", [], True)
                ns_segments.clear()
            elif segs:
                segs = segs[1:] if segs[0] == "_root_" else segs
                _push_scope("ns", segs, True)
                ns_segments.extend(segs)
            continue
        if (sec_mods := m.group("sec_mods")) is not None:
            sraw = m.group("sec_name") or ""
            is_nc = "noncomputable" in sec_mods
            _push_scope("sec", pf_fp_index._split_lean_name(sraw) if sraw else [], True, is_noncomp=is_nc)
            continue
        if (mut_mods := m.group("mutual")) is not None:
            _push_scope("mut", [], True, is_noncomp=("noncomputable" in mut_mods))
            continue
        if (kind := m.group("kind")) is None:
            _pop_scope(m.group("end_name"))
            continue

        attrs = m.group("attrs") or ""
        mods_raw = m.group("mods") or ""
        mods = set(pf_fp_index._MOD_TOKEN_RE.findall(mods_raw))
        raw_name = m.group("name") or ""
        fqn = pf_fp_index._qualify_lean_name(raw_name, ns_segments)
        if not fqn:
            continue
        short_name = fqn.rsplit(".", 1)[-1]

        # Determine start line (include contiguous @[...] attribute lines just above)
        start_idx = idx_line
        while start_idx > 0 and _ATTR_LINE_RE.match(masked_lines[start_idx - 1]):
            start_idx -= 1

        # Determine end line: before next command OR scope-closing `end` / directive at top indent
        end_idx = n_lines - 1
        for k in range(idx_line + 1, n_lines):
            if k in cmd_line_set:
                end_idx = k - 1
                break
            mk = masked_lines[k]
            mks = mk.strip()
            if mk and not mk[0].isspace():
                tok0 = mks.split(None, 1)[0]
                if tok0 in _STANDALONE_STOP_KW or tok0.startswith("#"):
                    end_idx = k - 1
                    break

        # Trim trailing empty lines, comment-only lines, or @[...] attribute lines belonging to next decl
        while end_idx > idx_line:
            raw_end = raw_lines[end_idx].strip()
            mask_end = masked_lines[end_idx].strip()
            if not raw_end or not mask_end or _ATTR_LINE_RE.match(mask_end):
                end_idx -= 1
            else:
                break

        raw_block = "\n".join(raw_lines[start_idx : end_idx + 1])
        masked_block = "\n".join(masked_lines[start_idx : end_idx + 1])

        active_opens = [op for grp in scope_opens for op in grp]
        active_univs = [uv for grp in scope_univs for uv in grp]
        active_vars = [vr for grp in scope_vars for vr in grp]
        norm_kind = "def" if kind == "irreducible_def" else ("instance" if kind.startswith("instance") else kind)
        decls.append(
            {
                "id": f"{mod_name}::{fqn}@L{start_idx + 1}",
                "kind": norm_kind,
                "name": short_name,
                "raw_name": raw_name,
                "full_name": fqn,
                "namespace": ".".join(ns_segments),
                "module": mod_name,
                "file_path": str(file_path),
                "start_line": start_idx + 1,
                "end_line": end_idx + 1,
                "is_private": "private" in mods,
                "in_noncomputable": noncomputable_depth > 0 or ("noncomputable" in mods_raw),
                "attrs": attrs.strip(),
                "opens": active_opens,
                "universes": active_univs,
                "variables": active_vars,
                "raw_text": raw_block,
                "masked_text": masked_block,
            }
        )

    return {
        "file_path": str(file_path),
        "module": mod_name,
        "boundary_imports": boundary_imports,
        "local_imports": local_imports,
        "decls": decls,
    }


def _strip_visibility_modifiers(decl_text: str) -> str:
    """Make sliced declaration standalone-friendly by stripping `private`/`public`/`meta` prefixes."""
    lines = decl_text.splitlines()
    for idx, ln in enumerate(lines):
        if ln.strip():
            lines[idx] = _LEAN_MOD_PREFIX_RE.sub(r"\1", ln, count=1)
            break
    return "\n".join(lines)


def _extract_axle_slice(
    file_path: Path,
    target_names: list[str],
    source_toolchain: str,
) -> dict[str, Any] | None:
    """Optional AXLE v1.10.0 cloud extractor when AXLE_API_KEY is set."""
    if not os.environ.get("AXLE_API_KEY", "").strip() or not PROVER_PYTHON.is_file():
        return None
    env_tag = "lean-4.36.0" if "4.36" in source_toolchain else "lean-4.34.1"
    content = file_path.read_text(encoding="utf-8", errors="replace")
    script = (
        "import json, sys, axle\n"
        "c = axle.AxleClient()\n"
        "resp = c.extract_decls(content=sys.stdin.read(), environment=sys.argv[1], names=json.loads(sys.argv[2]))\n"
        "print(json.dumps({'okay': getattr(resp, 'okay', True), 'content': getattr(resp, 'content', ''), 'decls': getattr(resp, 'decls', None)}, default=str))\n"
    )
    try:
        proc = subprocess.run(
            [str(PROVER_PYTHON), "-c", script, env_tag, json.dumps(target_names)],
            input=content,
            capture_output=True,
            text=True,
            timeout=30,
        )
        if proc.returncode == 0 and proc.stdout.strip():
            data = json.loads(proc.stdout.strip())
            if data.get("content"):
                return data
    except Exception:
        pass
    return None


def slice_declaration(
    decl_or_file: str,
    decl_name: str | None = None,
    *,
    max_depth: int = 6,
    max_decls: int = 80,
    include_private: bool = True,
    backend: str = "auto",
    db_path: str | Path | None = None,
) -> dict[str, Any]:
    """Extract a minimal self-contained dependency slice around a Lean declaration."""
    t0 = time.monotonic()
    info = resolve_decl_source(decl_or_file, decl_name=decl_name, db_path=db_path)
    if not info.get("ok"):
        return info

    entry_file = Path(info["file_path"])
    source_root = Path(info["source_root"])
    source_layer = str(info["layer"])
    source_tc = str(info["source_toolchain"])

    want_name = (decl_name or info.get("full_name") or info.get("short_name") or "").strip()

    if backend == "axle" or (backend == "auto" and os.environ.get("AXLE_API_KEY", "").strip() and "4.36" in source_tc):
        if want_name:
            ax_res = _extract_axle_slice(entry_file, [want_name, want_name.rsplit(".", 1)[-1]], source_tc)
            if ax_res is not None:
                return {
                    "ok": True,
                    "backend": "axle",
                    "target_decl": want_name,
                    "source_file": str(entry_file),
                    "source_layer": source_layer,
                    "source_toolchain": source_tc,
                    "sliced_decls": [want_name],
                    "boundary_imports": [],
                    "code": ax_res["content"],
                    "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
                }
        if backend == "axle":
            return {"ok": False, "error": "AXLE backend unavailable (requires AXLE_API_KEY and valid target decl)."}

    # Local offline BFS across entry file + local non-boundary imports
    parsed_files: dict[Path, dict[str, Any]] = {}
    file_queue: deque[Path] = deque([entry_file])
    max_files = 24
    while file_queue and len(parsed_files) < max_files:
        cur_f = file_queue.popleft().resolve()
        if cur_f in parsed_files or not cur_f.is_file():
            continue
        parsed = _parse_file_spans(cur_f, source_root, source_layer)
        parsed_files[cur_f] = parsed
        for _, lpath in parsed["local_imports"]:
            if lpath.resolve() not in parsed_files:
                file_queue.append(lpath.resolve())

    all_decls: list[dict[str, Any]] = []
    by_id: dict[str, dict[str, Any]] = {}
    by_fqn: dict[str, list[dict[str, Any]]] = {}
    by_short: dict[str, list[dict[str, Any]]] = {}
    for fpath, pdata in parsed_files.items():
        for d in pdata["decls"]:
            if not include_private and d["is_private"]:
                continue
            all_decls.append(d)
            by_id[d["id"]] = d
            by_fqn.setdefault(d["full_name"], []).append(d)
            by_short.setdefault(d["name"], []).append(d)

    if not all_decls:
        return {"ok": False, "error": f"No declarations parsed from {entry_file}"}

    # Locate target declaration
    target_rec: dict[str, Any] | None = None
    if want_name:
        if want_name in by_fqn:
            target_rec = by_fqn[want_name][0]
        else:
            short_w = want_name.rsplit(".", 1)[-1]
            cands = [
                d for d in by_short.get(short_w, [])
                if d["full_name"] == want_name or d["full_name"].endswith("." + want_name)
            ]
            if not cands:
                cands = by_short.get(short_w, [])
            if cands:
                same_file = [d for d in cands if d["file_path"] == str(entry_file)]
                target_rec = same_file[0] if same_file else cands[0]
    else:
        entry_decls = parsed_files[entry_file.resolve()]["decls"]
        target_rec = entry_decls[-1] if entry_decls else all_decls[-1]

    if target_rec is None:
        return {"ok": False, "error": f"Declaration {want_name!r} not found in {entry_file} (or local imports)."}

    # BFS over local declaration identifier references
    visited: dict[str, dict[str, Any]] = {target_rec["id"]: target_rec}
    edges: dict[str, set[str]] = {target_rec["id"]: set()}  # id -> set of dep ids
    bfs: deque[tuple[str, int]] = deque([(target_rec["id"], 0)])

    def _resolve_token_decls(tok: str, cur: dict[str, Any]) -> list[dict[str, Any]]:
        matches: list[dict[str, Any]] = []
        if tok in by_fqn:
            matches.extend(by_fqn[tok])
        elif cur["namespace"] and f"{cur['namespace']}.{tok}" in by_fqn:
            matches.extend(by_fqn[f"{cur['namespace']}.{tok}"])
        elif "." in tok:
            tail = tok.rsplit(".", 1)[-1]
            for d in by_short.get(tail, []):
                if d["full_name"].endswith("." + tok) or d["full_name"] == tok:
                    matches.append(d)
        elif tok in by_short:
            cands = by_short[tok]
            same_f = [d for d in cands if d["file_path"] == cur["file_path"] and d["start_line"] < cur["start_line"]]
            if same_f:
                matches.extend(same_f)
            elif len(tok) >= 2 or not tok.islower():
                same_ns = [d for d in cands if d["namespace"] == cur["namespace"]]
                matches.extend(same_ns if same_ns else cands[:2])
        return matches

    while bfs and len(visited) < max_decls:
        cur_id, depth = bfs.popleft()
        if depth >= max_depth:
            continue
        cur_rec = visited[cur_id]
        raw_tokens = set(_IDENT_SCAN_RE.findall(cur_rec["masked_text"]))
        # Also include suffixes of dotted tokens
        scan_tokens = set(raw_tokens)
        for rt in raw_tokens:
            if "." in rt:
                parts = rt.split(".")
                for k in range(len(parts)):
                    scan_tokens.add(".".join(parts[k:]))

        for tok in sorted(scan_tokens):
            if tok == cur_rec["name"] or tok == cur_rec["full_name"]:
                continue
            for dep in _resolve_token_decls(tok, cur_rec):
                did = dep["id"]
                if did == cur_id:
                    continue
                edges[cur_id].add(did)
                if did not in visited and len(visited) < max_decls:
                    visited[did] = dep
                    edges[did] = set()
                    bfs.append((did, depth + 1))

    # Topological order: deps first, breaking ties by file & start_line
    file_order = {str(fp): idx for idx, fp in enumerate(parsed_files.keys())}
    indeg: dict[str, int] = {did: 0 for did in visited}
    rev_adj: dict[str, list[str]] = {did: [] for did in visited}
    for u, deps in edges.items():
        for v in deps:
            if v in visited and v != u:
                indeg[u] += 1
                rev_adj[v].append(u)

    ready = sorted(
        [did for did, deg in indeg.items() if deg == 0],
        key=lambda x: (-file_order.get(visited[x]["file_path"], 99), visited[x]["start_line"]),
    )
    ordered_ids: list[str] = []
    while ready:
        cur_id = ready.pop(0)
        ordered_ids.append(cur_id)
        for nxt in rev_adj[cur_id]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                ready.append(nxt)
        ready.sort(key=lambda x: (-file_order.get(visited[x]["file_path"], 99), visited[x]["start_line"]))
    for did in visited:
        if did not in ordered_ids:
            ordered_ids.append(did)

    # Collect minimal boundary imports & file-scoped headers from ONLY the files touched by ordered_ids
    used_files = {visited[did]["file_path"] for did in ordered_ids}
    b_imports: list[str] = []
    seen_bi: set[str] = set()
    for fp_str, pdata in parsed_files.items():
        if str(fp_str) not in used_files:
            continue
        for bm in pdata["boundary_imports"]:
            if bm not in seen_bi:
                seen_bi.add(bm)
                b_imports.append(bm)
    if not b_imports:
        b_imports = ["Mathlib"]

    any_noncomp = any(visited[did]["in_noncomputable"] for did in ordered_ids)
    all_univs: list[str] = []
    all_opens: list[str] = []
    for did in ordered_ids:
        for u in visited[did]["universes"]:
            if u not in all_univs:
                all_univs.append(u)
        for op in visited[did]["opens"]:
            if op not in all_opens:
                all_opens.append(op)

    lines: list[str] = [f"import {bm}" for bm in b_imports]
    lines.append("")
    lines.extend(all_univs)
    lines.extend(all_opens)
    if all_univs or all_opens:
        lines.append("")
    if any_noncomp:
        lines.append("noncomputable section")
        lines.append("")

    cur_ns: str = ""
    for did in ordered_ids:
        rec = visited[did]
        ns = rec["namespace"]
        if ns != cur_ns:
            if cur_ns:
                lines.append(f"end {cur_ns}")
                lines.append("")
            if ns:
                lines.append(f"namespace {ns}")
                lines.append("")
            cur_ns = ns
        lines.append(_strip_visibility_modifiers(rec["raw_text"]))
        lines.append("")

    if cur_ns:
        lines.append(f"end {cur_ns}")
        lines.append("")
    if any_noncomp:
        lines.append("end")
        lines.append("")

    code = "\n".join(lines).rstrip() + "\n"
    return {
        "ok": True,
        "backend": "local_offline",
        "target_decl": target_rec["full_name"],
        "source_file": str(entry_file),
        "source_layer": source_layer,
        "source_toolchain": source_tc,
        "sliced_decls": [visited[did]["full_name"] for did in ordered_ids],
        "decl_count": len(ordered_ids),
        "boundary_imports": b_imports,
        "code": code,
        "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
    }


def _rewrite_mathlib_fallback(code: str) -> str:
    """Collapse fragmented Mathlib.* imports to `import Mathlib` when porting older v4.34.1 slices."""
    out: list[str] = []
    added_mathlib = False
    for ln in code.splitlines():
        m = re.match(r"^\s*import\s+(Mathlib(?:\.\S+)?)\s*$", ln)
        if m:
            if not added_mathlib:
                out.append("import Mathlib")
                added_mathlib = True
            continue
        out.append(ln)
    return "\n".join(out).rstrip() + "\n"


def _prune_missing_olean_imports(code: str, errors: list[str]) -> str:
    """Drop unused unbuilt module imports reported as missing `.olean`, ensuring `import Mathlib` if needed."""
    missing_mods: set[str] = set()
    for err in errors:
        m = re.search(r"of module ([A-Za-z0-9_.«»]+) does not exist", err)
        if m:
            missing_mods.add(m.group(1))
    if not missing_mods:
        return code
    kept: list[str] = []
    had_mathlib = False
    for ln in code.splitlines():
        m_imp = re.match(r"^\s*import\s+(\S+)\s*$", ln)
        if m_imp:
            mod = m_imp.group(1)
            if mod in missing_mods:
                continue
            if mod == "Mathlib" or mod.startswith("Mathlib."):
                had_mathlib = True
        kept.append(ln)
    if not had_mathlib:
        kept.insert(0, "import Mathlib")
    return "\n".join(kept).rstrip() + "\n"


def port_sliced_declaration(
    decl_or_file: str,
    decl_name: str | None = None,
    *,
    target_host: str | None = None,
    target_require: list[str] | None = None,
    repair_rounds: int = 3,
    timeout: int = 90,
    backend: str = "auto",
    db_path: str | Path | None = None,
) -> dict[str, Any]:
    """Slice a declaration from PaperLib/Paper/OAI and verify/port it onto a v4.36.0 host."""
    t0 = time.monotonic()
    sl = slice_declaration(decl_or_file, decl_name=decl_name, backend=backend, db_path=db_path)
    if not sl.get("ok"):
        return sl

    import pf_repair  # noqa: E402

    code = sl["code"]
    eff_req = list(target_require) if target_require else (pf_env.infer_requirements_from_source(code) or None)
    if eff_req:
        eff_req = [r for r in eff_req if r != "oai"] or None
    host = pf_env.select_host(project=target_host, cwd=Path.cwd(), require=eff_req)
    host_dir = Path(host["path"])

    tmp_root = Path(os.environ.get("TMPDIR") or "/tmp")
    tmp_root.mkdir(parents=True, exist_ok=True)
    repaired = False

    with tempfile.TemporaryDirectory(prefix="pf_port_", dir=str(tmp_root)) as td:
        fp = Path(td) / "PortedSlice.lean"
        fp.write_text(code, encoding="utf-8")
        ax = pf_audit.run_axiom_audit([fp], project=str(host_dir), require=eff_req, timeout=timeout)

        # Fallback 1: prune unused unbuilt modules (e.g. optional TauCeti leaf without .olean)
        if not ax.get("ok"):
            err_list = [e for rep in ax.get("reports", []) for e in rep.get("errors", [])]
            code_pruned = _prune_missing_olean_imports(code, err_list)
            if code_pruned != code:
                code = code_pruned
                eff_req_p = list(target_require) if target_require else (pf_env.infer_requirements_from_source(code) or None)
                if eff_req_p:
                    eff_req_p = [r for r in eff_req_p if r != "oai"] or None
                host = pf_env.select_host(project=target_host, cwd=Path.cwd(), require=eff_req_p)
                host_dir = Path(host["path"])
                eff_req = eff_req_p
                fp.write_text(code, encoding="utf-8")
                ax = pf_audit.run_axiom_audit([fp], project=str(host_dir), require=eff_req, timeout=timeout)

        # Fallback 2: if an old OAI v4.34.1 slice imports a moved Mathlib leaf module, collapse to `import Mathlib`
        if not ax.get("ok") and sl.get("source_layer") == "OAI":
            err_blob = " ".join(e for rep in ax.get("reports", []) for e in rep.get("errors", []))
            if "unknown module" in err_blob or "unknown package" in err_blob or "object file" in err_blob:
                code_fb = _rewrite_mathlib_fallback(code)
                if code_fb != code:
                    code = code_fb
                    fp.write_text(code, encoding="utf-8")
                    ax = pf_audit.run_axiom_audit([fp], project=str(host_dir), require=eff_req, timeout=timeout)

        if not ax.get("ok") and repair_rounds > 0:
            rep_res = pf_repair.repair_lean_code(
                code,
                project=str(host_dir),
                require=eff_req,
                max_rounds=repair_rounds,
                timeout=timeout,
                use_rag=False,
            )
            if rep_res.get("ok") and rep_res.get("code"):
                code = str(rep_res["code"])
                repaired = True
                fp.write_text(code, encoding="utf-8")
                ax = pf_audit.run_axiom_audit([fp], project=str(host_dir), require=eff_req, timeout=timeout)

    compiled = bool(ax.get("ok"))
    axiom_pure = bool(ax.get("axiom_pure")) and not bool(ax.get("megatheorem_axioms"))
    rep0 = (ax.get("reports") or [{}])[0]
    return {
        "ok": bool(compiled and axiom_pure),
        "compiled": compiled,
        "repaired": repaired,
        "axiom_pure": axiom_pure,
        "axioms": rep0.get("axioms", []),
        "disallowed_axioms": rep0.get("disallowed_axioms", []),
        "target_decl": sl["target_decl"],
        "source_file": sl["source_file"],
        "source_layer": sl["source_layer"],
        "source_toolchain": sl["source_toolchain"],
        "target_host": str(host_dir),
        "target_toolchain": str(host.get("toolchain", "")),
        "sliced_decls": sl["sliced_decls"],
        "boundary_imports": sl["boundary_imports"],
        "errors": rep0.get("errors", [])[:10],
        "code": code,
        "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="pf_slice.py",
        description="Minimal dependency slicer and cross-version Lean 4 porter.",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    for cname in ("slice", "port"):
        p = sub.add_parser(cname)
        p.add_argument("target", help="Full declaration name, module, or Lean file path.")
        p.add_argument("--decl", default=None, help="Optional declaration name inside file.")
        p.add_argument("--backend", choices=("auto", "local", "axle"), default="auto")
        p.add_argument("--db", default=None)
        p.add_argument("--json", action="store_true")
        if cname == "slice":
            p.add_argument("--max-depth", type=int, default=6)
            p.add_argument("--max-decls", type=int, default=80)
        else:
            p.add_argument("--project", default=None)
            p.add_argument("--require", action="append", default=[])
            p.add_argument("--repair-rounds", type=int, default=3)
            p.add_argument("--timeout", type=int, default=90)

    args = parser.parse_args(argv)
    if args.cmd == "slice":
        res = slice_declaration(
            args.target,
            decl_name=args.decl,
            max_depth=args.max_depth,
            max_decls=args.max_decls,
            backend=args.backend,
            db_path=args.db,
        )
    else:
        res = port_sliced_declaration(
            args.target,
            decl_name=args.decl,
            target_host=args.project,
            target_require=args.require or None,
            repair_rounds=args.repair_rounds,
            timeout=args.timeout,
            backend=args.backend,
            db_path=args.db,
        )
    if args.json:
        print(json.dumps(res, indent=2, ensure_ascii=False))
    else:
        if res.get("ok"):
            print(f"[{args.cmd.upper()} OK] {res.get('target_decl')} ({len(res.get('sliced_decls', []))} decls, {res.get('elapsed_ms')}ms)")
            print(res.get("code", ""))
        else:
            print(f"[{args.cmd.upper()} FAIL] {res.get('error') or res.get('errors')}", file=sys.stderr)
    return 0 if res.get("ok") else 1


if __name__ == "__main__":
    raise SystemExit(main())
