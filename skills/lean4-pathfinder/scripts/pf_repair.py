#!/usr/bin/env python3
"""APOLLO-style iterative Lean 4 proof diagnosis, localized repair & hole extraction."""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import pf_audit  # noqa: E402
import pf_env  # noqa: E402
import pf_probe  # noqa: E402
try:
    import pf_fp_index  # noqa: E402
except Exception:  # pragma: no cover
    pf_fp_index = None  # type: ignore[assignment]


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

BASE_REPAIR_TACTICS: list[tuple[str, str]] = [
    ("rfl", "rfl"),
    ("decide", "decide"),
    ("norm_num", "norm_num"),
    ("omega", "omega"),
    ("positivity", "positivity"),
    ("ring", "ring"),
    ("linarith", "linarith"),
    ("nlinarith", "nlinarith"),
    ("grind", "grind"),
    ("simp_all", "simp_all"),
    ("simp_all_norm_num", "simp_all; norm_num"),
    ("field_simp_ring", "field_simp; ring"),
    ("field_simp_grind", "field_simp; grind"),
    ("norm_cast", "norm_cast"),
    ("simp", "simp"),
    ("ext_simp", "ext <;> simp"),
    ("ext1_simp", "ext : 1 <;> simp"),
    ("ext_simp_all", "ext <;> simp_all"),
    ("aesop", "aesop"),
]


def _extract_decl_blocks(lines: list[str]) -> list[dict[str, Any]]:
    """Locate declarations and their top-level `:= ...` proof spans in Lean source lines."""
    stripped_lines = pf_audit.strip_comments_and_strings("\n".join(lines)).splitlines()
    while len(stripped_lines) < len(lines):
        stripped_lines.append("")
    decls: list[dict[str, Any]] = []
    n = len(lines)
    i = 0
    while i < n:
        parsed_decl = pf_audit.match_decl_start(stripped_lines[i])
        if not parsed_decl:
            i += 1
            continue
        kind, name, after_off = parsed_decl
        start = i
        j = i + 1
        while j < n:
            if (
                pf_audit.match_decl_start(stripped_lines[j])
                or pf_probe.NAMESPACE_RE.match(stripped_lines[j])
                or pf_probe.SECTION_RE.match(stripped_lines[j])
                or pf_probe.MUTUAL_RE.match(stripped_lines[j])
                or pf_probe.END_RE.match(stripped_lines[j])
            ):
                break
            j += 1
        end = j - 1
        while end > start and not stripped_lines[end].strip():
            end -= 1

        assign_line: int | None = None
        assign_col: int | None = None
        p = b = br = 0
        for k in range(start, end + 1):
            sline = stripped_lines[k]
            c_idx = after_off if k == start else 0
            ln_len = len(sline)
            while c_idx < ln_len:
                ch = sline[c_idx]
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
                elif p == 0 and b == 0 and br == 0 and sline[c_idx : c_idx + 2] == ":=":
                    assign_line = k
                    assign_col = c_idx
                    break
                c_idx += 1
            if assign_line is not None:
                break

        decls.append(
            {
                "kind": kind,
                "name": name,
                "after_off": after_off,
                "start_line": start + 1,
                "end_line": end + 1,
                "start_idx": start,
                "end_idx": end,
                "assign_line": assign_line,
                "assign_col": assign_col,
            }
        )
        i = max(i + 1, end + 1)
    return decls


def _extract_decl_signature(lines: list[str], decl: dict[str, Any]) -> str | None:
    al = decl.get("assign_line")
    ac = decl.get("assign_col")
    if al is None or ac is None:
        return None
    start_idx = decl["start_idx"]
    after_off = int(decl.get("after_off", 0) or 0)
    if al == start_idx:
        return lines[start_idx][after_off:ac].strip()
    parts = [lines[start_idx][after_off:], *lines[start_idx + 1 : al], lines[al][:ac]]
    return "\n".join(parts).strip()


def _clean_try_this_suggestion(raw_sug: str) -> str | None:
    s = raw_sug.strip()
    if s.startswith("[apply]"):
        s = s[len("[apply]") :].strip()
    if s.startswith("Try this:"):
        s = s[len("Try this:") :].strip()
    if not s or re.search(r"\b(sorry|admit|native_decide)\b", s):
        return None
    return s


def _candidate_tactics_for_code(code: str, host: dict[str, Any]) -> list[tuple[str, str]]:
    tactics = list(BASE_REPAIR_TACTICS)
    if re.search(r"^\s*import\s+LeanCert\b", code, flags=re.MULTILINE) or host.get("has_leancert"):
        if re.search(r"\bimport\s+LeanCert\b", code):
            tactics.append(("leancert_kernel", "leancert (trust := kernel)"))
    if re.search(r"^\s*import\s+Smt\b", code, flags=re.MULTILINE):
        tactics.append(("smt", "smt"))
    if re.search(r"^\s*import\s+Hammer\b", code, flags=re.MULTILINE):
        tactics.append(("hammer", "hammer []"))
    return tactics


def _probe_and_audit(
    code: str,
    host_dir: Path,
    timeout: int,
    lean_server_url: str | None = None,
) -> dict[str, Any]:
    decls = pf_probe._extract_qualified_decls(code)
    probe_code = code.rstrip() + "\n"
    if decls:
        probe_code += "\n" + "\n".join(f"#print axioms _root_.{d}" for d in decls) + "\n"

    res = pf_env.run_lean_probe(probe_code, host_dir, timeout=timeout, lean_server_url=lean_server_url)
    diags = res["diagnostics"]
    axioms_map = pf_probe._parse_axioms_from_infos(diags["infos"])
    bad_axioms: dict[str, list[str]] = {}
    has_sorry_ax = False
    for d, axs in axioms_map.items():
        extra = sorted(axs - ALLOWED_AXIOMS)
        if extra:
            bad_axioms[d] = extra
        if "sorryAx" in axs:
            has_sorry_ax = True

    surf = pf_audit.audit_surface_text(code, "<repair>", allow_sorry=False)
    clean_ok = (
        bool(res["ok"])
        and not diags["has_sorry_warning"]
        and not has_sorry_ax
        and not bad_axioms
        and bool(surf["ok"])
    )
    return {
        "clean_ok": clean_ok,
        "res": res,
        "diags": diags,
        "decls": decls,
        "axioms": {k: sorted(v) for k, v in axioms_map.items()},
        "disallowed_axioms": bad_axioms,
        "surface": surf,
    }


def _splice_imports(lines: list[str], extra_imports: list[str]) -> list[str]:
    """Insert missing `import ...` statements after `module`/existing leading imports without duplicates."""
    existing: set[str] = set()
    insert_at = 0
    imp_re = re.compile(r"^\s*(?:public\s+|meta\s+)*import\s+")
    mod_re = re.compile(r"^\s*(?:prelude\s+)?module\b")
    for idx, ln in enumerate(lines):
        st = ln.strip()
        if mod_re.match(st):
            insert_at = max(insert_at, idx + 1)
        if imp_re.match(st):
            normalized = re.sub(r"^(?:public|meta)\s+", "", st).strip()
            existing.add(st)
            existing.add(normalized)
            insert_at = idx + 1
    to_add = [imp.strip() for imp in extra_imports if imp.strip() and imp.strip() not in existing]
    if not to_add:
        return list(lines)
    return lines[:insert_at] + to_add + lines[insert_at:]


def _stage2_capability_candidates(code: str, host: dict[str, Any]) -> list[tuple[str, str, list[str]]]:
    """Return `(label, tactic, required_imports)` entries enabled by host capabilities but not yet imported."""
    cands: list[tuple[str, str, list[str]]] = []
    if host.get("has_leancert") and not re.search(r"^\s*import\s+LeanCert\b", code, flags=re.MULTILINE):
        cands.append(("leancert_kernel", "leancert (trust := kernel)", ["import LeanCert.Tactic"]))
    if host.get("has_smt") and not re.search(r"^\s*import\s+Smt\b", code, flags=re.MULTILINE):
        smt_imps = ["import Smt"]
        if "Real" in code or "ℝ" in code:
            smt_imps.append("import Smt.Real")
        cands.append(("smt", "smt", smt_imps))
        cands.append(("smt_mono", "smt +mono", smt_imps))
    if host.get("has_hammer") and not re.search(r"^\s*import\s+Hammer\b", code, flags=re.MULTILINE):
        cands.append(("hammer", "hammer []", ["import Hammer"]))
    return cands


def _extract_safe_rag_tactic_candidates(proofs: list[dict[str, Any]], max_cands: int = 8) -> list[tuple[str, str]]:
    """Extract safe, self-contained tactic blocks/idioms from retrieved PURE Lean 4.36 proofs."""
    seen: set[str] = set()
    cands: list[tuple[str, str]] = []
    bad_tok_re = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|implemented_by|unsafe|partial|ofReduceBool|trustCompiler)\b")
    for idx, pr in enumerate(proofs):
        body = str(pr.get("proof_body") or "").strip()
        if not body or bad_tok_re.search(body):
            continue
        if body.startswith("by"):
            tactic_body = body[2:].strip()
            lines = [ln.strip() for ln in tactic_body.splitlines() if ln.strip() and not ln.strip().startswith("--")]
            if 1 <= len(lines) <= 4 and len(tactic_body) <= 220:
                norm_tac = "\n".join(lines)
                if norm_tac not in seen:
                    seen.add(norm_tac)
                    cands.append((f"rag_{idx}", norm_tac))
        for t in pr.get("tactics") or []:
            t_s = str(t).strip()
            if t_s in {
                "gcongr", "continuity", "measurability", "abel", "module", "noncomm_ring",
                "push_neg", "fin_cases", "interval_cases", "simp_all", "field_simp; grind",
                "field_simp; ring", "decide +revert",
            } and t_s not in seen:
                seen.add(t_s)
                cands.append((f"rag_tac_{t_s}", t_s))
        if len(cands) >= max_cands:
            break
    return cands[:max_cands]


def _retrieve_rag_hints(
    sig: str,
    limit: int = 5,
    *,
    exclude_full_name: str | None = None,
    exclude_module: str | None = None,
) -> dict[str, Any]:
    """Query unified Formal Papers index for strictly PURE proof patterns and declarations."""
    if pf_fp_index is None:
        return {"proofs": [], "decls": []}
    db_path = pf_env.get_formal_papers_paths()["index_db"]
    if not db_path.is_file():
        return {"proofs": [], "decls": []}
    try:
        pr_res = pf_fp_index.search_proofs(sig, limit=max(limit, 8), db_path=db_path)
        dc_res = pf_fp_index.search_decls(sig, purity="pure", limit=max(limit, 8), db_path=db_path)

        def _kept(row: dict[str, Any]) -> bool:
            if exclude_full_name and row.get("full_name") == exclude_full_name:
                return False
            if exclude_module and row.get("module") == exclude_module:
                return False
            return True

        return {
            "proofs": [
                {
                    "layer": p["layer"],
                    "full_name": p["full_name"],
                    "module": p["module"],
                    "signature": p["signature"],
                    "tactics": p["tactics"],
                    "proof_body": p["proof_body"],
                    "purity": "PURE",
                }
                for p in pr_res.get("proofs", [])
                if _kept(p)
            ][:3],
            "decls": [
                {
                    "layer": d["layer"],
                    "kind": d["kind"],
                    "full_name": d["full_name"],
                    "module": d["module"],
                    "signature": d["signature"],
                    "purity": d["purity"],
                }
                for d in dc_res.get("matches", [])
                if _kept(d)
            ][:3],
        }
    except Exception:
        return {"proofs": [], "decls": []}


def _local_def_unfold_candidates(prefix_lines: list[str], sig: str) -> list[tuple[str, str]]:
    """Generate generic unfolding/simp tactics from local `def`/`*_def`/`*_apply` lemmas mentioned in `sig`."""
    sig_words = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", sig))
    local_defs: list[str] = []
    helper_lemmas: list[str] = []
    seen_defs: set[str] = set()
    seen_helpers: set[str] = set()
    for blk in _extract_decl_blocks(prefix_lines):
        if prefix_lines[blk["start_idx"]].lstrip().startswith("private "):
            continue
        kind = blk.get("kind")
        raw_name = str(blk.get("name") or "")
        short_name = raw_name.split(".")[-1]
        if not short_name:
            continue
        if kind in ("def", "abbrev"):
            if short_name in sig_words and short_name not in seen_defs:
                seen_defs.add(short_name)
                local_defs.append(short_name)
        elif kind in ("theorem", "lemma"):
            for suf in ("_def", "_apply"):
                if short_name.endswith(suf):
                    root = short_name[: -len(suf)]
                    if root in sig_words and short_name not in seen_helpers:
                        seen_helpers.add(short_name)
                        helper_lemmas.append(short_name)
                    break

    defs_sub = local_defs[:4]
    helpers_sub = helper_lemmas[:4]
    simp_items = [*helpers_sub, *defs_sub][:5]
    cands: list[tuple[str, str]] = []
    if defs_sub:
        d_str = " ".join(defs_sub)
        cands.extend([
            ("local_unfold_omega", f"unfold {d_str}; omega"),
            ("local_unfold_positivity", f"unfold {d_str}; positivity"),
            ("local_unfold_ring", f"unfold {d_str}; ring"),
            ("local_unfold_simp_all", f"unfold {d_str}; simp_all"),
        ])
    if simp_items:
        s_str = ", ".join(simp_items)
        cands.extend([
            ("local_simp_all", f"simp_all [{s_str}]"),
            ("local_ext_simp", f"ext <;> simp [{s_str}]"),
            ("local_ext_simp_ring", f"ext; simp only [{s_str}]; ring"),
            ("local_ext_simp_all", f"ext <;> simp_all [{s_str}]"),
        ])
    if helpers_sub:
        h_str = ", ".join(helpers_sub)
        cands.extend([
            ("local_rw_simp_all", f"rw [{h_str}]; simp_all"),
            ("local_rw_grind", f"rw [{h_str}]; grind"),
            ("local_rw_norm_num", f"rw [{h_str}]; norm_num"),
        ])
    return cands


def _run_tactic_batch_probe(
    prefix_lines: list[str],
    ex_head: str,
    tactics: list[tuple[str, str]],
    host_dir: Path,
    timeout: int,
    lean_server_url: str | None = None,
) -> str | None:
    if not tactics:
        return None
    prefix_code = "\n".join(prefix_lines)
    probe_lines = [prefix_code] if prefix_code.strip() else []
    probe_lines.append("")
    spans: list[dict[str, Any]] = []
    for label, tac in tactics:
        start_ln = sum(item.count("\n") + 1 for item in probe_lines) + 1
        probe_lines.append(f"{ex_head} := by")
        for sub_ln in tac.splitlines():
            probe_lines.append(f"  {sub_ln}")
        end_ln = sum(item.count("\n") + 1 for item in probe_lines)
        probe_lines.append("")
        spans.append({"label": label, "tactic": tac, "start": start_ln, "end": end_ln})

    res = pf_env.run_lean_probe(
        "\n".join(probe_lines) + "\n",
        host_dir,
        timeout=timeout,
        lean_server_url=lean_server_url,
    )
    diags = res["diagnostics"]
    for sp in spans:
        errs = [e for e in diags["errors"] if sp["start"] <= e["line"] <= sp["end"]]
        if not errs:
            warns = [w for w in diags["warnings"] if sp["start"] <= w["line"] <= sp["end"]]
            if not any("sorry" in w["full_message"].lower() for w in warns):
                for tt in diags.get("try_this", []):
                    if sp["start"] <= tt["line"] <= sp["end"] and tt.get("suggestions"):
                        sug = _clean_try_this_suggestion(tt["suggestions"][0])
                        if sug:
                            return sug
                return sp["tactic"]
    return None


def _find_winning_tactic_and_imports_for_decl(
    lines: list[str],
    decl: dict[str, Any],
    host: dict[str, Any],
    timeout: int,
    lean_server_url: str | None = None,
    use_rag: bool = True,
    exclude_full_name: str | None = None,
    exclude_module: str | None = None,
) -> tuple[str, list[str]] | None:
    sig = _extract_decl_signature(lines, decl)
    if not sig:
        return None
    full_code = "\n".join(lines)
    tactics = _candidate_tactics_for_code(full_code, host)
    ex_head = pf_probe._format_sig_for_example(sig)
    prefix_lines = lines[: decl["start_idx"]]
    local_cands = _local_def_unfold_candidates(prefix_lines, sig)
    if local_cands:
        tactics = [*tactics, *local_cands]
    host_dir = Path(host["path"])

    win = _run_tactic_batch_probe(prefix_lines, ex_head, tactics, host_dir, timeout, lean_server_url=lean_server_url)
    if win is not None:
        return win, []

    if use_rag:
        rag = _retrieve_rag_hints(
            sig,
            limit=6,
            exclude_full_name=exclude_full_name,
            exclude_module=exclude_module,
        )
        rag_cands = _extract_safe_rag_tactic_candidates(rag.get("proofs", []), max_cands=8)
        if rag_cands:
            win_rag = _run_tactic_batch_probe(
                prefix_lines,
                ex_head,
                rag_cands,
                host_dir,
                timeout,
                lean_server_url=lean_server_url,
            )
            if win_rag is not None:
                return win_rag, []

    stage2 = _stage2_capability_candidates(full_code, host)
    for label, tac, req_imps in stage2:
        augmented_prefix = _splice_imports(prefix_lines, req_imps)
        win2 = _run_tactic_batch_probe(
            augmented_prefix,
            ex_head,
            [(label, tac)],
            host_dir,
            timeout,
            lean_server_url=lean_server_url,
        )
        if win2 is not None:
            return win2, req_imps
    return None


def _find_winning_tactic_for_decl(
    lines: list[str],
    decl: dict[str, Any],
    host: dict[str, Any],
    timeout: int,
    lean_server_url: str | None = None,
) -> str | None:
    res = _find_winning_tactic_and_imports_for_decl(lines, decl, host, timeout, lean_server_url=lean_server_url)
    return res[0] if res is not None else None


def _replace_decl_body(lines: list[str], decl: dict[str, Any], tactic_text: str) -> list[str]:
    al = decl["assign_line"]
    ac = decl["assign_col"]
    if al is None or ac is None:
        return lines
    prefix_head = lines[al][:ac].rstrip()
    indent_m = re.match(r"^(\s*)", lines[decl["start_idx"]])
    base_indent = indent_m.group(1) if indent_m else ""
    new_block = [f"{prefix_head} := by"] + [f"{base_indent}  {ln.strip()}" for ln in tactic_text.splitlines()]
    return lines[:al] + new_block + lines[decl["end_idx"] + 1 :]


def repair_lean_code(
    raw_code: str,
    project: str | None = None,
    require: list[str] | None = None,
    max_rounds: int = 5,
    timeout: int = 120,
    imports: str = "import Mathlib",
    open_ns: str = "",
    cwd_hint: Path | None = None,
    lean_server_url: str | None = None,
    use_rag: bool = True,
    exclude_full_name: str | None = None,
    exclude_module: str | None = None,
) -> dict[str, Any]:
    """Iteratively diagnose and repair Lean 4 proof failures using try-this hints, tactic cascades, and Formal-Papers RAG."""
    cur_code = pf_probe._prepare_snippet_code(raw_code, imports, open_ns)
    eff_req = list(require or [])
    if not eff_req:
        eff_req = pf_env.infer_requirements_from_source(cur_code)

    host = pf_env.select_host(project=project, cwd=cwd_hint or Path.cwd(), require=eff_req or None)
    host_dir = Path(host["path"])

    history: list[dict[str, Any]] = []
    final_eval: dict[str, Any] | None = None

    for rnd in range(1, max(0, int(max_rounds)) + 1):
        ev = _probe_and_audit(cur_code, host_dir, timeout=timeout, lean_server_url=lean_server_url)
        final_eval = ev
        if ev["clean_ok"]:
            return {
                "ok": True,
                "repaired": len(history) > 0,
                "already_clean": len(history) == 0,
                "rounds": len(history),
                "host": str(host_dir),
                "code": cur_code,
                "axioms": ev["axioms"],
                "disallowed_axioms": ev["disallowed_axioms"],
                "history": history,
            }

        lines = cur_code.splitlines()
        diags = ev["diags"]
        changed = False
        actions: list[str] = []

        # Strategy A: Apply first clean try_this suggestion on an active tactic line (never overwrite headers/signatures)
        if diags["try_this"]:
            header_guard_re = re.compile(
                r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|private|protected|partial|unsafe|local|scoped)\s+)*"
                r"(?:import|open|namespace|section|end|universe|variable|theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque)\b"
            )
            decls_for_guard = _extract_decl_blocks(lines)
            for tt in diags["try_this"]:
                ln_idx = tt["line"] - 1
                if 0 <= ln_idx < len(lines) and tt.get("suggestions"):
                    sug = _clean_try_this_suggestion(tt["suggestions"][0])
                    if not sug:
                        continue
                    in_sig = any(
                        d["start_idx"] <= ln_idx < (d["assign_line"] if d["assign_line"] is not None else d["end_idx"] + 1)
                        for d in decls_for_guard
                    )
                    if in_sig:
                        continue
                    orig_line = lines[ln_idx]
                    indent = re.match(r"^(\s*)", orig_line).group(1)  # type: ignore[union-attr]
                    assign_decl = next((d for d in decls_for_guard if d.get("assign_line") == ln_idx), None)
                    if assign_decl is not None:
                        ac = int(assign_decl["assign_col"])
                        m_by = re.search(r":=\s*by\b", orig_line[ac:])
                        if m_by:
                            lines[ln_idx] = f"{orig_line[: ac + m_by.end()]} {sug}"
                        else:
                            continue
                    elif header_guard_re.match(orig_line):
                        m_by = re.search(r":=\s*by\b", orig_line)
                        if m_by:
                            lines[ln_idx] = f"{orig_line[:m_by.end()]} {sug}"
                        else:
                            continue
                    else:
                        lines[ln_idx] = f"{indent}{sug}"
                    cur_code = "\n".join(lines) + "\n"
                    changed = True
                    actions.append(f"try_this@L{tt['line']}: {sug}")
                    break

        # Strategy B: Localized batched tactic cascade on the first failing or sorry-bearing theorem/lemma
        if not changed:
            decls = _extract_decl_blocks(lines)
            err_lines = {e["line"] for e in diags["errors"]}
            target_decl: dict[str, Any] | None = None
            for decl in decls:
                if decl.get("kind") not in ("theorem", "lemma"):
                    continue
                has_err = any(decl["start_line"] <= el <= decl["end_line"] for el in err_lines)
                block_txt = "\n".join(lines[decl["start_idx"] : decl["end_idx"] + 1])
                has_sorry = bool(re.search(r"\bsorry\b", pf_audit.strip_comments_and_strings(block_txt)))
                if has_err or has_sorry:
                    target_decl = decl
                    break
            if target_decl is not None:
                win_pair = _find_winning_tactic_and_imports_for_decl(
                    lines,
                    target_decl,
                    host,
                    timeout=timeout,
                    lean_server_url=lean_server_url,
                    use_rag=use_rag,
                    exclude_full_name=exclude_full_name,
                    exclude_module=exclude_module,
                )
                if win_pair is not None:
                    winner, req_imps = win_pair
                    lines = _replace_decl_body(lines, target_decl, winner)
                    if req_imps:
                        lines = _splice_imports(lines, req_imps)
                    cur_code = "\n".join(lines) + "\n"
                    changed = True
                    actions.append(f"cascade@{target_decl['name']}: {winner}" + (f" (+{req_imps})" if req_imps else ""))

        history.append(
            {
                "round": rnd,
                "actions": actions,
                "error_count": len(diags["errors"]),
                "errors": [e["full_message"] for e in diags["errors"][:5]],
            }
        )
        if not changed:
            break

    # Final verification pass or Strategy C: extract remaining holes
    final_eval = _probe_and_audit(cur_code, host_dir, timeout=timeout, lean_server_url=lean_server_url)
    if final_eval["clean_ok"]:
        return {
            "ok": True,
            "repaired": True,
            "rounds": len(history),
            "host": str(host_dir),
            "code": cur_code,
            "axioms": final_eval["axioms"],
            "disallowed_axioms": final_eval["disallowed_axioms"],
            "history": history,
        }

    lines = cur_code.splitlines()
    decls = _extract_decl_blocks(lines)
    diags = final_eval["diags"]
    open_holes: list[dict[str, Any]] = []
    for decl in decls:
        decl_errs = [e for e in diags["errors"] if decl["start_line"] <= e["line"] <= decl["end_line"]]
        block_txt = "\n".join(lines[decl["start_idx"] : decl["end_idx"] + 1])
        has_sorry = bool(re.search(r"\bsorry\b", pf_audit.strip_comments_and_strings(block_txt)))
        if decl_errs or has_sorry:
            ug_msgs: list[str] = []
            for ug in diags["unsolved_goals"]:
                if isinstance(ug, dict):
                    ug_line = int(ug.get("line", 0) or 0)
                    ug_msg = str(ug.get("full_message", ug))
                else:
                    ug_msg = str(ug)
                    m_ug = re.match(r"^L(\d+):", ug_msg)
                    ug_line = int(m_ug.group(1)) if m_ug else 0
                if decl["start_line"] <= ug_line <= decl["end_line"]:
                    ug_msgs.append(ug_msg)
            hole_entry: dict[str, Any] = {
                "decl": decl["name"],
                "line": decl["start_line"],
                "has_sorry": has_sorry,
                "error": decl_errs[0]["full_message"] if decl_errs else "contains sorry",
                "unsolved_goals": ug_msgs,
            }
            if use_rag:
                sig = _extract_decl_signature(lines, decl)
                if sig:
                    hole_entry["rag_hints"] = _retrieve_rag_hints(sig, limit=3)
            open_holes.append(hole_entry)
    if not open_holes and diags["errors"]:
        open_holes = [
            {
                "decl": "<top-level>",
                "line": e["line"],
                "has_sorry": False,
                "error": e["full_message"],
                "unsolved_goals": [],
            }
            for e in diags["errors"]
        ]

    return {
        "ok": False,
        "repaired": False,
        "rounds": len(history),
        "host": str(host_dir),
        "code": cur_code,
        "open_holes": open_holes,
        "axioms": final_eval["axioms"],
        "disallowed_axioms": final_eval["disallowed_axioms"],
        "surface_ok": final_eval["surface"]["ok"],
        "history": history,
    }


def _load_source_arg(args: argparse.Namespace) -> tuple[str, Path]:
    if args.file:
        fp = Path(args.file).resolve()
        if not fp.is_file():
            raise FileNotFoundError(f"File not found: {fp}")
        return fp.read_text(encoding="utf-8"), fp.parent
    if args.code is not None:
        return args.code, Path.cwd()
    if args.stdin:
        return sys.stdin.read(), Path.cwd()
    raise ValueError("Provide a Lean file path, `--code`, or `--stdin`.")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="pf_repair.py", description="APOLLO iterative Lean 4 proof repair & hole extraction.")
    sub = parser.add_subparsers(dest="cmd", required=True)

    for cname in ("repair", "diagnose"):
        p = sub.add_parser(cname)
        p.add_argument("file", nargs="?", default=None)
        p.add_argument("--code", default=None)
        p.add_argument("--stdin", action="store_true")
        p.add_argument("--imports", default="import Mathlib")
        p.add_argument("--open", default="")
        p.add_argument("--project", default=None)
        p.add_argument("--require", action="append", default=[])
        p.add_argument("--lean-server", default=None, help="Optional warm Lean verification server URL (or PF_LEAN_SERVER_URL).")
        p.add_argument("--no-rag", action="store_true", help="Disable Formal-Papers PURE RAG proof retrieval.")
        p.add_argument("--timeout", type=int, default=120)
        p.add_argument("--json", action="store_true")
        if cname == "repair":
            p.add_argument("--max-rounds", type=int, default=5)
            p.add_argument("--out", default=None)

    args = parser.parse_args(argv)
    try:
        raw_code, cwd_hint = _load_source_arg(args)
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    if args.cmd == "diagnose":
        res = repair_lean_code(
            raw_code,
            project=args.project,
            require=args.require or None,
            max_rounds=0,
            timeout=args.timeout,
            imports=args.imports,
            open_ns=args.open,
            cwd_hint=cwd_hint,
            lean_server_url=getattr(args, "lean_server", None),
            use_rag=not bool(getattr(args, "no_rag", False)),
        )
    else:
        res = repair_lean_code(
            raw_code,
            project=args.project,
            require=args.require or None,
            max_rounds=args.max_rounds,
            timeout=args.timeout,
            imports=args.imports,
            open_ns=args.open,
            cwd_hint=cwd_hint,
            lean_server_url=getattr(args, "lean_server", None),
            use_rag=not bool(getattr(args, "no_rag", False)),
        )
        if args.out and res.get("ok"):
            out_fp = Path(args.out).resolve()
            out_fp.parent.mkdir(parents=True, exist_ok=True)
            out_fp.write_text(res["code"], encoding="utf-8")

    if args.json:
        print(json.dumps(res, indent=2, ensure_ascii=False))
    else:
        status = "REPAIRED" if res.get("ok") else "OPEN_HOLES"
        print(f"PF_REPAIR [{status}] rounds={res.get('rounds')} host={res.get('host')}")
        for hole in res.get("open_holes", []):
            print(f"  hole {hole['decl']}@L{hole['line']}: {hole['error']}")
    return 0 if res.get("ok") else 1


if __name__ == "__main__":
    raise SystemExit(main())
