#!/usr/bin/env python3
"""Ephemeral Lean 4 derivation laboratory: verify, falsify, solve, and in-context checks.

Subcommands:
- `verify`: Elaborate a snippet or file and inspect `#print axioms` + `sorryAx`.
- `falsify`: Run Plausible randomized counterexample search to fail-fast on false claims.
- `solve`: Batch-probe a goal against a curated tactic cascade (+ optional `exact?`/`apply?`)
  in a single `lake env lean` invocation so Mathlib loads only once.
- `in-context`: Copy a real target `.lean` file, insert a new declaration before its anchor,
  run surface honesty checks, and compile the whole file with `#print axioms`.
"""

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


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

NAMED_DECL_RE = pf_audit.DECL_START_RE
NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.']+)\s*$")
SECTION_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|noncomputable|meta)\s+)*section(?:\s+([A-Za-z0-9_.']+))?\s*$"
)
MUTUAL_RE = re.compile(r"^\s*mutual\s*$")
END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.']+))?\s*$")

DEFAULT_SOLVE_TACTICS: list[tuple[str, str]] = [
    ("rfl", "rfl"),
    ("decide", "decide"),
    ("norm_num", "norm_num"),
    ("omega", "omega"),
    ("positivity", "positivity"),
    ("grind", "grind"),
    ("ring", "ring"),
    ("noncomm_ring", "noncomm_ring"),
    ("module", "module"),
    ("abel", "abel"),
    ("linarith", "linarith"),
    ("nlinarith", "nlinarith"),
    ("field_simp_ring", "field_simp; ring"),
    ("field_simp_grind", "field_simp; grind"),
    ("norm_cast", "norm_cast"),
    ("simp", "simp"),
    ("aesop", "aesop"),
]


def _extract_qualified_decls(code: str) -> list[str]:
    """Extract declared theorem/lemma/def/abbrev names qualified by enclosing namespaces."""
    stripped = pf_audit.strip_comments_and_strings(code)
    stack: list[tuple[str, str]] = []  # ("ns"|"sec"|"mut", name)
    decls: list[str] = []
    for line in stripped.splitlines():
        m_ns = NAMESPACE_RE.match(line)
        if m_ns:
            for part in m_ns.group(1).split("."):
                stack.append(("ns", part))
            continue
        m_sec = SECTION_RE.match(line)
        if m_sec:
            tgt = m_sec.group(1) or ""
            for part in (tgt.split(".") if tgt else [""]):
                stack.append(("sec", part))
            continue
        if MUTUAL_RE.match(line):
            stack.append(("mut", ""))
            continue
        m_end = END_RE.match(line)
        if m_end:
            target = m_end.group(1) or ""
            if target and "." in target:
                for _ in target.split("."):
                    if stack:
                        stack.pop()
            elif stack:
                stack.pop()
            continue
        parsed_decl = pf_audit.match_decl_start(line)
        if parsed_decl:
            if re.match(r"^\s*(?:@\[[^\]]*\]\s*)*private\b", line):
                continue
            _, name, _ = parsed_decl
            if name.startswith("_root_."):
                decls.append(name[len("_root_.") :])
            else:
                ns_parts = [nm for kind, nm in stack if kind == "ns" and nm]
                qual = ".".join([*ns_parts, name]) if ns_parts and not name.startswith("«") else name
                decls.append(qual)
    return decls


def _parse_axioms_from_infos(infos: list[dict[str, Any]]) -> dict[str, set[str]]:
    out: dict[str, set[str]] = {}
    for info in infos:
        msg = info["full_message"]
        m1 = re.search(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", msg)
        if m1:
            decl = m1.group(1)
            axs = {x.strip() for x in m1.group(2).split(",") if x.strip()}
            out[decl] = axs
        elif "does not depend on any axioms" in msg:
            m2 = re.search(r"'([^']+)'\s+does not depend on any axioms", msg)
            if m2:
                out[m2.group(1)] = set()
    return out


def _prepare_snippet_code(raw_code: str, imports: str, open_ns: str) -> str:
    head = pf_audit.strip_comments_and_strings(raw_code).lstrip()
    if not imports.strip() or re.match(r"^(?:prelude\b|module\b|(?:public\s+|meta\s+)?import\b)", head):
        return raw_code
    header = [imports.strip()]
    if open_ns.strip():
        header.append(f"open {open_ns.strip()}")
    header.append("")
    return "\n".join(header) + raw_code


def _format_sig_for_example(sig: str) -> str:
    s = sig.strip()
    if s.startswith(("(", "{", "[", ":")):
        return f"example {s}"
    return f"example : {s}"


def cmd_verify(args: argparse.Namespace) -> int:
    if args.file:
        fp = Path(args.file).resolve()
        if not fp.is_file():
            print(f"ERROR: File not found: {fp}", file=sys.stderr)
            return 1
        raw_code = fp.read_text(encoding="utf-8")
        cwd_hint = fp.parent
    elif args.code is not None:
        raw_code = args.code
        cwd_hint = Path.cwd()
    elif args.stdin:
        raw_code = sys.stdin.read()
        cwd_hint = Path.cwd()
    else:
        print("ERROR: Provide a Lean file path, `--code`, or `--stdin`.", file=sys.stderr)
        return 2

    try:
        host = pf_env.select_host(project=args.project, cwd=cwd_hint, require=getattr(args, "require", None) or None)
    except RuntimeError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    full_code = _prepare_snippet_code(raw_code, args.imports, args.open)
    surf = pf_audit.audit_surface_text(full_code, filename=args.file or "<snippet>", allow_sorry=True)
    decls = _extract_qualified_decls(full_code) if not args.no_check_axioms else []
    if not surf["ok"]:
        payload = {
            "ok": False,
            "status": "SURFACE_REJECTED",
            "host": host["path"],
            "elapsed_s": 0.0,
            "declarations": decls,
            "axioms": {},
            "missing_axioms": [],
            "disallowed_axioms": {},
            "surface_audit": surf,
            "errors": [f"surface rejection: {surf}"],
            "warnings": [],
            "try_this": [],
            "unsolved_goals": [],
        }
        if args.json:
            print(json.dumps(payload, indent=2, ensure_ascii=False))
        else:
            print(f"STATUS: SURFACE_REJECTED (host={host['path']})")
            for h in surf.get("forbidden_hits", []):
                print(f"  L{h['line']}: forbidden token `{h['token']}`")
        return 1

    if decls:
        closing = pf_audit._unclosed_scope_ends(pf_audit.strip_comments_and_strings(full_code))
        close_txt = ("\n" + "\n".join(closing)) if closing else ""
        full_code = full_code.rstrip() + close_txt + "\n\n" + "\n".join(f"#print axioms {d}" for d in decls) + "\n"

    res = pf_env.run_lean_probe(
        full_code,
        Path(host["path"]),
        timeout=args.timeout,
        lean_server_url=getattr(args, "lean_server", None),
    )
    diags = res["diagnostics"]
    axioms_map = _parse_axioms_from_infos(diags["infos"])

    bad_axioms: dict[str, list[str]] = {}
    uses_sorry_ax = False
    for d, axs in axioms_map.items():
        extra = sorted(axs - ALLOWED_AXIOMS)
        if extra:
            bad_axioms[d] = extra
        if "sorryAx" in axs:
            uses_sorry_ax = True

    missing_axioms: list[str] = []
    if not args.no_check_axioms and decls:
        missing_axioms = [
            d
            for d in decls
            if d not in axioms_map and all(not k.endswith("." + d) for k in axioms_map)
        ]

    if res["status"] == "SURFACE_REJECTED":
        status = "SURFACE_REJECTED"
    elif res["status"] == "TIMEOUT":
        status = "TIMEOUT"
    elif res["status"] == "BUILD_LOCK_BUSY":
        status = "BUILD_LOCK_BUSY"
    elif not res["ok"]:
        status = "FAIL"
    elif diags["has_sorry_warning"] or uses_sorry_ax:
        status = "SORRY_PASS"
    elif bad_axioms:
        status = "AXIOM_VIOLATION"
    elif missing_axioms:
        status = "MISSING_AXIOMS"
    else:
        status = "PASS"

    payload = {
        "ok": status == "PASS",
        "status": status,
        "host": host["path"],
        "elapsed_s": res["elapsed_s"],
        "declarations": decls,
        "axioms": {k: sorted(v) for k, v in axioms_map.items()},
        "missing_axioms": missing_axioms,
        "disallowed_axioms": bad_axioms,
        "errors": [d["full_message"] for d in diags["errors"]],
        "warnings": [d["full_message"] for d in diags["warnings"]],
        "try_this": diags["try_this"],
        "unsolved_goals": diags["unsolved_goals"],
    }

    if args.json:
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        print(f"STATUS: {status} ({res['elapsed_s']}s, host={host['path']})")
        if axioms_map:
            for d, axs in axioms_map.items():
                print(f"  axioms[{d}] = {sorted(axs)}")
        if missing_axioms:
            print(f"  MISSING_AXIOMS: {', '.join(missing_axioms)}")
        for err in payload["errors"]:
            print(f"  ERROR: {err}")
        for tt in payload["try_this"]:
            print(f"  Try this (L{tt['line']}): {'; '.join(tt['suggestions'])}")
    if status == "PASS":
        return 0
    if status == "SORRY_PASS" and getattr(args, "allow_sorry", False):
        return 0
    return 1


def cmd_falsify(args: argparse.Namespace) -> int:
    try:
        host = pf_env.select_host(project=args.project, cwd=Path.cwd())
    except RuntimeError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    if args.file:
        fp = Path(args.file).resolve()
        if not fp.is_file():
            print(f"ERROR: File not found: {fp}", file=sys.stderr)
            return 1
        code = fp.read_text(encoding="utf-8")
    elif args.sig:
        ex_head = _format_sig_for_example(args.sig)
        lines = [args.imports.strip()]
        if "Plausible" not in args.imports and "import Mathlib" not in args.imports:
            lines.append("import Mathlib")
        if args.open.strip():
            lines.append(f"open {args.open.strip()}")
        if args.setup.strip():
            lines.append(args.setup.strip())
        lines.append("")
        lines.append(f"{ex_head} := by")
        lines.append(f"  plausible (config := {{ numInst := {args.num_inst}, maxSize := {args.max_size} }})")
        code = "\n".join(lines) + "\n"
    else:
        print("ERROR: Provide `--sig` or `--file`.", file=sys.stderr)
        return 2

    res = pf_env.run_lean_probe(code, Path(host["path"]), timeout=args.timeout)
    diags = res["diagnostics"]
    combined = "\n".join(
        [r["full_message"] for r in diags["records"]] + diags.get("plain_lines", [])
    )

    counterexample_lines: list[str] = []
    status = "ERROR"
    advice = ""

    if "Found a counter-example!" in combined or "Found problems!" in combined:
        status = "COUNTEREXAMPLE"
        capture = False
        for line in combined.splitlines():
            if "Found a counter-example!" in line or "Found problems!" in line:
                capture = True
                continue
            if capture:
                if line.strip().startswith("-------------------"):
                    break
                if line.strip():
                    counterexample_lines.append(line.rstrip())
        advice = "Conjecture FALSIFIED! Inspect the counterexample above to tighten hypotheses or emit a strict no-go theorem."
    elif "Failed to create a `testable` instance" in combined:
        status = "UNTESTABLE"
        advice = (
            "Plausible could not synthesize `Testable` (commonly due to `ℝ`, `ℂ`, abstract `Type*`, "
            "or undecidable quantifiers). Re-run specializing `ℝ → ℚ` / `ℤ` and abstract spaces to `Fin 2` / `Fin 3`."
        )
    elif "Gave up" in combined:
        status = "GAVE_UP"
        advice = "Too many sampled inputs failed the hypotheses (`Gave up`). Increase `--num-inst`, weaken guards, or sample constructively."
    elif "Success" in combined or (res["ok"] and diags["has_sorry_warning"]):
        status = "SURVIVED"
        advice = f"Survived {args.num_inst} randomized Plausible instances without counterexample (sanity check ONLY — NOT a formal proof)."
    elif res["status"] == "TIMEOUT":
        status = "TIMEOUT"

    payload = {
        "ok": status in ("SURVIVED", "COUNTEREXAMPLE"),
        "status": status,
        "host": host["path"],
        "elapsed_s": res["elapsed_s"],
        "counterexample": counterexample_lines,
        "advice": advice,
        "errors": [d["full_message"] for d in diags["errors"]],
        "warnings": [d["full_message"] for d in diags["warnings"]],
    }

    if args.json:
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        print(f"FALSIFY STATUS: {status} ({res['elapsed_s']}s)")
        if counterexample_lines:
            print("Counterexample:")
            for ln in counterexample_lines:
                print(f"  {ln}")
        elif payload["errors"] and status not in ("COUNTEREXAMPLE",):
            for err in payload["errors"]:
                print(f"  {err}")
        if advice:
            print(f"Guidance: {advice}")

    if status == "COUNTEREXAMPLE":
        return 0
    if status == "SURVIVED":
        return 0
    return 1


def cmd_solve(args: argparse.Namespace) -> int:
    try:
        host = pf_env.select_host(project=args.project, cwd=Path.cwd(), require=getattr(args, "require", None) or None)
    except RuntimeError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    tactics = list(DEFAULT_SOLVE_TACTICS)
    if args.with_grind_trace:
        tactics.append(("grind?", "grind?"))
    if args.with_exact_search:
        tactics.extend([("exact?", "exact?"), ("apply?", "apply?"), ("simp?", "simp?")])
    if args.extra_tactics:
        for t in args.extra_tactics:
            tactics.append((t, t))

    ex_head = _format_sig_for_example(args.sig)
    lines = [args.imports.strip()]
    if args.open.strip():
        lines.append(f"open {args.open.strip()}")
    if args.setup.strip():
        lines.append(args.setup.strip())
    lines.append("")

    spans: list[dict[str, Any]] = []
    for label, tac in tactics:
        start_line = len(lines) + 1
        lines.append(f"{ex_head} := by")
        lines.append(f"  {tac}")
        end_line = len(lines)
        lines.append("")
        spans.append({"label": label, "tactic": tac, "start": start_line, "end": end_line})

    code = "\n".join(lines) + "\n"
    res = pf_env.run_lean_probe(
        code,
        Path(host["path"]),
        timeout=args.timeout,
        lean_server_url=getattr(args, "lean_server", None),
    )
    diags = res["diagnostics"]

    winners: list[dict[str, Any]] = []
    suggestions: list[dict[str, Any]] = []
    failures: list[dict[str, Any]] = []

    for sp in spans:
        block_errs = [e for e in diags["errors"] if sp["start"] <= e["line"] <= sp["end"]]
        block_infos = [i for i in diags["infos"] if sp["start"] <= i["line"] <= sp["end"]]
        block_warns = [w for w in diags["warnings"] if sp["start"] <= w["line"] <= sp["end"]]
        try_this_msgs = [
            tt for tt in diags["try_this"] if sp["start"] <= tt["line"] <= sp["end"]
        ]
        if not block_errs:
            if sp["label"].endswith("?"):
                for tt in try_this_msgs:
                    suggestions.append({"tactic": sp["tactic"], "suggestions": tt["suggestions"]})
                if not try_this_msgs:
                    winners.append({"label": sp["label"], "tactic": sp["tactic"]})
            else:
                winners.append({"label": sp["label"], "tactic": sp["tactic"]})
        else:
            msg = block_errs[0]["message"] if block_errs else "failed"
            failures.append({"label": sp["label"], "tactic": sp["tactic"], "error": msg})
            # Check if `apply?` / `exact?` printed Try this before warning/error
            for tt in try_this_msgs:
                suggestions.append({"tactic": sp["tactic"], "suggestions": tt["suggestions"]})
            _ = block_infos, block_warns

    payload = {
        "ok": bool(winners or suggestions),
        "host": host["path"],
        "elapsed_s": res["elapsed_s"],
        "winners": winners,
        "suggestions": suggestions,
        "failures_count": len(failures),
        "sample_error": failures[0]["error"] if failures and not winners else "",
    }

    if args.json:
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        print(f"SOLVE PROBE ({res['elapsed_s']}s, {len(tactics)} tactics batched):")
        if winners:
            print("WINNING TACTICS:")
            for w in winners:
                print(f"  + {w['tactic']}")
        if suggestions:
            print("SUGGESTIONS:")
            for s in suggestions:
                print(f"  * [{s['tactic']}] -> {' | '.join(s['suggestions'])}")
        if not winners and not suggestions:
            print("No single-tactic solution found.")
            if payload["sample_error"]:
                print(f"Sample diagnostic: {payload['sample_error']}")
    return 0 if (winners or suggestions) else 1


def cmd_in_context(args: argparse.Namespace) -> int:
    target = Path(args.target_file).resolve()
    if not target.is_file():
        print(f"ERROR: Target file not found: {target}", file=sys.stderr)
        return 1

    if args.snippet_file:
        snip_path = Path(args.snippet_file).resolve()
        if not snip_path.is_file():
            print(f"ERROR: Snippet file not found: {snip_path}", file=sys.stderr)
            return 1
        snippet = snip_path.read_text(encoding="utf-8")
    elif args.snippet is not None:
        snippet = args.snippet
    else:
        print("ERROR: Provide `--snippet-file` or `--snippet`.", file=sys.stderr)
        return 2

    surf = pf_audit.audit_surface_text(snippet, filename="<snippet>", allow_sorry=False)
    content = target.read_text(encoding="utf-8")

    if args.anchor:
        idx = content.rfind(args.anchor)
        if idx < 0:
            print(f"ERROR: Anchor not found in {target}: {args.anchor!r}", file=sys.stderr)
            return 1
    else:
        # Default to last `end ...` line if present, else EOF.
        m_last = None
        for m in re.finditer(r"^end\b.*$", content, flags=re.MULTILINE):
            m_last = m
        idx = m_last.start() if m_last else len(content)

    injected = (
        content[:idx].rstrip()
        + "\n\n"
        + snippet.rstrip()
        + f"\n\n#print axioms {args.decl}\n\n"
        + content[idx:]
    )

    try:
        host = pf_env.select_host(project=args.project, cwd=target.parent)
    except RuntimeError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    res = pf_env.run_lean_probe(injected, Path(host["path"]), timeout=args.timeout)
    diags = res["diagnostics"]
    axioms_map = _parse_axioms_from_infos(diags["infos"])

    decl_axioms = set()
    matched_decl_key = ""
    for k, v in axioms_map.items():
        if k == args.decl or k.endswith("." + args.decl):
            decl_axioms = v
            matched_decl_key = k
            break

    bad_axioms = sorted(decl_axioms - ALLOWED_AXIOMS)
    ax_ok = bool(matched_decl_key or any("does not depend on any axioms" in i["full_message"] for i in diags["infos"])) and not bad_axioms
    if not axioms_map and res["ok"]:
        ax_ok = False

    passed = res["ok"] and ax_ok and surf["ok"] and not diags["has_sorry_warning"]
    payload = {
        "ok": passed,
        "status": "PASS" if passed else "FAIL",
        "target_file": str(target),
        "decl": args.decl,
        "resolved_decl": matched_decl_key,
        "host": host["path"],
        "elapsed_s": res["elapsed_s"],
        "axioms": sorted(decl_axioms),
        "disallowed_axioms": bad_axioms,
        "surface_audit": surf,
        "errors": [d["full_message"] for d in diags["errors"]],
    }

    if args.json:
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        print(f"IN-CONTEXT [{payload['status']}] {args.decl} in {target.name} ({res['elapsed_s']}s)")
        print(f"  axioms: {sorted(decl_axioms)}")
        print(
            f"  surface: forbidden={len(surf['forbidden_hits'])}, "
            f"tautologies={len(surf['tautological_hypotheses'])}, "
            f"suspicious_hyps={len(surf['suspicious_hypotheses'])}"
        )
        for err in payload["errors"]:
            print(f"  ERROR: {err}")
    return 0 if passed else 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="pf_probe.py",
        description="Lean 4 ephemeral verification, Plausible falsification, batched tactic solving, and in-context checks.",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_ver = sub.add_parser("verify", help="Verify a Lean file or inline snippet and inspect `#print axioms`.")
    p_ver.add_argument("file", nargs="?", default=None, help="Optional Lean file path.")
    p_ver.add_argument("--code", default=None, help="Inline Lean code.")
    p_ver.add_argument("--stdin", action="store_true", help="Read Lean code from stdin.")
    p_ver.add_argument("--imports", default="import Mathlib", help="Imports prepended for inline/stdin code.")
    p_ver.add_argument("--open", default="", help="Optional `open ...` namespaces.")
    p_ver.add_argument("--no-check-axioms", action="store_true", help="Skip automatic `#print axioms`.")
    p_ver.add_argument("--allow-sorry", action="store_true", help="Return exit code 0 on SORRY_PASS.")
    p_ver.add_argument("--project", default=None, help="Explicit prebuilt Lean host project.")
    p_ver.add_argument("--require", action="append", default=[], help="Required host capability (e.g. leancert, hammer, smt).")
    p_ver.add_argument("--lean-server", default=None, help="Optional warm Lean verification server URL (or PF_LEAN_SERVER_URL).")
    p_ver.add_argument("--timeout", type=int, default=120)
    p_ver.add_argument("--json", action="store_true")

    p_fal = sub.add_parser("falsify", help="Search for counterexamples via Plausible property testing.")
    p_fal.add_argument("--sig", default=None, help="Goal signature, e.g. `(a b : ℚ) (ha : 0 < a) : a < a * b`.")
    p_fal.add_argument("--file", default=None, help="Complete Lean file running `plausible`.")
    p_fal.add_argument("--imports", default="import Mathlib")
    p_fal.add_argument("--open", default="")
    p_fal.add_argument("--setup", default="", help="Optional definitions placed before the `example`.")
    p_fal.add_argument("--num-inst", type=int, default=200)
    p_fal.add_argument("--max-size", type=int, default=100)
    p_fal.add_argument("--project", default=None)
    p_fal.add_argument("--timeout", type=int, default=120)
    p_fal.add_argument("--json", action="store_true")

    p_sol = sub.add_parser("solve", help="Batch-test a goal against a tactic cascade in one Lean run.")
    p_sol.add_argument("--sig", required=True, help="Goal signature, e.g. `(x : ℝ) : (x + 1)^2 = x^2 + 2*x + 1`.")
    p_sol.add_argument("--imports", default="import Mathlib")
    p_sol.add_argument("--open", default="")
    p_sol.add_argument("--setup", default="")
    p_sol.add_argument("--with-exact-search", action="store_true", help="Also run `exact?`, `apply?`, `simp?`.")
    p_sol.add_argument("--with-grind-trace", action="store_true", help="Also run `grind?` to capture trace suggestions.")
    p_sol.add_argument("--extra-tactics", nargs="*", default=[], help="Additional tactics to test in the same batch.")
    p_sol.add_argument("--project", default=None)
    p_sol.add_argument("--require", action="append", default=[], help="Required host capability (e.g. leancert, hammer, smt).")
    p_sol.add_argument("--lean-server", default=None, help="Optional warm Lean verification server URL (or PF_LEAN_SERVER_URL).")
    p_sol.add_argument("--timeout", type=int, default=120)
    p_sol.add_argument("--json", action="store_true")

    p_ctx = sub.add_parser("in-context", help="Compile a snippet inside a copy of a real target `.lean` file.")
    p_ctx.add_argument("--target-file", required=True)
    p_ctx.add_argument("--snippet-file", default=None)
    p_ctx.add_argument("--snippet", default=None)
    p_ctx.add_argument("--decl", required=True, help="New declaration name to `#print axioms` check.")
    p_ctx.add_argument("--anchor", default=None, help="Insert before last occurrence of this string (defaults to last `end`).")
    p_ctx.add_argument("--project", default=None)
    p_ctx.add_argument("--timeout", type=int, default=240)
    p_ctx.add_argument("--json", action="store_true")

    args = parser.parse_args(argv)
    if args.cmd == "verify":
        return cmd_verify(args)
    if args.cmd == "falsify":
        return cmd_falsify(args)
    if args.cmd == "solve":
        return cmd_solve(args)
    if args.cmd == "in-context":
        return cmd_in_context(args)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
