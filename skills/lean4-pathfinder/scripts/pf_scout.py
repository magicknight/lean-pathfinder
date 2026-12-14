#!/usr/bin/env python3
"""Lean 4 Library & API Scout for Mathlib, Physlib, and local project sources.

Provides fast `HAS` vs `LACKS` inventory before attempting a mathematical route:
- `search`: fast ripgrep search across Mathlib/Physlib/project sources, returning
  exact Lean `import ...` module paths and declaration signatures.
- `check`: batched `#check` elaboration in a single `lake env lean` call to verify
  which candidate Mathlib/Physlib constant names actually exist and inspect types.
- `online`: opt-in `#loogle` / `#leansearch` query via `LeanSearchClient`.
"""

from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import pf_env  # noqa: E402
try:
    import pf_fp_index  # noqa: E402
except Exception:  # pragma: no cover
    pf_fp_index = None  # type: ignore[assignment]


DECL_LINE_RE = re.compile(
    r"^\s*(?:(?:@\[[^\]]+\]\s*|noncomputable|private|protected|partial|unsafe|meta|scoped|local)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+[A-Za-z_«]"
)


def _resolve_scope_roots(host: dict[str, Any], scope: str) -> list[tuple[str, Path, Path]]:
    """Return list of (scope_name, scan_root, import_base_root) tuples."""
    host_dir = Path(host["path"])
    pkgs = {k: Path(v) for k, v in host.get("packages", {}).items()}
    roots: list[tuple[str, Path, Path]] = []

    if scope in ("all", "mathlib"):
        m_pkg = pkgs.get("mathlib", host_dir / ".lake" / "packages" / "mathlib")
        m_src = m_pkg / "Mathlib"
        if m_src.is_dir():
            roots.append(("mathlib", m_src, m_pkg))

    if scope in ("all", "physlib"):
        p_pkg = pkgs.get("physlib")
        if p_pkg and p_pkg.is_dir():
            for sub in ("Physlib", "QuantumInfo"):
                s = p_pkg / sub
                if s.is_dir():
                    roots.append(("physlib", s, p_pkg))

    if scope in ("all", "paperlib"):
        pl_pkg = pkgs.get("formalpapers") or pkgs.get("paperlib") or pkgs.get("formal-papers")
        if pl_pkg and (pl_pkg / "PaperLib").is_dir():
            roots.append(("paperlib", pl_pkg / "PaperLib", pl_pkg))
        elif (host_dir / "PaperLib").is_dir():
            roots.append(("paperlib", host_dir / "PaperLib", host_dir))

    if scope in ("all", "tauceti"):
        tc_pkg = pkgs.get("tauceti")
        if tc_pkg and (tc_pkg / "TauCeti").is_dir():
            roots.append(("tauceti", tc_pkg / "TauCeti", tc_pkg))

    if scope in ("all", "cslib"):
        cs_pkg = pkgs.get("cslib")
        if cs_pkg and (cs_pkg / "Cslib").is_dir():
            roots.append(("cslib", cs_pkg / "Cslib", cs_pkg))

    if scope in ("all", "cslib_frontier"):
        cf_pkg = pkgs.get("«cslib-frontier»") or pkgs.get("cslib-frontier")
        if cf_pkg and (cf_pkg / "CslibFrontier").is_dir():
            roots.append(("cslib_frontier", cf_pkg / "CslibFrontier", cf_pkg))

    if scope in ("all", "oai") and (host_dir / "OAI").is_dir():
        roots.append(("oai", host_dir / "OAI", host_dir))

    if scope in ("all", "project"):
        skip = {".lake", ".git", "scripts", "audit", "automation", "node_modules", "__pycache__"}
        try:
            children = sorted(host_dir.iterdir())
        except OSError:
            children = []
        for child in children:
            if child.name in skip or child.name.startswith("."):
                continue
            try:
                if child.is_dir() and any(child.rglob("*.lean")):
                    roots.append(("project", child, host_dir))
                elif child.is_file() and child.suffix == ".lean" and child.name != "lakefile.lean":
                    roots.append(("project", child, host_dir))
            except OSError:
                continue

    return roots


def _file_to_module(file_path: Path, import_base: Path) -> str:
    try:
        rel = file_path.resolve().relative_to(import_base.resolve())
    except ValueError:
        return str(file_path)
    return ".".join(rel.with_suffix("").parts)


def cmd_search(args: argparse.Namespace) -> int:
    decls_only = not args.full_text
    try:
        pattern_re = re.compile(args.pattern, re.IGNORECASE if args.ignore_case else 0)
    except re.error as exc:
        msg = f"Invalid regex pattern {args.pattern!r}: {exc}"
        if args.json:
            print(json.dumps({"ok": False, "error": msg}, indent=2))
        else:
            print(f"ERROR: {msg}", file=sys.stderr)
        return 2

    fp_db = pf_env.get_formal_papers_paths()["index_db"]
    use_index = (
        pf_fp_index is not None
        and fp_db.is_file()
        and not getattr(args, "no_index", False)
        and not args.full_text
        and not args.path_glob
        and args.scope != "project"
    )

    host: dict[str, Any] | None = None
    try:
        host = pf_env.select_host(project=args.project, cwd=Path.cwd())
    except RuntimeError as exc:
        if not use_index:
            if args.json:
                print(json.dumps({"ok": False, "error": str(exc)}, indent=2))
            else:
                print(f"ERROR: {exc}", file=sys.stderr)
            return 1
    if use_index:
        scope_to_layers = {
            "all": None,
            "mathlib": ["Mathlib"],
            "physlib": ["Physlib"],
            "paperlib": ["PaperLib"],
            "tauceti": ["TauCeti"],
            "cslib": ["Cslib"],
            "cslib_frontier": ["CslibFrontier"],
            "papers": ["Paper"],
            "oai": ["OAI"],
        }
        res_idx = pf_fp_index.search_decls(
            args.pattern,
            layers=scope_to_layers.get(args.scope),
            kind=getattr(args, "kind", None),
            purity=getattr(args, "purity", "pure"),
            topic=getattr(args, "topic", None),
            arxiv_cat=getattr(args, "arxiv_cat", None),
            limit=args.limit,
            db_path=fp_db,
        )
        matches = [
            {
                "scope": m["layer"].lower(),
                "module": m["module"],
                "file": m["file"],
                "line": m["line"],
                "text": f"{m['kind']} {m['full_name']} {m['signature']}".strip(),
                "purity": m["purity"],
                "kind": m["kind"],
                "full_name": m["full_name"],
                "topic_l1": m["topic_l1"],
                "topic_l2": m["topic_l2"],
                "paper_id": m["paper_id"],
                "arxiv_cats": m["arxiv_cats"],
            }
            for m in res_idx.get("matches", [])
        ]
        # Merge local project declarations if scope == "all" and space remains
        if args.scope == "all" and host is not None and len(matches) < args.limit:
            proj_roots = _resolve_scope_roots(host, "project")
            for scope_name, scan_root, import_base in proj_roots:
                lean_files = [scan_root] if scan_root.is_file() else sorted(scan_root.rglob("*.lean"))
                for lf in lean_files:
                    try:
                        lines = lf.read_text(encoding="utf-8", errors="replace").splitlines()
                    except OSError:
                        continue
                    for idx, line in enumerate(lines, start=1):
                        if DECL_LINE_RE.match(line) and pattern_re.search(line):
                            matches.append(
                                {
                                    "scope": scope_name,
                                    "module": _file_to_module(lf, import_base),
                                    "file": str(lf),
                                    "line": idx,
                                    "text": line.strip(),
                                    "purity": "LOCAL",
                                }
                            )
                            if len(matches) >= args.limit:
                                break
                    if len(matches) >= args.limit:
                        break
        if args.json:
            print(
                json.dumps(
                    {
                        "ok": True,
                        "host": host["path"] if host is not None else None,
                        "scope": args.scope,
                        "pattern": args.pattern,
                        "decls_only": decls_only,
                        "index_used": True,
                        "elapsed_ms": res_idx.get("elapsed_ms"),
                        "purity": getattr(args, "purity", "pure"),
                        "count": len(matches),
                        "matches": matches,
                    },
                    indent=2,
                    ensure_ascii=False,
                )
            )
        else:
            host_label = host["path"] if host is not None else f"sqlite:{fp_db}"
            print(
                f"Host: {host_label} | scope={args.scope} | purity={getattr(args, 'purity', 'pure')} "
                f"| hits={len(matches)} ({res_idx.get('elapsed_ms')}ms)"
            )
            for m in matches:
                pur = m.get("purity", "PURE")
                print(f"[{m['scope']}|{pur}] import {m['module']}  ({Path(m['file']).name}:{m['line']})")
                print(f"  {m['text'][:200]}")
        return 0

    roots = _resolve_scope_roots(host, args.scope)
    if not roots:
        if args.json:
            print(json.dumps({"ok": True, "host": host["path"], "matches": []}, indent=2))
        else:
            print(f"No source roots found for scope={args.scope} in {host['path']}")
        return 0

    rg_bin = shutil.which("rg")
    matches = []

    search_timeout = max(5, int(getattr(args, "timeout", 30)))

    for scope_name, scan_root, import_base in roots:
        if len(matches) >= args.limit:
            break
        remaining = max(1, args.limit - len(matches))
        if rg_bin:
            cmd = [rg_bin, "--line-number", "--no-heading", "--with-filename", "-g", "*.lean"]
            if args.ignore_case:
                cmd.append("-i")
            if args.path_glob:
                cmd.extend(["-g", args.path_glob])
            if decls_only:
                # Filter at rg level for declaration lines containing the pattern,
                # falling back to python check if regex uses anchors.
                cmd.extend(["-e", args.pattern, str(scan_root)])
            else:
                cmd.extend(["-e", args.pattern, str(scan_root)])
            try:
                proc = subprocess.run(cmd, capture_output=True, text=True, timeout=search_timeout)
            except subprocess.TimeoutExpired:
                if args.json:
                    print(json.dumps({"ok": False, "error": f"ripgrep search timed out after {search_timeout}s"}, indent=2))
                else:
                    print(f"ERROR: ripgrep search timed out after {search_timeout}s", file=sys.stderr)
                return 1
            if proc.returncode not in (0, 1):
                err_msg = (proc.stderr or "").strip() or f"ripgrep failed with exit code {proc.returncode}"
                if args.json:
                    print(json.dumps({"ok": False, "error": err_msg}, indent=2))
                else:
                    print(f"ERROR: {err_msg}", file=sys.stderr)
                return 2
            for raw_line in proc.stdout.splitlines():
                parts = raw_line.split(":", 2)
                if len(parts) < 3:
                    continue
                fpath_s, lno_s, text = parts
                if decls_only and not DECL_LINE_RE.match(text):
                    continue
                fpath = Path(fpath_s)
                matches.append(
                    {
                        "scope": scope_name,
                        "module": _file_to_module(fpath, import_base),
                        "file": str(fpath),
                        "line": int(lno_s),
                        "text": text.strip(),
                    }
                )
                if len(matches) >= args.limit:
                    break
        else:
            # Pure-Python fallback when rg is unavailable
            lean_files = [scan_root] if scan_root.is_file() else sorted(scan_root.rglob("*.lean"))
            for lf in lean_files:
                if args.path_glob and not lf.match(args.path_glob):
                    continue
                try:
                    lines = lf.read_text(encoding="utf-8", errors="replace").splitlines()
                except OSError:
                    continue
                for idx, line in enumerate(lines, start=1):
                    if decls_only and not DECL_LINE_RE.match(line):
                        continue
                    if pattern_re.search(line):
                        matches.append(
                            {
                                "scope": scope_name,
                                "module": _file_to_module(lf, import_base),
                                "file": str(lf),
                                "line": idx,
                                "text": line.strip(),
                            }
                        )
                        if len(matches) >= args.limit:
                            break
                if len(matches) >= args.limit:
                    break

    if args.json:
        print(
            json.dumps(
                {
                    "ok": True,
                    "host": host["path"],
                    "scope": args.scope,
                    "pattern": args.pattern,
                    "decls_only": decls_only,
                    "count": len(matches),
                    "matches": matches,
                },
                indent=2,
                ensure_ascii=False,
            )
        )
    else:
        print(f"Host: {host['path']} | scope={args.scope} | hits={len(matches)}")
        for m in matches:
            print(f"[{m['scope']}] import {m['module']}  ({Path(m['file']).name}:{m['line']})")
            print(f"  {m['text']}")
    return 0


def cmd_check(args: argparse.Namespace) -> int:
    try:
        req = pf_env.infer_requirements_from_source(args.imports) if args.project is None else None
        host = pf_env.select_host(project=args.project, cwd=Path.cwd(), require=req or None)
    except RuntimeError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    lines: list[str] = [args.imports.strip()]
    if args.open:
        lines.append(f"open {args.open.strip()}")
    lines.append("")

    line_map: dict[int, str] = {}
    for name in args.names:
        line_no = len(lines) + 1
        lines.append(f"#check {name}")
        line_map[line_no] = name

    code = "\n".join(lines) + "\n"
    res = pf_env.run_lean_probe(code, Path(host["path"]), timeout=args.timeout)
    diags = res["diagnostics"]

    info_by_line = {d["line"]: d["full_message"] for d in diags["infos"]}
    err_by_line = {d["line"]: d["full_message"] for d in diags["errors"]}

    resolved: list[dict[str, str]] = []
    missing: list[dict[str, str]] = []
    for lno, name in line_map.items():
        if lno in info_by_line and lno not in err_by_line:
            resolved.append({"name": name, "type": info_by_line[lno]})
        else:
            missing.append({"name": name, "error": err_by_line.get(lno, "unknown check failure")})

    payload = {
        "ok": True,
        "host": host["path"],
        "elapsed_s": res["elapsed_s"],
        "resolved": resolved,
        "missing": missing,
    }
    if args.json:
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        print(f"Checked {len(args.names)} symbol(s) in {res['elapsed_s']}s against {host['path']}:")
        print(f"HAS ({len(resolved)}):")
        for item in resolved:
            print(f"  + {item['type']}")
        print(f"MISSING ({len(missing)}):")
        for item in missing:
            first_line = item["error"].splitlines()[0] if item["error"] else ""
            print(f"  - {item['name']}: {first_line}")
    return 0


def cmd_online(args: argparse.Namespace) -> int:
    try:
        host = pf_env.select_host(project=args.project, cwd=Path.cwd())
    except RuntimeError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    if not host.get("has_leansearch"):
        msg = f"Host '{host['path']}' does not have prebuilt `LeanSearchClient`."
        if args.json:
            print(json.dumps({"ok": False, "error": msg}, indent=2))
        else:
            print(f"ERROR: {msg}", file=sys.stderr)
        return 1

    if not args.loogle and not args.leansearch:
        print("ERROR: Provide `--loogle QUERY` or `--leansearch QUERY`.", file=sys.stderr)
        return 2

    lines = ["import Mathlib"]
    if args.loogle:
        lines.append("import LeanSearchClient.LoogleSyntax")
    if args.leansearch:
        lines.append("import LeanSearchClient.Syntax")
    lines.append("")
    if args.loogle:
        lines.append(f"#loogle {args.loogle}")
    if args.leansearch:
        q = args.leansearch.strip()
        if not q.endswith((".", "?")):
            q += "."
        q_esc = q.replace('"', '\\"')
        lines.append(f'#leansearch "{q_esc}"')

    res = pf_env.run_lean_probe("\n".join(lines) + "\n", Path(host["path"]), timeout=args.timeout)
    payload = {
        "ok": res["ok"],
        "host": host["path"],
        "elapsed_s": res["elapsed_s"],
        "infos": [d["full_message"] for d in res["diagnostics"]["infos"]],
        "warnings": [d["full_message"] for d in res["diagnostics"]["warnings"]],
        "errors": [d["full_message"] for d in res["diagnostics"]["errors"]],
    }
    if args.json:
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        for msg in payload["infos"]:
            print(msg)
        for msg in payload["errors"]:
            print(f"ERROR: {msg}", file=sys.stderr)
    return 0 if res["ok"] else 1


def _require_fp_index() -> Any:
    if pf_fp_index is None:
        raise RuntimeError("pf_fp_index module could not be loaded.")
    db_path = pf_env.get_formal_papers_paths()["index_db"]
    if not db_path.is_file():
        raise FileNotFoundError(
            f"Unified Formal Papers SQLite index not found at {db_path}. Run `pf_fp_index.py build` first."
        )
    return db_path


def cmd_papers(args: argparse.Namespace) -> int:
    try:
        db_path = _require_fp_index()
        res = pf_fp_index.search_papers(
            args.query,
            arxiv_cat=args.arxiv_cat,
            year_min=args.year_min,
            purity=args.purity,
            with_notes=bool(args.with_notes),
            only_divergences=bool(args.only_divergences),
            limit=args.limit,
            db_path=db_path,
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
        print(f"Found {res['count']} paper(s) in {res['elapsed_ms']}ms [purity={args.purity}]:")
        for p in res["papers"]:
            print(f"  [{p['purity']}] {p['paper_id']} ({p['year']}, {','.join(p['arxiv_cats'])}) - {p['title']}")
    return 0


def cmd_proofs(args: argparse.Namespace) -> int:
    try:
        db_path = _require_fp_index()
        res = pf_fp_index.search_proofs(
            args.goal,
            layers=args.layer,
            arxiv_cat=args.arxiv_cat,
            limit=args.limit,
            db_path=db_path,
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
        print(f"Found {res['count']} PURE proof pattern(s) in {res['elapsed_ms']}ms:")
        for pr in res["proofs"]:
            print(f"  [{pr['layer']}] {pr['full_name']} ({','.join(pr['tactics'])}) :: {pr['signature'][:120]}")
    return 0


def cmd_megatheorems(args: argparse.Namespace) -> int:
    try:
        db_path = _require_fp_index()
        res = pf_fp_index.list_megatheorems(
            args.query,
            topic=args.topic,
            limit=args.limit,
            db_path=db_path,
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
        print(f"Found {res['count']} megatheorem(s) in {res['elapsed_ms']}ms:")
        for mg in res["megatheorems"]:
            print(f"  [{mg['topic_l1']}/{mg['topic_l2']}] {mg['full_name']} ({mg['module']}:{mg['line']})")
    return 0


def cmd_paper_info(args: argparse.Namespace) -> int:
    try:
        db_path = _require_fp_index()
        res = pf_fp_index.get_paper_info(
            args.paper_id,
            with_lean=bool(args.with_lean),
            db_path=db_path,
            corpus_dir=pf_env.get_formal_papers_paths()["corpus"],
        )
    except Exception as exc:
        if args.json:
            print(json.dumps({"ok": False, "error": str(exc)}, indent=2))
        else:
            print(f"ERROR: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(res, indent=2, ensure_ascii=False))
    return 0 if res.get("ok") else 1


def _find_python312() -> str:
    if sys.version_info >= (3, 12):
        return sys.executable
    env_py = os.environ.get("PF_PYTHON312", "").strip()
    if env_py and Path(env_py).is_file():
        return env_py
    for name in ("python3.12", "python3.13", "python3"):
        found = shutil.which(name)
        if found:
            return found
    return sys.executable


def cmd_paperlib_native(args: argparse.Namespace) -> int:
    fp_root = pf_env.get_formal_papers_paths()["formal_papers"]
    script = fp_root / "scripts" / "search_paper_lib.py"
    if not script.is_file():
        print(f"ERROR: search_paper_lib.py not found at {script}", file=sys.stderr)
        return 1
    py = _find_python312()
    proc = subprocess.run([py, str(script), *args.native_args], cwd=str(fp_root))
    return proc.returncode


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="pf_scout.py",
        description="Scout Lean 4 Mathlib/Physlib/PaperLib/FormalPapers declarations and batch-verify API availability.",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_search = sub.add_parser("search", help="Search Lean declarations using unified SQLite FTS5 index (with ripgrep fallback).")
    p_search.add_argument("pattern", help="Search query or regex pattern.")
    p_search.add_argument(
        "--scope",
        choices=("all", "mathlib", "physlib", "paperlib", "tauceti", "cslib", "cslib_frontier", "papers", "oai", "project"),
        default="all",
    )
    p_search.add_argument("--purity", choices=("pure", "all", "megatheorem", "oai"), default="pure", help="Filter by axiom purity (default: pure).")
    p_search.add_argument("--kind", default=None, help="Filter decl kinds (e.g. theorem,def,structure).")
    p_search.add_argument("--topic", default=None, help="Filter L1/L2 topic.")
    p_search.add_argument("--arxiv-cat", default=None, help="Filter arXiv category (e.g. math-ph, quant-ph).")
    p_search.add_argument("--no-index", action="store_true", help="Force raw ripgrep scan instead of unified SQLite index.")
    p_search.add_argument("--path-glob", default=None, help="Optional glob filter (forces ripgrep scan), e.g. '*Implicit*'.")
    p_search.add_argument("--full-text", action="store_true", help="Search all lines via ripgrep instead of declaration headers only.")
    p_search.add_argument("-i", "--ignore-case", action="store_true", help="Case-insensitive search.")
    p_search.add_argument("--limit", type=int, default=40, help="Maximum matches to return.")
    p_search.add_argument("--timeout", type=int, default=30, help="Subprocess timeout in seconds.")
    p_search.add_argument("--project", default=None, help="Explicit prebuilt Lean host project.")
    p_search.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_check = sub.add_parser("check", help="Batched `#check` probe for one or more Lean symbols.")
    p_check.add_argument("names", nargs="+", help="Candidate constant/lemma names.")
    p_check.add_argument("--imports", default="import Mathlib", help="Import block.")
    p_check.add_argument("--open", default="", help="Optional `open ...` namespaces.")
    p_check.add_argument("--project", default=None, help="Explicit prebuilt Lean host project.")
    p_check.add_argument("--timeout", type=int, default=120)
    p_check.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_online = sub.add_parser("online", help="Query `#loogle` or `#leansearch` via LeanSearchClient.")
    p_online.add_argument("--loogle", default=None, help="Loogle pattern query.")
    p_online.add_argument("--leansearch", default=None, help="Natural language LeanSearch query.")
    p_online.add_argument("--project", default=None, help="Explicit prebuilt Lean host project.")
    p_online.add_argument("--timeout", type=int, default=60)
    p_online.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_papers = sub.add_parser("papers", help="Search ~24k formalized arXiv/journal papers.")
    p_papers.add_argument("query", nargs="?", default="")
    p_papers.add_argument("--arxiv-cat", default=None)
    p_papers.add_argument("--year-min", type=int, default=None)
    p_papers.add_argument("--purity", choices=("pure", "all", "megatheorem", "oai"), default="pure")
    p_papers.add_argument("--with-notes", action="store_true")
    p_papers.add_argument("--only-divergences", action="store_true")
    p_papers.add_argument("--limit", type=int, default=20)
    p_papers.add_argument("--json", action="store_true")

    p_proofs = sub.add_parser("proofs", help="Retrieve PURE Lean 4.36 proof patterns matching a goal/signature.")
    p_proofs.add_argument("goal")
    p_proofs.add_argument("--layer", default=None)
    p_proofs.add_argument("--arxiv-cat", default=None)
    p_proofs.add_argument("--limit", type=int, default=10)
    p_proofs.add_argument("--json", action="store_true")

    p_mega = sub.add_parser("megatheorems", help="Search/list @megatheorem declarations in PaperLib.")
    p_mega.add_argument("query", nargs="?", default="")
    p_mega.add_argument("--topic", default=None)
    p_mega.add_argument("--limit", type=int, default=40)
    p_mega.add_argument("--json", action="store_true")

    p_pinfo = sub.add_parser("paper-info", help="Show full metadata, formalization notes, and decls for one paper.")
    p_pinfo.add_argument("paper_id")
    p_pinfo.add_argument("--with-lean", action="store_true")
    p_pinfo.add_argument("--json", action="store_true")

    p_nat = sub.add_parser("paperlib-native", help="Delegate to formal-papers/scripts/search_paper_lib.py (--revdeps, --doi, --bib, --suggest-module).")
    p_nat.add_argument("native_args", nargs=argparse.REMAINDER)

    args = parser.parse_args(argv)
    if args.cmd == "search":
        return cmd_search(args)
    if args.cmd == "check":
        return cmd_check(args)
    if args.cmd == "online":
        return cmd_online(args)
    if args.cmd == "papers":
        return cmd_papers(args)
    if args.cmd == "proofs":
        return cmd_proofs(args)
    if args.cmd == "megatheorems":
        return cmd_megatheorems(args)
    if args.cmd == "paper-info":
        return cmd_paper_info(args)
    if args.cmd == "paperlib-native":
        return cmd_paperlib_native(args)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
