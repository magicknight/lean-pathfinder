#!/usr/bin/env python3
"""Zero-clone prebuilt Lean 4 host discovery and safe probe runner.

Guarantees we only run `lake env lean` inside Lake projects whose Mathlib
`.olean` cache is already built (`.lake/packages/mathlib/.lake/build/lib`),
preventing accidental cold `git clone mathlib4` runs or concurrent `lake build`
`.olean` races.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import urllib.request
import uuid
from pathlib import Path
from typing import Any


DIAG_RE = re.compile(
    r"^(?P<file>.+?):(?P<line>\d+):(?P<col>\d+): "
    r"(?P<severity>error|warning|info)(?:\((?P<code>[^)]+)\))?: (?P<msg>.*)$"
)


def ensure_elan_path(env: dict[str, str] | None = None) -> dict[str, str]:
    """Return an environment dict with ~/.elan/bin and ~/.local/bin prepended without mutating caller/global env when `env` is given."""
    out = dict(os.environ if env is None else env)
    home = Path.home()
    extra = [str(home / ".elan" / "bin"), str(home / ".local" / "bin")]
    parts = [p for p in out.get("PATH", "").split(os.pathsep) if p]
    for d in reversed(extra):
        if Path(d).is_dir() and d not in parts:
            parts.insert(0, d)
    out["PATH"] = os.pathsep.join(parts)
    if env is None:
        os.environ["PATH"] = out["PATH"]
    return out


def _read_text(path: Path) -> str:
    try:
        return path.read_text(encoding="utf-8", errors="replace").strip()
    except OSError:
        return ""


def get_default_toolchain() -> str:
    """Return active `elan show` default toolchain string if available."""
    env = ensure_elan_path()
    if "LAKE_CACHE_DIR" not in env:
        default_cache = Path.home() / "work" / "lean4" / ".lake-cache"
        if default_cache.is_dir():
            env["LAKE_CACHE_DIR"] = str(default_cache)
    elan = shutil.which("elan", path=env.get("PATH"))
    if not elan:
        return ""
    try:
        res = subprocess.run(
            [elan, "show"],
            capture_output=True,
            text=True,
            timeout=5,
            env=env,
        )
        for line in res.stdout.splitlines():
            if "(default)" in line:
                return line.split()[0].strip()
    except Exception:
        pass
    return ""


def has_lakefile(proj_dir: Path) -> bool:
    return (proj_dir / "lakefile.lean").is_file() or (proj_dir / "lakefile.toml").is_file()


def has_prebuilt_mathlib(proj_dir: Path) -> bool:
    """True iff proj_dir is a Lake root with prebuilt mathlib oleans."""
    if not proj_dir.is_dir() or not has_lakefile(proj_dir):
        return False
    mathlib_lib = proj_dir / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib"
    return mathlib_lib.is_dir()


def _resolve_manifest_packages(proj_dir: Path) -> dict[str, Path]:
    """Return mapping of lowercase package name -> resolved root Path."""
    pkgs: dict[str, Path] = {}
    manifest_path = proj_dir / "lake-manifest.json"
    pkg_dir = proj_dir / ".lake" / "packages"
    if manifest_path.is_file():
        try:
            data = json.loads(manifest_path.read_text(encoding="utf-8"))
            for pkg in data.get("packages", []):
                name = str(pkg.get("name", "")).strip()
                if not name:
                    continue
                if pkg.get("type") == "path" and pkg.get("dir"):
                    cand = (proj_dir / pkg["dir"]).resolve()
                else:
                    cand = (pkg_dir / name).resolve()
                if cand.is_dir():
                    pkgs[name.lower()] = cand
        except Exception:
            pass
    if pkg_dir.is_dir():
        try:
            for child in pkg_dir.iterdir():
                if child.is_dir() and child.name.lower() not in pkgs:
                    pkgs[child.name.lower()] = child.resolve()
        except OSError:
            pass
    return pkgs


def _pkg_has_built_lib(proj_dir: Path, pkg_dir: Path | None, mod_name: str, bin_name: str | None = None) -> bool:
    if pkg_dir is None or not pkg_dir.is_dir():
        return False
    if (pkg_dir / ".lake" / "build" / "lib").is_dir():
        return True
    lean_lib = proj_dir / ".lake" / "build" / "lib" / "lean"
    if (lean_lib / f"{mod_name}.olean").is_file() or (lean_lib / mod_name).is_dir():
        return True
    if bin_name and ((pkg_dir / ".lake" / "build" / "bin" / bin_name).is_file() or (proj_dir / ".lake" / "build" / "bin" / bin_name).is_file()):
        return True
    return False


CAPABILITY_ALIASES: dict[str, str] = {
    "mathlib": "has_mathlib",
    "physlib": "has_physlib",
    "plausible": "has_plausible",
    "leansearch": "has_leansearch",
    "leancert": "has_leancert",
    "hammer": "has_hammer",
    "smt": "has_smt",
    "architect": "has_architect",
    "repl": "has_repl",
    "paperlib": "has_paperlib",
    "tauceti": "has_tauceti",
    "cslib": "has_cslib",
    "cslib_frontier": "has_cslib_frontier",
    "oai": "has_oai",
}

_IMPORT_REQ_RULES: tuple[tuple[str, str], ...] = (
    (r"^\s*(?:public\s+|meta\s+)*import\s+(?:Physlib|QuantumInfo)\b", "physlib"),
    (r"^\s*(?:public\s+|meta\s+)*import\s+LeanCert\b", "leancert"),
    (r"^\s*(?:public\s+|meta\s+)*import\s+Smt\b", "smt"),
    (r"^\s*(?:public\s+|meta\s+)*import\s+(?:Hammer|PremiseSelection)\b", "hammer"),
    (r"^\s*(?:public\s+|meta\s+)*import\s+Architect\b", "architect"),
    (r"^\s*(?:public\s+|meta\s+)*import\s+PaperLib\b", "paperlib"),
    (r"^\s*(?:public\s+|meta\s+)*import\s+TauCeti\b", "tauceti"),
    (r"^\s*(?:public\s+|meta\s+)*import\s+CslibFrontier\b", "cslib_frontier"),
    (r"^\s*(?:public\s+|meta\s+)*import\s+Cslib\b", "cslib"),
    (r"^\s*(?:public\s+|meta\s+)*import\s+(?:OAI|ComparatorChallenges|HodgeConjecture)\b", "oai"),
)


def infer_requirements_from_source(lean_src: str) -> list[str]:
    """Infer ordered deduplicated host capability requirements from Lean import statements."""
    if not lean_src:
        return []
    reqs: list[str] = []
    for pat, cap in _IMPORT_REQ_RULES:
        if re.search(pat, lean_src, flags=re.MULTILINE) and cap not in reqs:
            reqs.append(cap)
    return reqs


def get_formal_papers_paths() -> dict[str, Path]:
    """Return resolved workspace paths for Formal Papers (`PaperLib`), corpus, OpenAI Math, and unified index DB."""
    fp_dir = Path(os.environ.get("PF_FORMAL_PAPERS_DIR", str(Path.home() / "work" / "lean4" / "formal-papers"))).expanduser()
    cp_dir = Path(os.environ.get("PF_FORMAL_PAPERS_CORPUS_DIR", str(Path.home() / "work" / "lean4" / "formal-papers-corpus"))).expanduser()
    db_path = Path(
        os.environ.get("PF_FP_INDEX_DB", str(Path.home() / "work" / "lean4" / "formal-papers-index" / "fp_unified.sqlite"))
    ).expanduser()
    cache_dir = Path(os.environ.get("LAKE_CACHE_DIR", str(Path.home() / "work" / "lean4" / ".lake-cache"))).expanduser()
    oai_dir = Path(os.environ.get("PF_OPENAI_MATH_DIR", str(Path.home() / "work" / "lean4" / "openai-math"))).expanduser()
    return {
        "formal_papers": fp_dir,
        "corpus": cp_dir,
        "index_db": db_path,
        "lake_cache": cache_dir,
        "openai_math": oai_dir,
        "openai_math_lean": oai_dir / "lean",
    }


def inspect_host(proj_dir: Path, cwd: Path | None = None, default_tc: str = "") -> dict[str, Any]:
    """Inspect a prebuilt Lean project host and compute capability/score metadata."""
    proj_dir = proj_dir.resolve()
    cwd_res = (cwd or Path.cwd()).resolve()
    tc = _read_text(proj_dir / "lean-toolchain")
    pkgs = _resolve_manifest_packages(proj_dir)

    mathlib_dir = pkgs.get("mathlib", proj_dir / ".lake" / "packages" / "mathlib")
    physlib_dir = pkgs.get("physlib")
    has_physlib = _pkg_has_built_lib(proj_dir, physlib_dir, "Physlib") or (
        (proj_dir / "Physlib.lean").is_file() and (proj_dir / ".lake" / "build" / "lib" / "lean" / "Physlib").is_dir()
    )
    plausible_dir = pkgs.get("plausible", proj_dir / ".lake" / "packages" / "plausible")
    has_plausible = (plausible_dir / ".lake" / "build" / "lib").is_dir() or (
        (mathlib_dir / "Mathlib" / "Testing" / "Plausible").is_dir()
    )
    leansearch_dir = pkgs.get("leansearchclient", proj_dir / ".lake" / "packages" / "LeanSearchClient")
    has_leansearch = (leansearch_dir / ".lake" / "build" / "lib").is_dir()
    has_leancert = _pkg_has_built_lib(proj_dir, pkgs.get("leancert", proj_dir / ".lake" / "packages" / "LeanCert"), "LeanCert")
    has_hammer = _pkg_has_built_lib(proj_dir, pkgs.get("hammer") or pkgs.get("leanhammer") or (proj_dir / ".lake" / "packages" / "Hammer"), "Hammer")
    has_smt = _pkg_has_built_lib(proj_dir, pkgs.get("smt") or pkgs.get("lean-smt") or (proj_dir / ".lake" / "packages" / "smt"), "Smt")
    has_architect = _pkg_has_built_lib(proj_dir, pkgs.get("leanarchitect") or pkgs.get("architect") or (proj_dir / ".lake" / "packages" / "LeanArchitect"), "Architect")
    has_repl = _pkg_has_built_lib(proj_dir, pkgs.get("repl", proj_dir / ".lake" / "packages" / "repl"), "REPL", bin_name="repl")
    fp_pkg = pkgs.get("formalpapers") or pkgs.get("paperlib") or pkgs.get("formal-papers")
    has_paperlib = _pkg_has_built_lib(proj_dir, fp_pkg, "PaperLib") or (
        (proj_dir / "PaperLib.lean").is_file()
        and (
            (proj_dir / ".lake" / "build" / "lib" / "lean" / "PaperLib").is_dir()
            or (proj_dir / ".lake" / "build" / "lib" / "lean" / "PaperLib.olean").is_file()
        )
    )
    tauceti_pkg = pkgs.get("tauceti")
    has_tauceti = _pkg_has_built_lib(proj_dir, tauceti_pkg, "TauCeti") or (
        tauceti_pkg is not None and (tauceti_pkg / "TauCeti.lean").is_file() and has_paperlib
    )
    cslib_pkg = pkgs.get("cslib")
    has_cslib = _pkg_has_built_lib(proj_dir, cslib_pkg, "Cslib") or (
        cslib_pkg is not None and (cslib_pkg / "Cslib.lean").is_file() and has_paperlib
    )
    cslib_f_pkg = pkgs.get("«cslib-frontier»") or pkgs.get("cslib-frontier")
    has_cslib_frontier = _pkg_has_built_lib(proj_dir, cslib_f_pkg, "CslibFrontier") or (
        cslib_f_pkg is not None and (cslib_f_pkg / "CslibFrontier.lean").is_file() and has_paperlib
    )
    has_oai = (proj_dir / "OAI.lean").is_file() and (proj_dir / "OAI").is_dir()
    has_local_build = (proj_dir / ".lake" / "build" / "lib").is_dir()

    ancestor_depth: int | None = None
    for idx, anc in enumerate([cwd_res, *cwd_res.parents]):
        if anc.resolve() == proj_dir:
            ancestor_depth = idx
            break

    score = 0
    if ancestor_depth is not None:
        score += max(200, 1000 - ancestor_depth * 20)
    if has_physlib:
        score += 80
    if has_plausible:
        score += 50
    if has_leansearch:
        score += 20
    if has_leancert:
        score += 25
    if has_hammer:
        score += 25
    if has_smt:
        score += 25
    if has_architect:
        score += 15
    if has_repl:
        score += 25
    if has_paperlib:
        score += 20
    if has_tauceti:
        score += 10
    if has_cslib:
        score += 10
    if has_oai:
        score += 15
    if has_local_build:
        score += 10
    if default_tc and tc == default_tc:
        score += 5
    if has_oai and not has_paperlib and ancestor_depth is None:
        # Keep v4.34.1 OAI host strictly below v4.36.0 hosts unless explicitly required or cwd ancestor.
        score = min(score, 105)

    return {
        "path": str(proj_dir),
        "toolchain": tc,
        "score": score,
        "is_cwd_ancestor": ancestor_depth is not None,
        "has_mathlib": has_prebuilt_mathlib(proj_dir),
        "has_physlib": has_physlib,
        "has_plausible": has_plausible,
        "has_leansearch": has_leansearch,
        "has_leancert": has_leancert,
        "has_hammer": has_hammer,
        "has_smt": has_smt,
        "has_architect": has_architect,
        "has_repl": has_repl,
        "has_paperlib": has_paperlib,
        "has_tauceti": has_tauceti,
        "has_cslib": has_cslib,
        "has_cslib_frontier": has_cslib_frontier,
        "has_oai": has_oai,
        "has_local_build": has_local_build,
        "packages": {k: str(v) for k, v in sorted(pkgs.items())},
    }


def _parse_known_projects(path: Path) -> list[Path]:
    if not path.is_file():
        return []
    raw = _read_text(path)
    out: list[Path] = []
    for line in raw.splitlines():
        line = line.strip()
        if not line:
            continue
        # Handle glued absolute paths when a previous tool omitted a newline.
        chunks = re.split(r"(?<=[^\s])(?=/(?:home|Users|root|opt|workspace)/)", line)
        for c in chunks:
            c = c.strip()
            if c:
                out.append(Path(c))
    return out


def _scan_work_roots(max_depth: int = 3) -> list[Path]:
    """Fast shallow scan of ~/work (plus PF_EXTRA_LEAN_HOSTS) for Lake projects with prebuilt mathlib."""
    roots: list[Path] = []
    extra_env = os.environ.get("PF_EXTRA_LEAN_HOSTS", "").strip()
    if extra_env:
        for item in extra_env.split(os.pathsep):
            item_s = item.strip()
            if item_s:
                roots.append(Path(item_s).expanduser())
    lean4_dir = Path.home() / "work" / "lean4"
    if lean4_dir.is_dir():
        try:
            for child in sorted(lean4_dir.iterdir()):
                if child.is_dir():
                    roots.append(child)
        except OSError:
            pass
    oai_lean = get_formal_papers_paths()["openai_math_lean"]
    if oai_lean.is_dir():
        roots.append(oai_lean)
    work_dir = Path.home() / "work"
    if not work_dir.is_dir():
        return roots

    skip_names = {
        ".git",
        ".lake",
        ".lake-cache",
        "node_modules",
        "__pycache__",
        "build",
        "target",
        "formal-papers-corpus",
        "formal-papers-index",
        "preprints",
        "OAI",
        "ComparatorChallenges",
    }

    def walk(cur: Path, depth: int) -> None:
        if depth > max_depth:
            return
        try:
            with os.scandir(cur) as it:
                entries = list(it)
        except OSError:
            return
        names = {e.name for e in entries}
        if ("lakefile.lean" in names or "lakefile.toml" in names) and ".lake" in names:
            roots.append(cur)
        for e in entries:
            if not e.is_dir(follow_symlinks=False):
                continue
            if e.name in skip_names or e.name.startswith(".venv"):
                continue
            walk(Path(e.path), depth + 1)

    walk(work_dir, 0)
    return roots


def discover_hosts(cwd: Path | None = None) -> list[dict[str, Any]]:
    """Discover and rank all Lean 4 hosts with prebuilt Mathlib .oleans."""
    cwd_res = (cwd or Path.cwd()).resolve()
    candidates: list[Path] = [cwd_res, *cwd_res.parents]
    candidates.extend(_parse_known_projects(Path.home() / ".elan" / "known-projects"))
    candidates.extend(_scan_work_roots(max_depth=3))

    seen: set[Path] = set()
    prebuilt: list[Path] = []
    for cand in candidates:
        try:
            res = cand.resolve()
        except OSError:
            continue
        if res in seen:
            continue
        seen.add(res)
        if has_prebuilt_mathlib(res):
            prebuilt.append(res)

    default_tc = get_default_toolchain()
    hosts = [inspect_host(p, cwd=cwd_res, default_tc=default_tc) for p in prebuilt]
    hosts.sort(key=lambda h: (-int(h["score"]), str(h["path"])))
    return hosts


def _host_satisfies(host: dict[str, Any], require: list[str] | None) -> bool:
    for cap in require or []:
        key = CAPABILITY_ALIASES.get(str(cap).strip().lower(), str(cap).strip())
        if not host.get(key):
            return False
    return True


def select_host(
    project: str | Path | None = None,
    cwd: Path | None = None,
    require: list[str] | None = None,
) -> dict[str, Any]:
    """Pick an explicit prebuilt host or auto-discover the best matching host satisfying capabilities."""
    default_tc = get_default_toolchain()
    cwd_res = (cwd or Path.cwd()).resolve()
    if project is not None:
        p = Path(project).expanduser().resolve()
        if not has_prebuilt_mathlib(p):
            raise RuntimeError(
                f"Project '{p}' does not have prebuilt Mathlib oleans at "
                f"'{p / '.lake' / 'packages' / 'mathlib' / '.lake' / 'build' / 'lib'}'. "
                "Refusing to run `lake env lean` there because Lake could trigger a cold git clone."
            )
        info = inspect_host(p, cwd=cwd_res, default_tc=default_tc)
        if require and not _host_satisfies(info, require):
            missing = [c for c in require if not info.get(CAPABILITY_ALIASES.get(c.lower(), c))]
            raise RuntimeError(f"Explicit host '{p}' is missing required capabilities: {missing}")
        return info

    hosts = discover_hosts(cwd=cwd_res)
    if not hosts:
        raise RuntimeError(
            "No Lean 4 project with prebuilt Mathlib `.olean` cache was found. "
            "Pass `--project <path>` pointing to a built Lake workspace."
        )
    if require:
        matching = [h for h in hosts if _host_satisfies(h, require)]
        if not matching:
            raise RuntimeError(
                f"No prebuilt Lean 4 host satisfies required capabilities {require}. "
                f"Discovered hosts: {[h['path'] for h in hosts]}"
            )
        return matching[0]
    return hosts[0]


def is_lake_build_running(host_dir: Path) -> bool:
    """Return True if an active `lake build` is running in or targeting `host_dir`."""
    host_str = str(host_dir.resolve())
    proc_root = Path("/proc")
    if proc_root.is_dir():
        for pid_dir in proc_root.iterdir():
            if not pid_dir.name.isdigit():
                continue
            try:
                cmdline_raw = (pid_dir / "cmdline").read_bytes()
                if not cmdline_raw:
                    continue
                args = [a.decode("utf-8", errors="replace") for a in cmdline_raw.split(b"\x00") if a]
                joined = " ".join(args)
                if "lake" not in joined or "build" not in args:
                    continue
                try:
                    proc_cwd = str((pid_dir / "cwd").resolve())
                except OSError:
                    proc_cwd = ""
                if proc_cwd == host_str or host_str in joined:
                    return True
            except OSError:
                continue
        return False

    try:
        res = subprocess.run(["ps", "-eo", "args"], capture_output=True, text=True, timeout=3)
        for line in res.stdout.splitlines():
            if "lake" in line and " build" in line and host_str in line:
                return True
    except Exception:
        pass
    return False


def parse_lean_diagnostics(output: str) -> dict[str, Any]:
    """Parse Lean compiler stdout/stderr (both `--json` and plain text) into structured diagnostics."""
    records: list[dict[str, Any]] = []
    plain_lines: list[str] = []
    current: dict[str, Any] | None = None

    def flush_current() -> None:
        nonlocal current
        if current is not None:
            records.append(current)
            current = None

    for raw_line in output.splitlines():
        s = raw_line.strip()
        if s.startswith("{") and s.endswith("}"):
            try:
                obj = json.loads(s)
                if isinstance(obj, dict) and "severity" in obj and "data" in obj:
                    flush_current()
                    sev_map = {"information": "info", "warning": "warning", "error": "error"}
                    sev = sev_map.get(str(obj.get("severity", "")).lower(), str(obj.get("severity", "info")))
                    pos = obj.get("pos") or {}
                    data = str(obj.get("data", "")).rstrip()
                    first_line = data.splitlines()[0] if data else ""
                    records.append(
                        {
                            "file": str(obj.get("fileName", "")),
                            "line": int(pos.get("line", 0) or 0),
                            "col": int(pos.get("column", 0) or 0),
                            "severity": sev,
                            "code": str(obj.get("kind", "") or ""),
                            "message": first_line,
                            "details": data.splitlines()[1:] if data else [],
                            "full_message": data,
                        }
                    )
                    continue
            except Exception:
                pass

        m = DIAG_RE.match(raw_line)
        if m:
            flush_current()
            current = {
                "file": m.group("file"),
                "line": int(m.group("line")),
                "col": int(m.group("col")),
                "severity": m.group("severity"),
                "code": m.group("code") or "",
                "message": m.group("msg"),
                "details": [],
            }
        elif current is not None:
            current["details"].append(raw_line)
        elif s:
            plain_lines.append(raw_line)

    flush_current()

    for rec in records:
        if "full_message" not in rec:
            if rec["details"]:
                rec["full_message"] = "\n".join([rec["message"], *rec["details"]]).rstrip()
            else:
                rec["full_message"] = rec["message"]

    errors = [r for r in records if r["severity"] == "error"]
    warnings = [r for r in records if r["severity"] == "warning"]
    infos = [r for r in records if r["severity"] == "info"]

    try_this: list[dict[str, Any]] = []
    unsolved_goals: list[str] = []
    for r in records:
        full = r["full_message"]
        if "Try this:" in full:
            after = full.split("Try this:", 1)[1].strip()
            suggestions = [
                ln.strip().lstrip("•").strip()
                for ln in after.splitlines()
                if ln.strip() and not ln.strip().startswith("---")
            ]
            try_this.append({"line": r["line"], "suggestions": suggestions, "raw": after})
        if "unsolved goals" in full:
            unsolved_goals.append(f"L{r['line']}: {full}")

    has_sorry_warning = any(
        re.search(r"declaration uses ['`]sorry['`]", w["full_message"])
        for w in warnings
    )

    return {
        "records": records,
        "errors": errors,
        "warnings": warnings,
        "infos": infos,
        "plain_lines": plain_lines,
        "try_this": try_this,
        "unsolved_goals": unsolved_goals,
        "has_sorry_warning": has_sorry_warning,
    }


def _probe_temp_dir() -> Path:
    preferred = Path.home() / "temp" / "pf_probes"
    if (Path.home() / "temp").is_dir():
        preferred.mkdir(parents=True, exist_ok=True)
        return preferred
    fallback = Path(tempfile.gettempdir()) / "pf_probes"
    fallback.mkdir(parents=True, exist_ok=True)
    return fallback


def _diagnostics_from_repl_messages(messages: list[dict[str, Any]], sorries: list[dict[str, Any]] | None = None) -> dict[str, Any]:
    records: list[dict[str, Any]] = []
    for m in messages:
        if not isinstance(m, dict):
            continue
        pos = m.get("pos") or {}
        line = int(pos.get("line", 0) or 0)
        col = int(pos.get("column", 0) or 0)
        sev = str(m.get("severity") or "info").lower()
        data = str(m.get("data") or "")
        lines = data.splitlines()
        first = lines[0] if lines else data
        details = lines[1:] if len(lines) > 1 else []
        records.append(
            {
                "file": "<lean-server>",
                "line": line,
                "col": col,
                "severity": sev,
                "code": "",
                "message": first,
                "details": details,
                "full_message": data,
            }
        )

    errors = [r for r in records if r["severity"] == "error"]
    warnings = [r for r in records if r["severity"] == "warning"]
    infos = [r for r in records if r["severity"] == "info"]

    try_this: list[dict[str, Any]] = []
    unsolved_goals: list[str] = []
    for r in records:
        full = r["full_message"]
        if "Try this:" in full:
            after = full.split("Try this:", 1)[1].strip()
            suggestions = [
                ln.strip().lstrip("•").strip()
                for ln in after.splitlines()
                if ln.strip() and not ln.strip().startswith("---")
            ]
            try_this.append({"line": r["line"], "suggestions": suggestions, "raw": after})
        if "unsolved goals" in full:
            unsolved_goals.append(f"L{r['line']}: {full}")

    has_sorry_warning = any("sorry" in w["full_message"].lower() for w in warnings) or bool(sorries)
    return {
        "records": records,
        "errors": errors,
        "warnings": warnings,
        "infos": infos,
        "plain_lines": [],
        "try_this": try_this,
        "unsolved_goals": unsolved_goals,
        "has_sorry_warning": has_sorry_warning,
    }


def try_lean_server_probe(
    code: str,
    host_dir: Path,
    server_url: str | None = None,
    timeout: int = 120,
) -> dict[str, Any] | None:
    """Try verifying `code` against a warm Lean verification HTTP daemon, returning None on mismatch/error."""
    url = (server_url or os.environ.get("PF_LEAN_SERVER_URL") or "").strip().rstrip("/")
    if not url:
        return None
    try:
        with urllib.request.urlopen(url + "/health", timeout=2.0) as hresp:
            hdata = json.loads(hresp.read().decode("utf-8"))
        if not hdata.get("ok") or not hdata.get("host"):
            return None
        if Path(hdata["host"]).resolve() != Path(host_dir).resolve():
            return None

        payload = json.dumps(
            {
                "snippets": [{"id": "probe", "code": code}],
                "check_axioms": False,
                "allow_sorry": True,
                "timeout": float(timeout),
            }
        ).encode("utf-8")
        req = urllib.request.Request(
            url + "/api/check",
            data=payload,
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=float(timeout) + 15.0) as resp:
            body = json.loads(resp.read().decode("utf-8"))
        results = body.get("results") or []
        if not results:
            return None
        r0 = results[0]
        if r0.get("status") == "SURFACE_REJECTED" or r0.get("preexec_blocked"):
            err_msg = str(
                r0.get("error")
                or "; ".join(str(e) for e in (r0.get("errors") or []))
                or "SURFACE_REJECTED"
            )
            return {
                "ok": False,
                "status": "SURFACE_REJECTED",
                "returncode": 1,
                "elapsed_s": float(r0.get("elapsed_s", 0.0)),
                "host_dir": str(host_dir.resolve()),
                "probe_file": "<lean-server>",
                "stdout": "",
                "stderr": err_msg,
                "preexec_blocked": bool(r0.get("preexec_blocked")),
                "diagnostics": {
                    "records": [],
                    "errors": [
                        {
                            "line": 0,
                            "col": 0,
                            "severity": "error",
                            "code": "surface",
                            "message": err_msg,
                            "details": [],
                            "full_message": err_msg,
                        }
                    ],
                    "warnings": [],
                    "infos": [],
                    "plain_lines": [],
                    "try_this": [],
                    "unsolved_goals": [],
                    "has_sorry_warning": False,
                },
                "via_server": url,
            }
        diags = _diagnostics_from_repl_messages(r0.get("messages") or [], r0.get("sorries") or [])
        ok = bool(r0.get("ok")) and len(diags["errors"]) == 0
        return {
            "ok": ok,
            "status": "OK" if ok else "ERROR",
            "returncode": 0 if ok else 1,
            "elapsed_s": float(r0.get("elapsed_s", 0.0)),
            "host_dir": str(host_dir.resolve()),
            "probe_file": "<lean-server>",
            "stdout": "",
            "stderr": "",
            "diagnostics": diags,
            "via_server": url,
        }
    except Exception:
        return None


def run_lean_probe(
    code_or_file: str | Path,
    host_dir: Path,
    timeout: int = 120,
    extra_args: list[str] | None = None,
    keep_temp: bool = False,
    check_build_lock: bool = True,
    use_json_flag: bool = True,
    lean_server_url: str | None = None,
) -> dict[str, Any]:
    """Run warm Lean HTTP verification server (when configured) or `lake env lean` inside `host_dir` and return diagnostics."""
    host_dir = Path(host_dir).resolve()
    if not has_prebuilt_mathlib(host_dir):
        raise RuntimeError(
            f"Refusing to run `lake env lean` in '{host_dir}': prebuilt Mathlib missing."
        )

    eff_url = (lean_server_url or os.environ.get("PF_LEAN_SERVER_URL") or "").strip()
    if eff_url and not extra_args:
        raw_text = code_or_file.read_text(encoding="utf-8", errors="replace") if isinstance(code_or_file, Path) else str(code_or_file)
        if "#eval" not in raw_text:
            srv_res = try_lean_server_probe(raw_text, host_dir, server_url=eff_url, timeout=timeout)
            if srv_res is not None:
                if isinstance(code_or_file, Path):
                    srv_res["probe_file"] = str(code_or_file.resolve())
                return srv_res

    if check_build_lock and is_lake_build_running(host_dir):
        # Wait briefly in case a short build is finishing.
        waited = 0.0
        while waited < 4.0 and is_lake_build_running(host_dir):
            time.sleep(0.5)
            waited += 0.5
        if is_lake_build_running(host_dir):
            return {
                "ok": False,
                "status": "BUILD_LOCK_BUSY",
                "returncode": -1,
                "elapsed_s": 0.0,
                "host_dir": str(host_dir),
                "probe_file": "",
                "stdout": "",
                "stderr": f"An active `lake build` is running in {host_dir}; wait before probing.",
                "diagnostics": {
                    "records": [],
                    "errors": [{"line": 0, "col": 0, "severity": "error", "message": "BUILD_LOCK_BUSY", "full_message": "BUILD_LOCK_BUSY"}],
                    "warnings": [],
                    "infos": [],
                    "plain_lines": [],
                    "try_this": [],
                    "unsolved_goals": [],
                    "has_sorry_warning": False,
                },
            }

    env = ensure_elan_path()
    if "LAKE_CACHE_DIR" not in env and "v4.36" in _read_text(host_dir / "lean-toolchain"):
        default_cache = Path.home() / "work" / "lean4" / ".lake-cache"
        if default_cache.is_dir():
            env["LAKE_CACHE_DIR"] = str(default_cache)
    created_temp = False
    if isinstance(code_or_file, Path):
        probe_path = code_or_file.resolve()
    else:
        probe_dir = _probe_temp_dir()
        probe_path = probe_dir / f"pf_{os.getpid()}_{uuid.uuid4().hex[:8]}.lean"
        probe_path.write_text(code_or_file, encoding="utf-8")
        created_temp = True

    args_list = list(extra_args or [])
    if use_json_flag and "--json" not in args_list:
        args_list.insert(0, "--json")
    if "--load-dynlib" not in " ".join(args_list):
        cvc5_lib_dir = host_dir / ".lake" / "packages" / "cvc5" / ".lake" / "build" / "lib"
        if cvc5_lib_dir.is_dir():
            for so_name in ("libcvc5_cvc5.so", "libcvc5_cvc5.dylib"):
                so_path = cvc5_lib_dir / so_name
                if so_path.is_file():
                    args_list.insert(0, f"--load-dynlib={so_path}")
                    break
    cmd = ["lake", "env", "lean", *args_list, str(probe_path)]
    t0 = time.monotonic()
    proc: subprocess.Popen[str] | None = None
    try:
        proc = subprocess.Popen(
            cmd,
            cwd=str(host_dir),
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            start_new_session=True,
        )
        stdout_s, stderr_s = proc.communicate(timeout=timeout)
        elapsed = round(time.monotonic() - t0, 3)
        combined = "\n".join(x for x in (stdout_s, stderr_s) if x)
        diags = parse_lean_diagnostics(combined)
        ok = proc.returncode == 0 and len(diags["errors"]) == 0
        return {
            "ok": ok,
            "status": "OK" if ok else "ERROR",
            "returncode": proc.returncode,
            "elapsed_s": elapsed,
            "host_dir": str(host_dir),
            "probe_file": str(probe_path),
            "stdout": stdout_s,
            "stderr": stderr_s,
            "diagnostics": diags,
        }
    except subprocess.TimeoutExpired as exc:
        elapsed = round(time.monotonic() - t0, 3)
        if proc is not None:
            if hasattr(os, "killpg") and hasattr(os, "getpgid"):
                try:
                    os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
                except OSError:
                    try:
                        proc.kill()
                    except OSError:
                        pass
            elif os.name == "nt":
                try:
                    subprocess.run(
                        ["taskkill", "/F", "/T", "/PID", str(proc.pid)],
                        capture_output=True,
                        timeout=5,
                    )
                except Exception:
                    pass
                try:
                    proc.kill()
                except OSError:
                    pass
            else:
                try:
                    proc.kill()
                except OSError:
                    pass
            try:
                rem_out, rem_err = proc.communicate(timeout=5)
            except Exception:
                rem_out, rem_err = "", ""
        else:
            rem_out, rem_err = "", ""
        exc_out = (exc.stdout or "") if isinstance(exc.stdout, str) else (exc.stdout or b"").decode(errors="replace")
        exc_err = (exc.stderr or "") if isinstance(exc.stderr, str) else (exc.stderr or b"").decode(errors="replace")
        out_s = exc_out or rem_out
        err_s = exc_err or rem_err
        return {
            "ok": False,
            "status": "TIMEOUT",
            "returncode": -1,
            "elapsed_s": elapsed,
            "host_dir": str(host_dir),
            "probe_file": str(probe_path),
            "stdout": out_s,
            "stderr": f"Timed out after {timeout}s.\n{err_s}".strip(),
            "diagnostics": parse_lean_diagnostics(out_s + "\n" + err_s),
        }
    finally:
        if created_temp and not keep_temp:
            try:
                probe_path.unlink(missing_ok=True)
            except OSError:
                pass


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="pf_env.py",
        description="Discover prebuilt Lean 4 + Mathlib hosts without triggering cold clones.",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_info = sub.add_parser("info", help="Show selected prebuilt Lean 4 host and toolchain details.")
    p_info.add_argument("--cwd", default=None, help="Working directory used to prioritize ancestor hosts.")
    p_info.add_argument("--project", default=None, help="Explicit Lake project root to validate and inspect.")
    p_info.add_argument("--require", action="append", default=[], help="Required host capability (e.g. physlib, leancert, hammer, smt, architect, repl).")
    p_info.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_list = sub.add_parser("list-hosts", help="List all discovered prebuilt Lean 4 hosts ranked by score.")
    p_list.add_argument("--cwd", default=None, help="Working directory used for ancestor ranking.")
    p_list.add_argument("--json", action="store_true", help="Emit JSON output.")

    args = parser.parse_args(argv)
    cwd = Path(args.cwd).resolve() if args.cwd else Path.cwd().resolve()

    if args.cmd == "list-hosts":
        hosts = discover_hosts(cwd=cwd)
        if args.json:
            print(json.dumps({"cwd": str(cwd), "hosts": hosts}, indent=2, ensure_ascii=False))
        else:
            if not hosts:
                print("No prebuilt Lean 4 hosts found.")
                return 1
            for h in hosts:
                flags = []
                if h["is_cwd_ancestor"]:
                    flags.append("cwd")
                if h["has_physlib"]:
                    flags.append("Physlib")
                if h["has_plausible"]:
                    flags.append("Plausible")
                if h["has_leansearch"]:
                    flags.append("LeanSearchClient")
                if h.get("has_leancert"):
                    flags.append("LeanCert")
                if h.get("has_hammer"):
                    flags.append("Hammer")
                if h.get("has_smt"):
                    flags.append("Smt")
                if h.get("has_architect"):
                    flags.append("Architect")
                if h.get("has_repl"):
                    flags.append("REPL")
                if h.get("has_paperlib"):
                    flags.append("PaperLib")
                if h.get("has_tauceti"):
                    flags.append("TauCeti")
                if h.get("has_cslib"):
                    flags.append("Cslib")
                if h.get("has_oai"):
                    flags.append("OAI")
                print(f"[score={h['score']}] {h['path']} ({h['toolchain']}) [{', '.join(flags)}]")
        return 0

    if args.cmd == "info":
        try:
            host = select_host(project=args.project, cwd=cwd, require=args.require or None)
        except RuntimeError as exc:
            if args.json:
                print(json.dumps({"ok": False, "error": str(exc)}, indent=2, ensure_ascii=False))
            else:
                print(f"ERROR: {exc}", file=sys.stderr)
            return 1

        env = ensure_elan_path()
        if "LAKE_CACHE_DIR" not in env and "v4.36" in str(host.get("toolchain", "")):
            default_cache = Path.home() / "work" / "lean4" / ".lake-cache"
            if default_cache.is_dir():
                env["LAKE_CACHE_DIR"] = str(default_cache)
        lean_bin = shutil.which("lean", path=env.get("PATH")) or ""
        lake_bin = shutil.which("lake", path=env.get("PATH")) or ""
        payload = {
            "ok": True,
            "cwd": str(cwd),
            "lean_bin": lean_bin,
            "lake_bin": lake_bin,
            "build_running": is_lake_build_running(Path(host["path"])),
            "host": host,
        }
        if args.json:
            print(json.dumps(payload, indent=2, ensure_ascii=False))
        else:
            print(f"Host       : {host['path']}")
            print(f"Toolchain  : {host['toolchain']}")
            print(f"Capabilities: mathlib={host['has_mathlib']} physlib={host['has_physlib']} plausible={host['has_plausible']} leansearch={host['has_leansearch']}")
            print(f"Build Busy : {payload['build_running']}")
            print(f"Bins       : lean={lean_bin}, lake={lake_bin}")
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
