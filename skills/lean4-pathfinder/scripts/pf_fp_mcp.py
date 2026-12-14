#!/usr/bin/env python3
"""Persistent Stdio MCP Server for Local Formal Papers, PaperLib, Mathlib, Physlib & TauCeti Index."""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from typing import Any

SCRIPTS_DIR = Path(__file__).resolve().parent
PLUGIN_ROOT = SCRIPTS_DIR.parent.parent.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import pf_env  # noqa: E402
import pf_fp_index  # noqa: E402
import pf_slice  # noqa: E402


def _read_server_version() -> str:
    pj = PLUGIN_ROOT / "plugin.json"
    if pj.is_file():
        try:
            return str(json.loads(pj.read_text(encoding="utf-8")).get("version") or "4.1.0")
        except Exception:
            pass
    return "4.1.0"


SERVER_VERSION = _read_server_version()
MAX_CONTENT_LENGTH = 16 * 1024 * 1024
_HTTP_HEADER_RE = re.compile(rb"^[A-Za-z0-9-]+:\s*")

TOOL_SPECS: list[dict[str, Any]] = [
    {
        "name": "fp_search_decls",
        "description": "Sub-20ms FTS5 declaration search across Mathlib, Physlib, TauCeti, Cslib, CslibFrontier, PaperLib, ~24k Formal Papers, and OpenAI Math (OAI layer tagged UNREVIEWED_OAI, excluded from purity='pure' default).",
        "inputSchema": {
            "type": "object",
            "properties": {
                "query": {"type": "string", "description": "Identifier, mathematical phrase, or Lean type signature."},
                "layers": {"type": "string", "description": "Optional comma-separated layers: Mathlib,Physlib,TauCeti,Cslib,CslibFrontier,PaperLib,Paper,OAI."},
                "kind": {"type": "string", "description": "Optional comma-separated kinds: theorem,lemma,def,abbrev,structure,class,inductive,megatheorem."},
                "purity": {"type": "string", "enum": ["pure", "all", "megatheorem", "oai"], "default": "pure"},
                "topic": {"type": "string", "description": "Optional L1/L2 topic filter (e.g. IntegralLattice, ModularForms, Conic, Spectral)."},
                "arxiv_cat": {"type": "string", "description": "Optional arXiv category substring filter (e.g. math-ph, quant-ph, math.NT)."},
                "limit": {"type": "integer", "default": 25},
            },
            "required": ["query"],
        },
    },
    {
        "name": "fp_search_papers",
        "description": "Search ~24,000 locally formalized Formal Papers and 736 OpenAI Math manuscripts (tagged UNREVIEWED_OAI; excluded from purity='pure' default) by topic, title, author, arXiv category, year, divergence notes, or purity.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "query": {"type": "string", "description": "Topic, title, author, arXiv ID, or formalization-note query (can be empty when filtering by category/year)."},
                "arxiv_cat": {"type": "string", "description": "Filter by arXiv category (e.g. math-ph, quant-ph, math.NT, math.OC)."},
                "year_min": {"type": "integer", "description": "Minimum publication year."},
                "purity": {"type": "string", "enum": ["pure", "all", "megatheorem", "oai"], "default": "pure"},
                "with_notes": {"type": "boolean", "default": False},
                "only_divergences": {"type": "boolean", "default": False},
                "limit": {"type": "integer", "default": 20},
            },
            "required": ["query"],
        },
    },
    {
        "name": "fp_search_proofs",
        "description": "Retrieve strictly PURE Lean 4.36 proof bodies and tactic idioms matching a goal or theorem signature for RAG-assisted proving and repair.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "goal": {"type": "string", "description": "Goal statement or theorem signature."},
                "layers": {"type": "string", "description": "Optional comma-separated layer filter."},
                "arxiv_cat": {"type": "string", "description": "Optional arXiv category filter."},
                "limit": {"type": "integer", "default": 10},
            },
            "required": ["goal"],
        },
    },
    {
        "name": "fp_megatheorems",
        "description": "Search/list @megatheorem axiom declarations in PaperLib that remain unproved in upstream Lean.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "query": {"type": "string", "default": ""},
                "topic": {"type": "string", "description": "Optional topic filter (e.g. Algebra, NumberTheory, Analysis, Conic)."},
                "limit": {"type": "integer", "default": 40},
            },
        },
    },
    {
        "name": "fp_paper_detail",
        "description": "Fetch full metadata, formalization notes (counterexamples/errata), declaration inventory, and optional Lean source excerpts for one formalized paper.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "paper_id": {"type": "string", "description": "Paper ID (e.g. formal-papers-2026/arxiv/2601.00032) or arXiv ID (e.g. 2601.00032)."},
                "with_lean": {"type": "boolean", "default": False},
            },
            "required": ["paper_id"],
        },
    },
    {
        "name": "fp_read_api",
        "description": "Read a Lean 4 file, module (e.g. PaperLib.Optimization.Conic.SProcedure), or declaration name with theorem/lemma proof bodies omitted via DeepMind read_lean.py, preserving signatures, definitions, docstrings, and exact line numbers (typically 70-90% context savings).",
        "inputSchema": {
            "type": "object",
            "properties": {
                "target": {"type": "string", "description": "Lean file path, module name, or full declaration name."},
                "decl": {"type": "string", "description": "Optional declaration name filter."},
                "lines": {"type": "string", "description": "Optional line range(s), e.g. '1-120,400-460'."},
                "with_proofs": {"type": "boolean", "default": False},
                "no_comments": {"type": "boolean", "default": False},
                "max_lines": {"type": "integer", "default": 240},
                "max_bytes": {"type": "integer", "default": 14000},
            },
            "required": ["target"],
        },
    },
    {
        "name": "fp_global_scout",
        "description": "LeanSearch-v2 style global premise retrieval across a multi-step proof sketch or target goal. Returns deduplicated L1 (direct import), L2 (sliceable Paper), optional L3 (OAI ideas), PURE tactic idioms, and formalization-note pitfall warnings.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "sketch_steps": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "List of informal proof steps or sub-lemmas (also accepts multiline string).",
                },
                "target_goal": {"type": "string", "default": "", "description": "Optional overall target statement or signature."},
                "layers": {"type": "string", "description": "Optional comma-separated layers filter."},
                "purity": {"type": "string", "enum": ["pure", "all", "megatheorem", "oai"], "default": "pure"},
                "include_divergences": {"type": "boolean", "default": True},
                "include_oai_ideas": {"type": "boolean", "default": False},
                "per_step_limit": {"type": "integer", "default": 8},
            },
            "required": ["sketch_steps"],
        },
    },
    {
        "name": "fp_slice_decl",
        "description": "Extract a minimal self-contained dependency slice around a Lean declaration across PaperLib, Paper (v4.36), or OpenAI Math (v4.34.1), and optionally port + compile + axiom-audit it onto the active Lean v4.36.0 host.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "target": {"type": "string", "description": "Full declaration name (e.g. OAI.ComplexCancellation.BezoutFrame.exists_frame) or Lean file path."},
                "decl": {"type": "string", "description": "Optional declaration name when target is a file path."},
                "mode": {"type": "string", "enum": ["slice", "port"], "default": "slice"},
                "max_depth": {"type": "integer", "default": 6},
                "max_decls": {"type": "integer", "default": 80},
                "repair_rounds": {"type": "integer", "default": 3},
                "backend": {"type": "string", "enum": ["auto", "local", "axle"], "default": "auto"},
            },
            "required": ["target"],
        },
    },
]


def _handle_tool_call(name: str, args: dict[str, Any]) -> dict[str, Any]:
    if name == "fp_search_decls":
        return pf_fp_index.search_decls(
            str(args.get("query", "")),
            layers=args.get("layers"),
            kind=args.get("kind"),
            purity=str(args.get("purity", "pure")),
            topic=args.get("topic"),
            arxiv_cat=args.get("arxiv_cat"),
            limit=int(args.get("limit", 25)),
        )
    if name == "fp_search_papers":
        return pf_fp_index.search_papers(
            str(args.get("query", "")),
            arxiv_cat=args.get("arxiv_cat"),
            year_min=int(args["year_min"]) if args.get("year_min") is not None else None,
            purity=str(args.get("purity", "pure")),
            with_notes=bool(args.get("with_notes", False)),
            only_divergences=bool(args.get("only_divergences", False)),
            limit=int(args.get("limit", 20)),
        )
    if name == "fp_search_proofs":
        return pf_fp_index.search_proofs(
            str(args["goal"]),
            layers=args.get("layers"),
            arxiv_cat=args.get("arxiv_cat"),
            limit=int(args.get("limit", 10)),
        )
    if name == "fp_megatheorems":
        return pf_fp_index.list_megatheorems(
            str(args.get("query", "")),
            topic=args.get("topic"),
            limit=int(args.get("limit", 40)),
        )
    if name == "fp_paper_detail":
        return pf_fp_index.get_paper_info(
            str(args["paper_id"]),
            with_lean=bool(args.get("with_lean", args.get("with_proofs", False))),
        )
    if name == "fp_read_api":
        return pf_fp_index.read_lean_api(
            str(args["target"]),
            decl=args.get("decl"),
            lines=args.get("lines"),
            with_proofs=bool(args.get("with_proofs", False)),
            no_comments=bool(args.get("no_comments", False)),
            max_lines=int(args.get("max_lines", 240)),
            max_bytes=int(args.get("max_bytes", 14000)),
        )
    if name == "fp_global_scout":
        return pf_fp_index.global_premise_scout(
            args["sketch_steps"],
            target_goal=str(args.get("target_goal", "")),
            layers=args.get("layers"),
            purity=str(args.get("purity", "pure")),
            include_divergences=bool(args.get("include_divergences", True)),
            include_oai_ideas=bool(args.get("include_oai_ideas", False)),
            per_step_limit=int(args.get("per_step_limit", 8)),
        )
    if name == "fp_slice_decl":
        s_mode = str(args.get("mode", "slice")).strip().lower()
        if s_mode == "port":
            return pf_slice.port_sliced_declaration(
                str(args["target"]),
                decl_name=args.get("decl"),
                repair_rounds=int(args.get("repair_rounds", 3)),
                backend=str(args.get("backend", "auto")),
            )
        return pf_slice.slice_declaration(
            str(args["target"]),
            decl_name=args.get("decl"),
            max_depth=int(args.get("max_depth", 6)),
            max_decls=int(args.get("max_decls", 80)),
            backend=str(args.get("backend", "auto")),
        )
    raise ValueError(f"Unknown tool: {name}")


def _read_message() -> tuple[dict[str, Any] | None, str]:
    stdin = sys.stdin.buffer
    while True:
        line = stdin.readline()
        if not line:
            return None, "newline"
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.startswith((b"{", b"[")):
            return json.loads(stripped.decode("utf-8")), "newline"
        if not _HTTP_HEADER_RE.match(line):
            raise ValueError(f"Malformed JSON-RPC line: {stripped[:80]!r}")
        headers: dict[str, str] = {}
        cur = line
        while cur and cur.strip():
            k, v = cur.decode("utf-8", errors="replace").split(":", 1)
            headers[k.strip().lower()] = v.strip()
            cur = stdin.readline()
        length = int(headers.get("content-length", "0"))
        if length <= 0 or length > MAX_CONTENT_LENGTH:
            raise ValueError(f"Invalid Content-Length: {length}")
        body = stdin.read(length)
        if not body:
            return None, "lsp"
        return json.loads(body.decode("utf-8")), "lsp"


def _write_message(msg: dict[str, Any], framing: str) -> None:
    raw = json.dumps(msg, ensure_ascii=False)
    stdout = sys.stdout.buffer
    if framing == "lsp":
        payload = raw.encode("utf-8")
        stdout.write(f"Content-Length: {len(payload)}\r\n\r\n".encode("ascii") + payload)
    else:
        stdout.write((raw + "\n").encode("utf-8"))
    stdout.flush()


def main() -> int:
    while True:
        try:
            req, framing = _read_message()
        except Exception as exc:
            _write_message(
                {"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": str(exc)}},
                "newline",
            )
            continue
        if req is None:
            return 0
        if not isinstance(req, dict):
            _write_message(
                {"jsonrpc": "2.0", "id": None, "error": {"code": -32600, "message": "Request must be an object."}},
                framing,
            )
            continue
        req_id = req.get("id")
        method = str(req.get("method", ""))
        params = req.get("params") or {}
        if method == "notifications/initialized" or req_id is None:
            continue
        try:
            if method == "initialize":
                proto = str((params or {}).get("protocolVersion") or "2024-11-05")
                result = {
                    "protocolVersion": proto,
                    "capabilities": {"tools": {}},
                    "serverInfo": {"name": "formal-papers", "version": SERVER_VERSION},
                }
            elif method == "ping":
                result = {}
            elif method == "tools/list":
                result = {"tools": TOOL_SPECS}
            elif method == "tools/call":
                t_name = str(params.get("name", ""))
                t_args = params.get("arguments") or {}
                if not isinstance(t_args, dict):
                    raise ValueError("arguments must be a JSON object")
                out = _handle_tool_call(t_name, t_args)
                result = {
                    "content": [{"type": "text", "text": json.dumps(out, ensure_ascii=False)}],
                    "isError": False,
                }
            else:
                _write_message(
                    {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32601, "message": f"Method not found: {method}"}},
                    framing,
                )
                continue
            _write_message({"jsonrpc": "2.0", "id": req_id, "result": result}, framing)
        except Exception as exc:
            _write_message(
                {
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "result": {
                        "content": [{"type": "text", "text": json.dumps({"ok": False, "error": str(exc)})}],
                        "isError": True,
                    },
                },
                framing,
            )


def main_lean_lsp_mcp(argv: list[str] | None = None) -> int:
    """Cross-platform launcher for `lean-lsp-mcp` with automatic prebuilt Lean host discovery."""
    env = pf_env.ensure_elan_path(dict(os.environ))
    if not env.get("LEAN_PROJECT_PATH"):
        try:
            host = pf_env.select_host()
            if host.get("path"):
                env["LEAN_PROJECT_PATH"] = str(host["path"])
        except Exception:
            pass
    explicit = env.get("PF_LEAN_LSP_BIN", "").strip()
    binary = explicit if (explicit and Path(explicit).is_file()) else shutil.which("lean-lsp-mcp", path=env.get("PATH"))
    if not binary:
        print(
            "pf-lean-lsp-mcp: lean-lsp-mcp not found (install via 'pip install \"lean-pathfinder[mcp]\"' or set PF_LEAN_LSP_BIN)",
            file=sys.stderr,
        )
        return 127
    args = list(sys.argv[1:] if argv is None else argv)
    return subprocess.call([binary, *args], env=env)


def main_lean_explore_mcp(argv: list[str] | None = None) -> int:
    """Cross-platform launcher for `lean-explore` MCP server with local/API backend auto-detection."""
    env = pf_env.ensure_elan_path(dict(os.environ))
    explicit = env.get("PF_LEAN_EXPLORE_BIN", "").strip()
    binary = explicit if (explicit and Path(explicit).is_file()) else shutil.which("lean-explore", path=env.get("PATH"))
    if not binary:
        print(
            "pf-lean-explore-mcp: lean-explore not found (install via 'pip install lean-explore' or set PF_LEAN_EXPLORE_BIN)",
            file=sys.stderr,
        )
        return 127
    backend = "api"
    try:
        cand_py = Path(binary).resolve().parent / ("python.exe" if os.name == "nt" else "python")
        py_exe = str(cand_py) if cand_py.is_file() else sys.executable
        chk = subprocess.run(
            [
                py_exe,
                "-c",
                "from lean_explore.config import Config; import sys; sys.exit(0 if (Config.ACTIVE_CACHE_PATH / 'lean_explore.db').is_file() else 1)",
            ],
            capture_output=True,
            timeout=5,
            env=env,
        )
        if chk.returncode == 0:
            backend = "local"
    except Exception:
        pass
    args = list(sys.argv[1:] if argv is None else argv)
    return subprocess.call([binary, "mcp", "serve", "--backend", backend, *args], env=env)


if __name__ == "__main__":
    raise SystemExit(main())
