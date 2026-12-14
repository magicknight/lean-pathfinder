#!/usr/bin/env python3
"""Lean 4 Proof-Pathfinding Sketch & Blueprint DAG Engine.

Supports top-down `sorry`-bridge pathfinding, competing multi-route derivation
graphs, isolated single-node verification with strict dependency hygiene,
refutation propagation, and clean persistent `.lean` export.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections import defaultdict, deque
from pathlib import Path
from typing import Any

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import pf_audit  # noqa: E402
import pf_env  # noqa: E402


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DEF_KINDS = {"def", "abbrev", "structure", "interface"}
THM_KINDS = {"lemma", "theorem"}
VALID_KINDS = DEF_KINDS | THM_KINDS

NODE_HDR_RE = re.compile(r"^===\s+([A-Za-z0-9_'\.]+)(?:\s+\[([A-Za-z0-9_-]+)\])?\s*$")
SIG_HEAD_RE = re.compile(
    r"^(?:(?:noncomputable|private|protected)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure)\s+([A-Za-z0-9_'\.]+)\s*"
)


def _sig_hash(kind: str, sig: str, deps: list[str]) -> str:
    payload = json.dumps({"kind": kind, "sig": sig.strip(), "deps": sorted(deps)}, sort_keys=True)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()[:16]


def _normalize_sig(name: str, kind: str, raw_sig: str) -> str:
    s = raw_sig.strip()
    m = SIG_HEAD_RE.match(s)
    if m and m.group(1) == name:
        s = s[m.end() :].strip()
    elif m and kind == m.group(0).split()[0]:
        s = s[m.end() :].strip()
    return s


def parse_sketch_text(text: str) -> dict[str, Any]:
    """Parse declarative `.sketch` text format into a blueprint DAG dict."""
    target = ""
    imports = "import Mathlib"
    open_ns = ""
    namespace = ""
    nodes: list[dict[str, Any]] = []

    current: dict[str, Any] | None = None
    active_field: str | None = None
    proof_lines: list[str] = []

    def finalize_node() -> None:
        nonlocal current, proof_lines, active_field
        if current is None:
            return
        proof_text = "\n".join(proof_lines).rstrip()
        current["monograph_proof"] = proof_text
        current["signature"] = _normalize_sig(
            current["name"], current["kind"], current.get("signature", "")
        )
        nodes.append(current)
        current = None
        proof_lines = []
        active_field = None

    for raw_line in text.splitlines():
        line = raw_line.rstrip("\r\n")
        stripped = line.strip()

        if current is None:
            if not stripped or stripped.startswith("#"):
                continue
            m_node = NODE_HDR_RE.match(stripped)
            if m_node:
                kind = (m_node.group(2) or "lemma").lower()
                if kind not in VALID_KINDS:
                    raise ValueError(f"Unsupported node kind '[{kind}]' on node '{m_node.group(1)}'")
                current = {
                    "name": m_node.group(1),
                    "label": m_node.group(1),
                    "kind": kind,
                    "routes": ["default"],
                    "deps": [],
                    "proof_sketch": "",
                    "signature": "",
                    "monograph_proof": "",
                }
                continue
            if ":" in line:
                k, v = line.split(":", 1)
                kl = k.strip().lower()
                vl = v.strip()
                if kl == "target":
                    target = vl
                elif kl == "imports":
                    imports = vl or "import Mathlib"
                elif kl == "open":
                    open_ns = vl
                elif kl == "namespace":
                    namespace = vl
            continue

        # Inside a node
        if stripped.startswith("# ═") or stripped.startswith("# ---"):
            finalize_node()
            continue

        m_node = NODE_HDR_RE.match(stripped)
        if m_node:
            finalize_node()
            kind = (m_node.group(2) or "lemma").lower()
            if kind not in VALID_KINDS:
                raise ValueError(f"Unsupported node kind '[{kind}]' on node '{m_node.group(1)}'")
            current = {
                "name": m_node.group(1),
                "label": m_node.group(1),
                "kind": kind,
                "routes": ["default"],
                "deps": [],
                "proof_sketch": "",
                "signature": "",
                "monograph_proof": "",
            }
            continue

        if active_field == "proof":
            # Stop proof block only on a non-indented known field keyword or blank+divider
            if line and not line[0].isspace() and any(
                line.startswith(pfx) for pfx in ("nl:", "sig:", "deps:", "route:", "routes:", "=== ")
            ):
                active_field = None
            else:
                proof_lines.append(line)
                continue

        if stripped.startswith("nl:"):
            current["proof_sketch"] = stripped[3:].strip()
            active_field = "nl"
        elif stripped.startswith("sig:"):
            current["signature"] = stripped[4:].strip()
            active_field = "sig"
        elif stripped.startswith("deps:"):
            raw_deps = stripped[5:].strip()
            deps = [d for d in re.split(r"[,\s]+", raw_deps) if d]
            current["deps"] = deps
            active_field = "deps"
        elif stripped.startswith("route:") or stripped.startswith("routes:"):
            raw_routes = stripped.split(":", 1)[1].strip()
            routes = [r for r in re.split(r"[,\s]+", raw_routes) if r]
            current["routes"] = routes or ["default"]
            active_field = "route"
        elif stripped.startswith("proof:"):
            after = stripped[6:].lstrip()
            active_field = "proof"
            proof_lines = [after] if after else []
        elif active_field == "nl" and stripped:
            current["proof_sketch"] = (current["proof_sketch"] + " " + stripped).strip()
        elif active_field == "sig" and stripped:
            current["signature"] = (current["signature"] + " " + stripped).strip()

    finalize_node()

    if not target and nodes:
        target = nodes[-1]["name"]

    return {
        "target": target,
        "imports": imports,
        "open": open_ns,
        "namespace": namespace,
        "nodes": nodes,
    }


def _load_blueprint(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def _load_status(path: Path) -> dict[str, Any]:
    if not path.is_file():
        return {"nodes": {}}
    return json.loads(path.read_text(encoding="utf-8"))


def _save_json(path: Path, data: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def _build_graph(bp: dict[str, Any], route: str | None = None) -> tuple[dict[str, dict[str, Any]], dict[str, list[str]], dict[str, list[str]]]:
    all_nodes = {n["name"]: n for n in bp.get("nodes", [])}
    if route:
        selected = {
            nm: n
            for nm, n in all_nodes.items()
            if "default" in n.get("routes", ["default"]) or route in n.get("routes", ["default"])
        }
        # Ensure target is kept if present
        tgt = bp.get("target", "")
        if tgt and tgt in all_nodes:
            selected[tgt] = all_nodes[tgt]
    else:
        selected = all_nodes

    preds: dict[str, list[str]] = {}
    succs: dict[str, list[str]] = defaultdict(list)
    for nm, n in selected.items():
        deps = [d for d in n.get("deps", []) if d in selected]
        preds[nm] = deps
        for d in deps:
            succs[d].append(nm)
    return selected, preds, succs


def _topo_sort(nodes: dict[str, dict[str, Any]]) -> tuple[list[str], list[str], list[tuple[str, str]]]:
    """Return (topological_order, cycle_nodes, missing_dep_edges)."""
    missing_edges: list[tuple[str, str]] = []
    indeg: dict[str, int] = {nm: 0 for nm in nodes}
    succs: dict[str, list[str]] = defaultdict(list)

    for nm, n in nodes.items():
        for d in n.get("deps", []):
            if d not in nodes:
                missing_edges.append((nm, d))
            else:
                succs[d].append(nm)
                indeg[nm] += 1

    q = deque([nm for nm, deg in indeg.items() if deg == 0])
    order: list[str] = []
    while q:
        cur = q.popleft()
        order.append(cur)
        for nxt in succs.get(cur, []):
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                q.append(nxt)

    cycle_nodes = [nm for nm, deg in indeg.items() if deg > 0]
    return order, cycle_nodes, missing_edges


def _emit_node_decl(node: dict[str, Any], force_sorry: bool = False) -> str:
    name = node["name"]
    kind = node.get("kind", "lemma")
    sig = node.get("signature", "").strip()
    proof = (node.get("monograph_proof") or "").strip()
    nl = (node.get("proof_sketch") or "").replace("-/", "- /").strip()

    doc = f"/-- {nl} -/\n" if nl else ""

    if kind == "interface":
        kw = "def"
    else:
        kw = kind

    if kind == "structure":
        body = "sorry" if force_sorry or not proof else proof
        body = re.sub(r"^\s*where\b[ \t]*\n?", "", body).rstrip()
        body_lines = body.splitlines()
        indented_body = "\n".join(
            ("  " + ln if ln.strip() and not ln[0].isspace() else ln) for ln in body_lines
        ) or "  sorry"
        sig_clean = re.sub(r"(?:^|\s)where\s*$", "", sig).strip()
        sig_part = f" {sig_clean}" if sig_clean else ""
        return f"{doc}structure {name}{sig_part} where\n{indented_body}"

    if force_sorry or not proof:
        body_str = ":= by\n  sorry"
    elif proof.startswith("by"):
        body_str = f":= {proof}"
    elif proof.startswith(":="):
        body_str = proof
    else:
        body_str = f":=\n  {proof}"

    return f"{doc}{kw} {name} {sig} {body_str}"


def cmd_parse(args: argparse.Namespace) -> int:
    sketch_path = Path(args.sketch).resolve()
    if not sketch_path.is_file():
        print(f"ERROR: Sketch file not found: {sketch_path}", file=sys.stderr)
        return 1

    try:
        bp = parse_sketch_text(sketch_path.read_text(encoding="utf-8"))
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    bp_path = Path(args.blueprint).resolve()
    st_path = Path(args.status).resolve()
    old_status = _load_status(st_path).get("nodes", {})

    new_status_nodes: dict[str, Any] = {}
    for node in bp["nodes"]:
        nm = node["name"]
        sh = _sig_hash(node["kind"], node["signature"], node.get("deps", []))
        prev = old_status.get(nm, {})
        prev_st = prev.get("status", "open")
        if prev and prev.get("signature_hash") == sh:
            cur_st = prev_st
            axioms = prev.get("axioms")
            diag = prev.get("diagnosis")
        elif prev and prev.get("signature_hash") != sh:
            cur_st = "stale" if prev_st in ("proved", "refuted") else "open"
            axioms = None
            diag = "signature or dependencies changed since last verification"
        else:
            cur_st = "open"
            axioms = None
            diag = None

        new_status_nodes[nm] = {
            "kind": node["kind"],
            "routes": node.get("routes", ["default"]),
            "deps": node.get("deps", []),
            "signature_hash": sh,
            "status": cur_st,
            "axioms": axioms,
            "diagnosis": diag,
        }

    status_doc = {
        "blueprint": str(bp_path),
        "target": bp["target"],
        "imports": bp["imports"],
        "open": bp["open"],
        "namespace": bp["namespace"],
        "nodes": new_status_nodes,
    }
    _save_json(bp_path, bp)
    _save_json(st_path, status_doc)

    if args.json:
        print(json.dumps({"ok": True, "nodes": len(bp["nodes"]), "target": bp["target"], "blueprint": str(bp_path), "status": str(st_path)}, indent=2))
    else:
        print(f"Parsed {len(bp['nodes'])} nodes (target={bp['target']}) -> {bp_path.name}, {st_path.name}")
    return 0


def _cache_path_for(bp_path: Path, cache_file: str | None = None) -> Path:
    if cache_file:
        return Path(cache_file).resolve()
    return bp_path.parent / ".pf_lemma_cache.json"


def _load_lemma_cache(cache_path: Path) -> dict[str, Any]:
    if not cache_path.is_file():
        return {"version": 1, "entries": {}}
    try:
        doc = json.loads(cache_path.read_text(encoding="utf-8"))
        if isinstance(doc, dict) and isinstance(doc.get("entries"), dict):
            return doc
    except Exception:
        pass
    return {"version": 1, "entries": {}}


def _save_lemma_cache(cache_path: Path, cache_doc: dict[str, Any]) -> None:
    cache_path.parent.mkdir(parents=True, exist_ok=True)
    cache_path.write_text(json.dumps(cache_doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def _lemma_cache_key(
    bp: dict[str, Any],
    target_nm: str,
    all_nodes: dict[str, dict[str, Any]],
    ancestors: set[str],
) -> str:
    node = all_nodes[target_nm]
    anc_sigs = [
        [
            anc,
            all_nodes[anc].get("kind", ""),
            (all_nodes[anc].get("signature") or "").strip(),
            (all_nodes[anc].get("monograph_proof") or "").strip() if all_nodes[anc].get("kind") in DEF_KINDS else "",
        ]
        for anc in sorted(ancestors)
        if anc in all_nodes
    ]
    payload = json.dumps(
        {
            "imports": (bp.get("imports") or "import Mathlib").strip(),
            "open": (bp.get("open") or "").strip(),
            "namespace": (bp.get("namespace") or "").strip(),
            "name": target_nm,
            "kind": node.get("kind", ""),
            "signature": (node.get("signature") or "").strip(),
            "deps": sorted(node.get("deps", [])),
            "ancestors": anc_sigs,
        },
        sort_keys=True,
    )
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()[:24]


def _or_deps_status(
    node: dict[str, Any],
    nodes: dict[str, dict[str, Any]],
    preds: dict[str, list[str]],
    st_nodes: dict[str, dict[str, Any]],
    refuted_nodes: set[str],
) -> tuple[bool, bool, list[str]]:
    """Return (blocked_by_refuted, ready_to_prove, unmet_deps) supporting optional node['or_deps']."""
    or_groups = node.get("or_deps")
    if isinstance(or_groups, list) and or_groups:
        viable_unmet: list[list[str]] = []
        all_bad_ancs: set[str] = set()
        for grp in or_groups:
            if not isinstance(grp, list):
                continue
            valid_members = [d for d in grp if d in nodes]
            if len(valid_members) != len(grp):
                continue
            grp_bad = False
            for d in valid_members:
                if d in refuted_nodes or (_transitive_ancestors(preds, d) & refuted_nodes):
                    all_bad_ancs.update(({d} | _transitive_ancestors(preds, d)) & refuted_nodes)
                    grp_bad = True
                    break
            if grp_bad:
                continue
            unmet_g = [
                d
                for d in valid_members
                if st_nodes.get(d, {}).get("status", "open") != "proved"
                and nodes[d].get("kind") != "interface"
            ]
            viable_unmet.append(unmet_g)
        if not viable_unmet:
            return True, False, sorted(all_bad_ancs)
        best_unmet = min(viable_unmet, key=len)
        return False, len(best_unmet) == 0, best_unmet

    deps = preds.get(node.get("name", ""), [])
    ancestors = _transitive_ancestors(preds, node.get("name", ""))
    bad_ancs = sorted(ancestors & refuted_nodes)
    if bad_ancs:
        return True, False, bad_ancs
    unmet = [
        d
        for d in deps
        if st_nodes.get(d, {}).get("status", "open") != "proved"
        and nodes[d].get("kind") != "interface"
    ]
    return False, len(unmet) == 0, unmet


def _summarize_or_routes(
    bp: dict[str, Any],
    st_nodes: dict[str, dict[str, Any]] | None = None,
) -> tuple[list[dict[str, Any]], str | None]:
    """Analyze competing derivation routes (AND-OR DAG) and pick the highest-priority feasible route."""
    st = st_nodes or {}
    all_raw = bp.get("nodes", [])
    all_nodes_map = {n["name"]: n for n in all_raw}
    explicit_routes = sorted({r for n in all_raw for r in (n.get("routes") or []) if r and r != "default"})
    routes_to_eval = explicit_routes if explicit_routes else ["default"]
    tgt = bp.get("target", "")
    refuted_set = {nm for nm, info in st.items() if info.get("status") == "refuted"}

    summary: list[dict[str, Any]] = []
    for r in routes_to_eval:
        r_nodes, r_preds, _ = _build_graph(bp, route=None if r == "default" and not explicit_routes else r)
        indeg_r: dict[str, int] = {nm: len(r_preds.get(nm, [])) for nm in r_nodes}
        succs_r: dict[str, list[str]] = defaultdict(list)
        for nm, dps in r_preds.items():
            for d in dps:
                succs_r[d].append(nm)
        q_r = deque([nm for nm, deg in indeg_r.items() if deg == 0])
        order: list[str] = []
        while q_r:
            cur = q_r.popleft()
            order.append(cur)
            for nxt in succs_r.get(cur, []):
                indeg_r[nxt] -= 1
                if indeg_r[nxt] == 0:
                    q_r.append(nxt)
        cycles = [nm for nm, deg in indeg_r.items() if deg > 0]
        missing: list[tuple[str, str]] = []
        for nm, nd in r_nodes.items():
            nd_routes = nd.get("routes", ["default"])
            exclusive_to_r = ("default" not in nd_routes) and (r in nd_routes)
            for d in nd.get("deps", []):
                if d not in all_nodes_map:
                    missing.append((nm, d))
                elif exclusive_to_r and d not in r_nodes:
                    missing.append((nm, d))

        target_exists = tgt in r_nodes
        depth_map: dict[str, int] = {}
        for nm in order:
            ds = [d for d in r_preds.get(nm, []) if d in depth_map]
            depth_map[nm] = (max((depth_map[d] for d in ds), default=0) + 1) if ds else 1
        max_depth = max(depth_map.values(), default=0)
        refuted_nodes = sorted(nm for nm in r_nodes if nm in refuted_set)
        if target_exists and tgt not in refuted_set:
            blocked_tgt, _, _ = _or_deps_status(r_nodes[tgt], r_nodes, r_preds, st, refuted_set)
            target_blocked = blocked_tgt
        else:
            target_blocked = bool(tgt in refuted_set)
        proved_cnt = sum(1 for nm in r_nodes if st.get(nm, {}).get("status") == "proved")
        open_cnt = sum(
            1
            for nm, nd in r_nodes.items()
            if st.get(nm, {}).get("status", "open") != "proved" and nd.get("kind") != "interface"
        )
        valid_r = (not cycles) and (not missing) and target_exists
        feasible = bool(valid_r and not refuted_nodes and not target_blocked)
        summary.append(
            {
                "route": r,
                "valid": valid_r,
                "feasible": feasible,
                "target_blocked": target_blocked,
                "refuted_nodes": refuted_nodes,
                "nodes": len(r_nodes),
                "proved": proved_cnt,
                "remaining_open": open_cnt,
                "max_depth": max_depth,
                "cycles": cycles,
                "missing_deps": [{"node": a, "missing": b} for a, b in missing],
            }
        )

    feasible_routes = [rt for rt in summary if rt["feasible"]]
    feasible_routes.sort(key=lambda rt: (int(rt["remaining_open"]), int(rt["max_depth"]), int(rt["nodes"]), rt["route"]))
    recommended = feasible_routes[0]["route"] if feasible_routes else None
    for rt in summary:
        rt["recommended"] = rt["route"] == recommended
    return summary, recommended


def cmd_validate(args: argparse.Namespace) -> int:
    bp_path = Path(args.blueprint).resolve()
    bp = _load_blueprint(bp_path)
    nodes = {n["name"]: n for n in bp.get("nodes", [])}
    order, cycles, missing = _topo_sort(nodes)
    tgt = bp.get("target", "")
    target_exists = tgt in nodes
    edges = sum(len(n.get("deps", [])) for n in bp.get("nodes", []))

    st_nodes: dict[str, dict[str, Any]] = {}
    st_arg = getattr(args, "status", None)
    st_candidate = Path(st_arg).resolve() if st_arg else (bp_path.parent / "bp_status.json")
    if st_candidate.is_file():
        st_nodes = _load_status(st_candidate).get("nodes", {})

    depth_map: dict[str, int] = {}
    for nm in order:
        ds = [d for d in nodes[nm].get("deps", []) if d in depth_map]
        depth_map[nm] = (max((depth_map[d] for d in ds), default=0) + 1) if ds else 1
    max_depth = max(depth_map.values(), default=0)

    route_summary, recommended_route = _summarize_or_routes(bp, st_nodes=st_nodes)
    multi_route = len(route_summary) > 1
    any_route_feasible = any(rt["feasible"] for rt in route_summary)
    valid = (not cycles) and (not missing) and target_exists
    if args.json:
        print(
            json.dumps(
                {
                    "valid": valid,
                    "any_route_feasible": any_route_feasible,
                    "target": tgt,
                    "target_exists": target_exists,
                    "nodes": len(nodes),
                    "edges": edges,
                    "max_depth": max_depth,
                    "cycles": cycles,
                    "missing_deps": [{"node": a, "missing": b} for a, b in missing],
                    "recommended_route": recommended_route,
                    "routes": route_summary,
                },
                indent=2,
            )
        )
    else:
        print(f"BP_VALID={'yes' if valid else 'no'}")
        print(f"BP_TARGET={tgt}")
        print(f"BP_NODES={len(nodes)}")
        print(f"BP_EDGES={edges}")
        print(f"BP_DEPTH={max_depth}")
        if multi_route:
            print(f"BP_RECOMMENDED_ROUTE={recommended_route or 'none'}")
        if cycles:
            print(f"CYCLES={','.join(cycles)}")
        if missing:
            for a, b in missing:
                print(f"MISSING_DEP={a} -> {b}")
        if not target_exists:
            print(f"MISSING_TARGET={tgt}")
    return 0 if valid else 1


def _transitive_downstream(succs: dict[str, list[str]], start: str) -> set[str]:
    seen: set[str] = set()
    q = deque(succs.get(start, []))
    while q:
        cur = q.popleft()
        if cur not in seen:
            seen.add(cur)
            q.extend(succs.get(cur, []))
    return seen


def _transitive_ancestors(preds: dict[str, list[str]], start: str) -> set[str]:
    seen: set[str] = set()
    q = deque(preds.get(start, []))
    while q:
        cur = q.popleft()
        if cur not in seen:
            seen.add(cur)
            q.extend(preds.get(cur, []))
    return seen


def cmd_frontier(args: argparse.Namespace) -> int:
    bp = _load_blueprint(Path(args.blueprint).resolve())
    st_nodes = _load_status(Path(args.status).resolve()).get("nodes", {})
    route_summary, auto_rec_route = _summarize_or_routes(bp, st_nodes=st_nodes)
    preferred_route = getattr(args, "prefer_route", None) or args.route or auto_rec_route
    rec_nodes: set[str] = set()
    if preferred_route:
        rec_g, _, _ = _build_graph(bp, route=preferred_route if preferred_route != "default" else None)
        rec_nodes = set(rec_g.keys())

    nodes, preds, succs = _build_graph(bp, route=args.route)

    ready: list[dict[str, Any]] = []
    blocked_by_refuted: list[dict[str, Any]] = []
    refuted_nodes = {nm for nm, info in st_nodes.items() if info.get("status") == "refuted"}

    for nm, n in nodes.items():
        cur_st = st_nodes.get(nm, {}).get("status", "open")
        if cur_st in ("proved", "refuted"):
            continue
        is_blocked, is_ready, detail_deps = _or_deps_status(n, nodes, preds, st_nodes, refuted_nodes)
        if is_blocked:
            blocked_by_refuted.append({"name": nm, "refuted_ancestors": detail_deps})
            continue
        deps = preds.get(nm, [])
        if is_ready:
            downstream = _transitive_downstream(succs, nm)
            ready.append(
                {
                    "name": nm,
                    "kind": n.get("kind", "lemma"),
                    "status": cur_st,
                    "impact": len(downstream) + 1,
                    "routes": n.get("routes", ["default"]),
                    "on_recommended_route": (nm in rec_nodes) if rec_nodes else True,
                    "deps": deps,
                    "nl": n.get("proof_sketch", ""),
                }
            )

    ready.sort(key=lambda r: (0 if r["on_recommended_route"] else 1, -int(r["impact"]), r["name"]))
    proved_cnt = sum(1 for nm in nodes if st_nodes.get(nm, {}).get("status") == "proved")

    if args.json:
        print(
            json.dumps(
                {
                    "ok": True,
                    "route": args.route or "all",
                    "recommended_route": preferred_route,
                    "route_summary": route_summary,
                    "proved": proved_cnt,
                    "total": len(nodes),
                    "ready": ready,
                    "refuted": sorted(refuted_nodes),
                    "blocked_by_refuted": blocked_by_refuted,
                },
                indent=2,
                ensure_ascii=False,
            )
        )
    else:
        print(f"Blueprint progress: {proved_cnt}/{len(nodes)} proved (route={args.route or 'all'})")
        if len(route_summary) > 1:
            print(f"RECOMMENDED_ROUTE={preferred_route or 'none'}")
        if ready:
            print("READY FRONTIER (highest downstream impact first):")
            for r in ready:
                rec_tag = "*" if r["on_recommended_route"] else " "
                print(f"  {rec_tag} [{r['impact']}] {r['name']} ({r['kind']}, {r['status']}) — {r['nl'][:80]}")
        else:
            print("READY FRONTIER: none")
        if refuted_nodes:
            print(f"REFUTED: {', '.join(sorted(refuted_nodes))}")
        if blocked_by_refuted:
            for b in blocked_by_refuted:
                print(f"POISONED: {b['name']} <- {','.join(b['refuted_ancestors'])}")
    return 0


def cmd_skeleton(args: argparse.Namespace) -> int:
    bp_path = Path(args.blueprint).resolve()
    bp = _load_blueprint(bp_path)
    st_nodes = _load_status(Path(args.status).resolve()).get("nodes", {})
    nodes, _, _ = _build_graph(bp, route=args.route)
    order, cycles, missing = _topo_sort(nodes)
    if cycles or missing:
        print(f"ERROR: Invalid DAG (cycles={cycles}, missing={missing})", file=sys.stderr)
        return 1

    lines = [bp.get("imports", "import Mathlib").strip()]
    if bp.get("open", "").strip():
        lines.append(f"open {bp['open'].strip()}")
    if bp.get("namespace", "").strip():
        lines.append(f"namespace {bp['namespace'].strip()}")
    lines.append("")

    for nm in order:
        n = nodes[nm]
        cur_st = st_nodes.get(nm, {}).get("status", "open")
        proof = (n.get("monograph_proof") or "").strip()
        is_def = n.get("kind") in DEF_KINDS
        # Keep proved nodes, definitions, and drafted target proofs; emit `sorry` for open/unproved non-target nodes
        use_sorry = False
        if not proof or "sorry" in proof:
            use_sorry = True
        elif not is_def and cur_st != "proved" and nm != bp.get("target"):
            # If user drafted a proof for an open node and explicitly asked to keep drafts, keep it only for target unless empty
            use_sorry = not args.keep_drafts
        lines.append(_emit_node_decl(n, force_sorry=use_sorry))
        lines.append("")

    if bp.get("namespace", "").strip():
        lines.append(f"end {bp['namespace'].strip()}")
        lines.append("")

    code = "\n".join(lines)
    if args.out:
        out_path = Path(args.out).resolve()
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(code, encoding="utf-8")

    compile_res: dict[str, Any] | None = None
    if args.compile:
        req = pf_env.infer_requirements_from_source(bp.get("imports", "")) if args.project is None else None
        host = pf_env.select_host(project=args.project, cwd=bp_path.parent, require=req or None)
        compile_res = pf_env.run_lean_probe(code, Path(host["path"]), timeout=args.timeout)

    if args.json:
        print(
            json.dumps(
                {
                    "ok": True if compile_res is None else compile_res["ok"],
                    "bridge_typechecks": None if compile_res is None else compile_res["ok"],
                    "out": str(Path(args.out).resolve()) if args.out else None,
                    "elapsed_s": compile_res["elapsed_s"] if compile_res else None,
                    "errors": [d["full_message"] for d in compile_res["diagnostics"]["errors"]] if compile_res else [],
                },
                indent=2,
                ensure_ascii=False,
            )
        )
    else:
        if args.out:
            print(f"Wrote skeleton -> {args.out}")
        if compile_res is not None:
            print(f"BRIDGE_TYPECHECKS={'yes' if compile_res['ok'] else 'no'} ({compile_res['elapsed_s']}s)")
            for err in compile_res["diagnostics"]["errors"]:
                print(f"  ERROR: {err['full_message']}")
    return 0 if (compile_res is None or compile_res["ok"]) else 1


def cmd_verify_node(args: argparse.Namespace) -> int:
    bp_path = Path(args.blueprint).resolve()
    st_path = Path(args.status).resolve()
    bp = _load_blueprint(bp_path)
    st_doc = _load_status(st_path)
    st_nodes = st_doc.setdefault("nodes", {})

    all_nodes = {n["name"]: n for n in bp.get("nodes", [])}
    target_nm = args.node
    if target_nm not in all_nodes:
        print(f"ERROR: Node '{target_nm}' not found in blueprint.", file=sys.stderr)
        return 1

    node = all_nodes[target_nm]
    proof_txt = (node.get("monograph_proof") or "").strip()

    # Gather transitive ancestors to preserve type definitions and signatures
    preds = {nm: [d for d in n.get("deps", []) if d in all_nodes] for nm, n in all_nodes.items()}
    ancestors = _transitive_ancestors(preds, target_nm)
    bad_upstream = [
        (nm, st_nodes.get(nm, {}).get("status"))
        for nm in sorted(ancestors)
        if st_nodes.get(nm, {}).get("status") in ("refuted", "blocked")
    ]
    if bad_upstream:
        print(
            f"ERROR: Upstream dependency rejected ({bad_upstream}); cannot verify '{target_nm}'.",
            file=sys.stderr,
        )
        return 1

    cache_path = _cache_path_for(bp_path, getattr(args, "cache_file", None))
    cache_key = _lemma_cache_key(bp, target_nm, all_nodes, ancestors)
    use_cache = bool(getattr(args, "use_cache", False))
    if use_cache:
        cache_doc = _load_lemma_cache(cache_path)
        hit = cache_doc.get("entries", {}).get(cache_key)
        if isinstance(hit, dict) and hit.get("status") == "proved":
            cached_proof = (hit.get("proof") or "").strip()
            if cached_proof and (not proof_txt or proof_txt == cached_proof):
                sh = _sig_hash(node["kind"], node["signature"], node.get("deps", []))
                entry = st_nodes.setdefault(target_nm, {})
                entry.update(
                    {
                        "kind": node["kind"],
                        "routes": node.get("routes", ["default"]),
                        "deps": node.get("deps", []),
                        "signature_hash": sh,
                        "status": "proved",
                        "axioms": "clean",
                        "megatheorem_debt": [],
                        "diagnosis": None,
                        "cached": True,
                    }
                )
                _save_json(st_path, st_doc)
                payload = {
                    "ok": True,
                    "node": target_nm,
                    "status": "proved",
                    "cache_hit": True,
                    "cache_key": cache_key,
                    "elapsed_s": 0.0,
                    "reported_axioms": hit.get("reported_axioms", []),
                    "megatheorem_debt": [],
                    "forbidden_axioms": [],
                    "hydrated_proof": cached_proof if not proof_txt else None,
                    "errors": [],
                }
                if args.json:
                    print(json.dumps(payload, indent=2, ensure_ascii=False))
                else:
                    print(f"NODE [PROVED] {target_nm} (cache_hit={cache_key[:8]})")
                return 0

    if not proof_txt:
        print(f"ERROR: Node '{target_nm}' has an empty proof.", file=sys.stderr)
        return 1

    sub_nodes = {nm: all_nodes[nm] for nm in ancestors | {target_nm}}
    order, cycles, missing = _topo_sort(sub_nodes)
    if cycles or missing:
        print(f"ERROR: Invalid subgraph for '{target_nm}' (cycles={cycles}, missing={missing})", file=sys.stderr)
        return 1

    direct_deps = set(preds[target_nm])
    allowed_dep_axioms: set[str] = set()
    ns = bp.get("namespace", "").strip()

    lines = [bp.get("imports", "import Mathlib").strip()]
    if bp.get("open", "").strip():
        lines.append(f"open {bp['open'].strip()}")
    if ns:
        lines.append(f"namespace {ns}")
    lines.append("")

    def_surf_failures: list[dict[str, Any]] = []
    # Emit definitions with real bodies; emit upstream theorem/lemma ancestors as `private axiom`
    # so `#print axioms <target_nm>` checks BOTH zero `sorry` AND dependency discipline!
    for nm in order:
        if nm == target_nm:
            continue
        anc = all_nodes[nm]
        kind = anc.get("kind", "lemma")
        if kind in DEF_KINDS:
            anc_src = _emit_node_decl(anc, force_sorry=False)
            anc_surf = pf_audit.audit_surface_text(anc_src, filename=f"node:{nm}", allow_sorry=False)
            if not anc_surf["ok"]:
                def_surf_failures.append(anc_surf)
            lines.append(anc_src)
            lines.append("")
        elif nm in direct_deps or anc.get("kind") in THM_KINDS:
            # Ancestors needed only for downstream type signatures or direct deps
            sig = anc.get("signature", "").strip()
            if nm in direct_deps:
                lines.append(f"private axiom {nm} {sig}")
                allowed_dep_axioms.add(f"{ns}.{nm}" if ns else nm)
                allowed_dep_axioms.add(nm)
            else:
                lines.append(f"private axiom {nm} {sig}")
            lines.append("")

    target_decl_src = _emit_node_decl(node, force_sorry=False)
    surf = pf_audit.audit_surface_text(target_decl_src, filename=f"node:{target_nm}", allow_sorry=False)
    adv_flags = pf_audit.audit_adversarial_static(target_decl_src, filename=f"node:{target_nm}")

    lines.append(target_decl_src)
    lines.append("")
    lines.append(f"#print axioms {target_nm}")
    if ns:
        lines.append(f"end {ns}")
    lines.append("")

    req = pf_env.infer_requirements_from_source(bp.get("imports", "")) if args.project is None else None
    host = pf_env.select_host(project=args.project, cwd=bp_path.parent, require=req or None)
    res = pf_env.run_lean_probe("\n".join(lines), Path(host["path"]), timeout=args.timeout)
    diags = res["diagnostics"]

    reported_axioms: set[str] = set()
    found_axiom_info = False
    for info in diags["infos"]:
        msg = info["full_message"]
        m1 = re.search(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", msg)
        if m1 and (m1.group(1) == target_nm or m1.group(1).endswith("." + target_nm)):
            found_axiom_info = True
            reported_axioms = {x.strip() for x in m1.group(2).split(",") if x.strip()}
        else:
            m2 = re.search(r"'([^']+)'\s+does not depend on any axioms", msg)
            if m2 and (m2.group(1) == target_nm or m2.group(1).endswith("." + target_nm)):
                found_axiom_info = True
                reported_axioms = set()

    allow_mega = bool(getattr(args, "allow_megatheorems", False))
    mega_axs = sorted(ax for ax in reported_axioms if ax.endswith(".megatheoremAx") or ax == "megatheoremAx")
    non_mega_extra = sorted((reported_axioms - ALLOWED_AXIOMS - allowed_dep_axioms) - set(mega_axs))
    forbidden_ax = non_mega_extra if allow_mega else sorted(reported_axioms - ALLOWED_AXIOMS - allowed_dep_axioms)
    passed = (
        res["ok"]
        and surf["ok"]
        and not adv_flags
        and not def_surf_failures
        and not diags["has_sorry_warning"]
        and found_axiom_info
        and not forbidden_ax
    )

    sh = _sig_hash(node["kind"], node["signature"], node.get("deps", []))
    entry = st_nodes.setdefault(target_nm, {})
    entry.update(
        {
            "kind": node["kind"],
            "routes": node.get("routes", ["default"]),
            "deps": node.get("deps", []),
            "signature_hash": sh,
            "status": "proved" if passed else "failed",
            "axioms": ("clean" if not mega_axs else "megatheorem_debt") if passed else f"bad:{forbidden_ax}",
            "megatheorem_debt": mega_axs,
            "diagnosis": None if passed else (
                diags["errors"][0]["full_message"][:300]
                if diags["errors"]
                else (
                    f"forbidden axioms={forbidden_ax}"
                    if forbidden_ax
                    else (f"adversarial static flags={adv_flags}" if adv_flags else "surface audit failed")
                )
            ),
        }
    )
    _save_json(st_path, st_doc)
    if passed and not mega_axs and not forbidden_ax:
        cache_doc = _load_lemma_cache(cache_path)
        cache_doc.setdefault("entries", {})[cache_key] = {
            "status": "proved",
            "node": target_nm,
            "kind": node["kind"],
            "signature_hash": sh,
            "proof": proof_txt,
            "reported_axioms": sorted(reported_axioms),
        }
        _save_lemma_cache(cache_path, cache_doc)

    payload = {
        "ok": passed,
        "node": target_nm,
        "status": "proved" if passed else "failed",
        "cache_hit": False,
        "cache_key": cache_key,
        "elapsed_s": res["elapsed_s"],
        "reported_axioms": sorted(reported_axioms),
        "megatheorem_debt": mega_axs,
        "forbidden_axioms": forbidden_ax,
        "surface_audit": surf,
        "adversarial_flags": adv_flags,
        "errors": [d["full_message"] for d in diags["errors"]],
    }
    if args.json:
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        print(f"NODE [{payload['status'].upper()}] {target_nm} ({res['elapsed_s']}s)")
        print(f"  axioms={sorted(reported_axioms)} (forbidden={forbidden_ax})")
        for err in payload["errors"]:
            print(f"  ERROR: {err}")
    return 0 if passed else 1


def cmd_mark_refuted(args: argparse.Namespace) -> int:
    bp = _load_blueprint(Path(args.blueprint).resolve())
    st_path = Path(args.status).resolve()
    st_doc = _load_status(st_path)
    st_nodes = st_doc.setdefault("nodes", {})

    all_nodes = {n["name"]: n for n in bp.get("nodes", [])}
    if args.node not in all_nodes:
        print(f"ERROR: Node '{args.node}' not found in blueprint.", file=sys.stderr)
        return 1
    n = all_nodes[args.node]
    entry = st_nodes.setdefault(args.node, {})
    entry.update(
        {
            "kind": n["kind"],
            "routes": n.get("routes", ["default"]),
            "deps": n.get("deps", []),
            "signature_hash": _sig_hash(n["kind"], n["signature"], n.get("deps", [])),
            "status": "refuted",
            "axioms": None,
            "diagnosis": args.reason,
        }
    )
    _save_json(st_path, st_doc)
    print(f"Marked '{args.node}' as REFUTED: {args.reason}")
    return 0


def cmd_export(args: argparse.Namespace) -> int:
    bp = _load_blueprint(Path(args.blueprint).resolve())
    st_nodes = _load_status(Path(args.status).resolve()).get("nodes", {})
    nodes, _, _ = _build_graph(bp, route=args.route)
    order, cycles, missing = _topo_sort(nodes)
    if cycles or missing:
        print(f"ERROR: Invalid DAG (cycles={cycles}, missing={missing})", file=sys.stderr)
        return 1

    lines = [bp.get("imports", "import Mathlib").strip()]
    if bp.get("open", "").strip():
        lines.append(f"open {bp['open'].strip()}")
    if bp.get("namespace", "").strip():
        lines.append(f"namespace {bp['namespace'].strip()}")
    lines.append("")
    lines.append("/-! Exported by lean4-pathfinder from verified blueprint nodes. -/")
    lines.append("")

    exported: list[str] = []
    skipped: list[str] = []
    for nm in order:
        st = st_nodes.get(nm, {}).get("status", "open")
        n = nodes[nm]
        if st == "proved" or (args.include_defs and n.get("kind") in DEF_KINDS and (n.get("monograph_proof") or "").strip()):
            lines.append(_emit_node_decl(n, force_sorry=False))
            lines.append("")
            exported.append(nm)
        else:
            skipped.append(nm)

    if bp.get("namespace", "").strip():
        lines.append(f"end {bp['namespace'].strip()}")
        lines.append("")

    out_path = Path(args.out).resolve()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(lines), encoding="utf-8")

    if args.json:
        print(json.dumps({"ok": True, "out": str(out_path), "exported": exported, "skipped": skipped}, indent=2))
    else:
        print(f"Exported {len(exported)} node(s) -> {out_path}")
        if skipped:
            print(f"Skipped {len(skipped)} non-proved node(s): {', '.join(skipped)}")
    return 0


def cmd_export_architect(args: argparse.Namespace) -> int:
    bp = _load_blueprint(Path(args.blueprint).resolve())
    st_nodes = _load_status(Path(args.status).resolve()).get("nodes", {})
    nodes, _, _ = _build_graph(bp, route=args.route)
    order, cycles, missing = _topo_sort(nodes)
    if cycles or missing:
        print(f"ERROR: Invalid DAG (cycles={cycles}, missing={missing})", file=sys.stderr)
        return 1

    raw_imports = bp.get("imports", "import Mathlib").strip().splitlines()
    import_lines = [ln.strip() for ln in raw_imports if ln.strip()]
    if not any(re.match(r"^import\s+Architect\b", ln) for ln in import_lines):
        import_lines.append("import Architect")

    lines = list(import_lines)
    if bp.get("open", "").strip():
        lines.append(f"open {bp['open'].strip()}")
    if bp.get("namespace", "").strip():
        lines.append(f"namespace {bp['namespace'].strip()}")
    lines.append("")
    lines.append("/-! Exported by lean4-pathfinder with LeanArchitect @[blueprint] annotations. -/")
    lines.append("")

    exported: list[str] = []
    sorry_nodes: list[str] = []
    for nm in order:
        st = st_nodes.get(nm, {}).get("status", "open")
        n = dict(nodes[nm])
        deps_list = [str(d).strip() for d in n.get("deps", []) if str(d).strip()]
        if deps_list:
            lines.append(f"-- @pf_deps: {', '.join(deps_list)}")
        nl = (n.get("proof_sketch") or "").replace("-/", "- /").strip()
        stmt_attr = f' (statement := /-- {nl} -/)' if nl else ""
        lines.append(f'@[blueprint "bp:{nm}"{stmt_attr}]')
        n["proof_sketch"] = ""
        use_proof = (st in ("proved", "unverified") and bool((n.get("monograph_proof") or "").strip())) or (
            args.include_defs and n.get("kind") in DEF_KINDS and bool((n.get("monograph_proof") or "").strip())
        )
        lines.append(_emit_node_decl(n, force_sorry=not use_proof))
        lines.append("")
        exported.append(nm)
        if not use_proof:
            sorry_nodes.append(nm)

    if bp.get("namespace", "").strip():
        lines.append(f"end {bp['namespace'].strip()}")
        lines.append("")

    out_path = Path(args.out).resolve()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(lines), encoding="utf-8")

    payload: dict[str, Any] = {
        "ok": True,
        "out": str(out_path),
        "exported": exported,
        "sorry_nodes": sorry_nodes,
    }
    if args.compile:
        host = pf_env.select_host(project=args.project, cwd=out_path.parent, require=["architect"])
        res = pf_env.run_lean_probe(out_path, Path(host["path"]), timeout=args.timeout)
        payload.update(
            {
                "ok": bool(res["ok"]),
                "compile_ok": bool(res["ok"]),
                "host": host["path"],
                "elapsed_s": res["elapsed_s"],
                "has_sorry_warning": bool(res["diagnostics"]["has_sorry_warning"]),
                "errors": [d["full_message"] for d in res["diagnostics"]["errors"]],
            }
        )

    if args.json:
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        print(f"Exported {len(exported)} Architect node(s) -> {out_path}")
        if args.compile:
            print(f"Compile: ok={payload['compile_ok']} host={payload.get('host')} ({payload.get('elapsed_s')}s)")
    return 0 if payload["ok"] else 1


def _split_top_level_assign(decl_text: str) -> tuple[str, str]:
    p = b = br = 0
    i = 0
    n = len(decl_text)
    while i < n:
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
        elif p == 0 and b == 0 and br == 0 and decl_text[i : i + 2] == ":=":
            return decl_text[:i].strip(), decl_text[i:].strip()
        i += 1
    return decl_text.strip(), ""


def _split_top_level_where(decl_text: str) -> tuple[str, str]:
    """Split a `structure` declaration at top-level `where` when `:=` is absent."""
    p = b = br = 0
    i = 0
    n = len(decl_text)
    while i < n:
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
        elif p == 0 and b == 0 and br == 0 and re.match(r"where\b", decl_text[i:]):
            if i == 0 or not (decl_text[i - 1].isalnum() or decl_text[i - 1] == "_"):
                return decl_text[:i].strip(), decl_text[i + len("where") :].strip()
        i += 1
    return decl_text.strip(), ""


def _scan_attr_end_line(lines: list[str], start_idx: int) -> int:
    """Return index of the line closing a `@[...]` attribute, skipping strings and nested Lean comments."""
    depth = 0
    in_string = False
    escape = False
    block_depth = 0
    seen_open = False
    n = len(lines)
    for ln_i in range(start_idx, n):
        line = lines[ln_i]
        k = 0
        ln_n = len(line)
        while k < ln_n:
            ch = line[k]
            nxt = line[k + 1] if k + 1 < ln_n else ""
            if block_depth > 0:
                if ch == "/" and nxt == "-":
                    block_depth += 1
                    k += 2
                    continue
                if ch == "-" and nxt == "/":
                    block_depth -= 1
                    k += 2
                    continue
                k += 1
                continue
            if in_string:
                if escape:
                    escape = False
                elif ch == "\\":
                    escape = True
                elif ch == '"':
                    in_string = False
                k += 1
                continue
            if ch == "-" and nxt == "-":
                break
            if ch == "/" and nxt == "-":
                block_depth = 1
                k += 2
                continue
            if ch == '"':
                in_string = True
                k += 1
                continue
            if ch == "[":
                depth += 1
                seen_open = True
            elif ch == "]":
                depth = max(0, depth - 1)
                if seen_open and depth == 0:
                    return ln_i
            k += 1
    return min(start_idx, n - 1)


def cmd_import_architect(args: argparse.Namespace) -> int:
    src_path = Path(args.lean_file).resolve()
    if not src_path.is_file():
        print(f"ERROR: Lean file not found: {src_path}", file=sys.stderr)
        return 1
    text = src_path.read_text(encoding="utf-8")
    lines = text.splitlines()

    import_lines: list[str] = []
    open_ns = ""
    namespace = ""
    for ln in lines:
        s = ln.strip()
        if s.startswith("import ") and not re.match(r"^import\s+Architect\b", s):
            import_lines.append(s)
        elif s.startswith("open ") and not open_ns:
            open_ns = s[len("open ") :].strip()
        elif s.startswith("namespace ") and not namespace:
            namespace = s[len("namespace ") :].strip()

    nodes: list[dict[str, Any]] = []
    status_nodes: dict[str, Any] = {}
    i = 0
    n = len(lines)
    decl_rx = re.compile(
        r"^(?:(?:noncomputable|private|protected)\s+)*(theorem|lemma|def|abbrev|structure)\s+([A-Za-z0-9_\.']+)(.*)$"
    )
    pending_pf_deps: list[str] = []
    while i < n:
        s = lines[i].strip()
        m_pf_deps = re.match(r"^--\s*@pf_deps:\s*(.+)$", s)
        if m_pf_deps:
            pending_pf_deps = [d.strip() for d in m_pf_deps.group(1).split(",") if d.strip()]
            i += 1
            continue
        if not (s.startswith("@[") and "blueprint" in s):
            if s and not s.startswith("--"):
                pending_pf_deps = []
            i += 1
            continue
        end_attr_idx = _scan_attr_end_line(lines, i)
        j = end_attr_idx + 1
        attr_blob = "\n".join(lines[i:j])
        m_stmt = re.search(r"statement\s*:=\s*/--\s*(.*?)\s*-/", attr_blob, flags=re.DOTALL)
        proof_sketch = m_stmt.group(1).strip() if m_stmt else ""

        node_deps = list(pending_pf_deps)
        pending_pf_deps = []
        if not node_deps:
            m_uses = re.search(r"uses\s*:=\s*\[([^\]]*)\]", attr_blob, flags=re.DOTALL)
            if m_uses:
                node_deps = [
                    u.strip().strip('"').strip("'")
                    for u in m_uses.group(1).split(",")
                    if u.strip().strip('"').strip("'")
                ]

        # Skip blank lines to declaration header
        while j < n and not lines[j].strip():
            j += 1
        if j >= n:
            break
        m_decl = decl_rx.match(lines[j].strip())
        if not m_decl:
            i = j
            continue
        kind = m_decl.group(1)
        name = m_decl.group(2)
        decl_buf = [lines[j]]
        k = j + 1
        while k < n:
            ks = lines[k].strip()
            if ks.startswith("@[") or ks.startswith("-- @pf_deps:") or ks.startswith("end ") or ks == "end" or decl_rx.match(ks):
                break
            decl_buf.append(lines[k])
            k += 1
        decl_raw = "\n".join(decl_buf).strip()
        m_head = re.search(rf"\b{kind}\s+{re.escape(name)}\b", decl_raw)
        after_name = decl_raw[m_head.end() :].strip() if m_head else decl_raw
        sig, body = _split_top_level_assign(after_name)
        if not body and kind == "structure":
            sig, body_clean = _split_top_level_where(after_name)
        else:
            body_clean = body[2:].strip() if body.startswith(":=") else body

        surf_res = pf_audit.audit_surface_text(decl_raw, filename=str(src_path), allow_sorry=False)
        forbidden_tokens = [h["token"] for h in surf_res.get("forbidden_hits", [])]
        has_sorry = "sorry" in forbidden_tokens or bool(
            re.search(r"\bsorry\b", pf_audit.strip_comments_and_strings(body_clean))
        )
        non_sorry_bad = any(tok != "sorry" for tok in forbidden_tokens) or bool(surf_res.get("empty_structures"))
        if non_sorry_bad:
            node_status = "rejected"
        elif has_sorry or not body_clean:
            node_status = "open"
        else:
            node_status = "unverified"

        nodes.append(
            {
                "name": name,
                "label": name,
                "kind": kind,
                "routes": ["default"],
                "deps": node_deps,
                "proof_sketch": proof_sketch,
                "signature": sig,
                "monograph_proof": body_clean if node_status in ("proved", "unverified") else "",
            }
        )
        status_nodes[name] = {
            "kind": kind,
            "routes": ["default"],
            "deps": node_deps,
            "signature_hash": _sig_hash(kind, sig, node_deps),
            "status": node_status,
            "verified": False,
            "axioms": None,
            "diagnosis": (
                f"forbidden surface tokens: {forbidden_tokens}"
                if non_sorry_bad
                else ("imported without live verification (--verify omitted)" if node_status == "unverified" else None)
            ),
        }
        i = k

    verified_ok: bool | None = None
    verify_errors: list[str] = []
    if getattr(args, "verify", False):
        req_caps = ["architect"] if re.search(r"^\s*import\s+Architect\b", text, flags=re.M) else None
        host = pf_env.select_host(project=getattr(args, "project", None), cwd=src_path.parent, require=req_caps)
        probe_res = pf_env.run_lean_probe(src_path, Path(host["path"]), timeout=getattr(args, "timeout", 180))
        ax_res = pf_audit.run_axiom_audit(
            [src_path],
            project=getattr(args, "project", None),
            timeout=getattr(args, "timeout", 180),
            require=req_caps,
        )
        adv_flags = pf_audit.audit_adversarial_static(text, str(src_path))
        verified_ok = bool(probe_res["ok"] and ax_res["ok"] and not adv_flags)
        if verified_ok:
            for v in status_nodes.values():
                if v["status"] == "unverified":
                    v["status"] = "proved"
                    v["verified"] = True
                    v["axioms"] = "clean"
                    v["diagnosis"] = None
        else:
            verify_errors.extend(d["full_message"] for d in probe_res["diagnostics"]["errors"])
            for rep in ax_res.get("reports", []):
                verify_errors.extend(rep.get("errors", []))
            for flag in adv_flags:
                verify_errors.append(f"adversarial({flag['kind']}) on {flag['decl']}: {flag['detail']}")
            for v in status_nodes.values():
                if v["status"] == "unverified":
                    v["status"] = "open"
                    v["verified"] = False
                    v["diagnosis"] = "file verification failed"

    bp_path = Path(args.blueprint).resolve()
    st_path = Path(args.status).resolve()
    bp_doc = {
        "target": nodes[-1]["name"] if nodes else "",
        "imports": "\n".join(import_lines) if import_lines else "import Mathlib",
        "open": open_ns,
        "namespace": namespace,
        "nodes": nodes,
    }
    st_doc = {
        "blueprint": str(bp_path),
        "target": bp_doc["target"],
        "imports": bp_doc["imports"],
        "open": open_ns,
        "namespace": namespace,
        "nodes": status_nodes,
    }
    _save_json(bp_path, bp_doc)
    _save_json(st_path, st_doc)
    proved_cnt = sum(1 for v in status_nodes.values() if v["status"] == "proved")
    unverified_cnt = sum(1 for v in status_nodes.values() if v["status"] == "unverified")
    open_cnt = len(status_nodes) - proved_cnt - unverified_cnt
    out_ok = True if verified_ok is None else verified_ok
    if args.json:
        out_payload: dict[str, Any] = {
            "ok": out_ok,
            "nodes": len(nodes),
            "proved": proved_cnt,
            "unverified": unverified_cnt,
            "open": open_cnt,
            "blueprint": str(bp_path),
            "status": str(st_path),
        }
        if verified_ok is not None:
            out_payload["verified"] = verified_ok
            out_payload["verify_errors"] = verify_errors
        print(json.dumps(out_payload, indent=2))
    else:
        print(
            f"Imported {len(nodes)} Architect node(s) "
            f"({proved_cnt} proved, {unverified_cnt} unverified, {open_cnt} open) -> {bp_path.name}"
        )
        for err in verify_errors:
            print(f"  VERIFY_ERROR: {err}", file=sys.stderr)
    return 0 if out_ok else 1


def export_formalization_yaml(
    blueprint_path: Path,
    status_path: Path,
    out_path: Path,
    *,
    project_name: str | None = None,
    description: str | None = None,
    arxiv_id: str | None = None,
) -> dict[str, Any]:
    """Emit a formalization.yaml v0.4 manifest summarizing blueprint proof status & megatheorem debt."""
    bp = _load_blueprint(blueprint_path)
    st_nodes = _load_status(status_path).get("nodes", {}) if status_path.is_file() else {}
    nodes = bp.get("nodes", [])
    imports_txt = str(bp.get("imports", "import Mathlib"))

    proved_cnt = 0
    sorry_cnt = 0
    mega_debt: list[str] = []
    for n in nodes:
        nm = n.get("name", "")
        st = st_nodes.get(nm, {})
        if st.get("status") == "proved":
            proved_cnt += 1
        elif n.get("kind") in THM_KINDS:
            sorry_cnt += 1
        for ax in st.get("megatheorem_debt") or []:
            if ax not in mega_debt:
                mega_debt.append(ax)

    axioms_list = ["propext", "Classical.choice", "Quot.sound", *mega_debt]
    p_name = project_name or (bp.get("namespace") or bp.get("target") or "lean-pathfinder-blueprint")
    desc = description or f"Lean 4 formalization blueprint target `{bp.get('target') or p_name}` ({proved_cnt}/{len(nodes)} nodes proved)."

    related = ['  - id: "https://github.com/leanprover-community/mathlib4"\n    relationship: "builds-on"']
    if "PaperLib" in imports_txt:
        related.append('  - id: "https://github.com/google-deepmind/formal-papers"\n    relationship: "builds-on"')
    if "Physlib" in imports_txt or "QuantumInfo" in imports_txt:
        related.append('  - id: "https://github.com/leanprover-community/physlib"\n    relationship: "builds-on"')
    if "TauCeti" in imports_txt:
        related.append('  - id: "https://github.com/TauCetiProject/TauCeti"\n    relationship: "builds-on"')

    def _y_esc(s: str) -> str:
        return s.replace("\\", "\\\\").replace('"', '\\"')

    yaml_lines = [
        '# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json',
        'version: "v0.4"',
        "",
        "project:",
        f'  name: "{_y_esc(p_name)}"',
        f'  description: "{_y_esc(desc)}"',
        '  authors:',
        '    - "lean4-pathfinder"',
        '  license: "Apache-2.0"',
        "",
    ]
    if arxiv_id:
        yaml_lines.extend([
            "sources:",
            f'  - title: "{_y_esc(desc)}"',
            f'    id: "https://arxiv.org/abs/{_y_esc(arxiv_id)}"',
            '    type: "article"',
            '    relationship: "formalizes"',
            f'    arxiv: "{_y_esc(arxiv_id)}"',
            "",
        ])
    yaml_lines.extend([
        "related_formalizations:",
        *related,
        "",
        "status:",
        "  axioms:",
        *[f'    - "{_y_esc(a)}"' for a in axioms_list],
        f"  sorry_count: {sorry_cnt}",
        "  sorry_in_definitions: 0",
        f"  total_nodes: {len(nodes)}",
        f"  proved_nodes: {proved_cnt}",
        "  megatheorems:",
        *([f'    - "{_y_esc(m)}"' for m in mega_debt] if mega_debt else ["    []"]),
    ])
    # Fix YAML empty list formatting if mega_debt empty
    if not mega_debt:
        yaml_lines[-2] = "  megatheorems: []"
        yaml_lines.pop()

    out_fp = out_path.resolve()
    out_fp.parent.mkdir(parents=True, exist_ok=True)
    out_fp.write_text("\n".join(yaml_lines) + "\n", encoding="utf-8")
    return {
        "ok": True,
        "out": str(out_fp),
        "project": p_name,
        "total_nodes": len(nodes),
        "proved_nodes": proved_cnt,
        "sorry_count": sorry_cnt,
        "axioms": axioms_list,
        "megatheorems": mega_debt,
    }


def cmd_export_formalization_yaml(args: argparse.Namespace) -> int:
    res = export_formalization_yaml(
        Path(args.blueprint).resolve(),
        Path(args.status).resolve(),
        Path(args.out).resolve(),
        project_name=args.name,
        description=args.description,
        arxiv_id=args.arxiv,
    )
    if args.json:
        print(json.dumps(res, indent=2, ensure_ascii=False))
    else:
        print(f"Exported formalization.yaml v0.4 ({res['proved_nodes']}/{res['total_nodes']} proved) -> {res['out']}")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="pf_blueprint.py",
        description="Manage Lean 4 pathfinding `.sketch` files, blueprint DAGs, skeletons, and isolated node proofs.",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_parse = sub.add_parser("parse", help="Compile a `.sketch` file into `blueprint.json` + `bp_status.json`.")
    p_parse.add_argument("sketch", help="Input `.sketch` file.")
    p_parse.add_argument("--blueprint", default="blueprint.json")
    p_parse.add_argument("--status", default="bp_status.json")
    p_parse.add_argument("--json", action="store_true")

    p_val = sub.add_parser("validate", help="Validate DAG acyclicity, edges, and target reachability.")
    p_val.add_argument("--blueprint", default="blueprint.json")
    p_val.add_argument("--status", default=None)
    p_val.add_argument("--json", action="store_true")

    p_fr = sub.add_parser("frontier", help="Show ready unproved frontier ranked by downstream impact.")
    p_fr.add_argument("--blueprint", default="blueprint.json")
    p_fr.add_argument("--status", default="bp_status.json")
    p_fr.add_argument("--route", default=None)
    p_fr.add_argument("--prefer-route", default=None)
    p_fr.add_argument("--json", action="store_true")

    p_sk = sub.add_parser("skeleton", help="Emit top-down `sorry`-bridge Lean file and optionally typecheck it.")
    p_sk.add_argument("--blueprint", default="blueprint.json")
    p_sk.add_argument("--status", default="bp_status.json")
    p_sk.add_argument("--route", default=None)
    p_sk.add_argument("--out", default=None)
    p_sk.add_argument("--keep-drafts", action="store_true", help="Keep non-target proof drafts instead of `sorry`.")
    p_sk.add_argument("--compile", action="store_true", help="Run `lake env lean` on the skeleton bridge.")
    p_sk.add_argument("--project", default=None)
    p_sk.add_argument("--timeout", type=int, default=180)
    p_sk.add_argument("--json", action="store_true")

    p_vn = sub.add_parser("verify-node", help="Verify one blueprint node in isolation against declared `deps` only.")
    p_vn.add_argument("node", help="Node name to verify.")
    p_vn.add_argument("--blueprint", default="blueprint.json")
    p_vn.add_argument("--status", default="bp_status.json")
    p_vn.add_argument("--project", default=None)
    p_vn.add_argument("--allow-megatheorems", action="store_true", help="Permit PaperLib *.megatheoremAx during draft pathfinding and record as debt.")
    p_vn.add_argument("--use-cache", action="store_true", help="Reuse or hydrate previously verified pure node proofs from .pf_lemma_cache.json.")
    p_vn.add_argument("--cache-file", default=None)
    p_vn.add_argument("--timeout", type=int, default=180)
    p_vn.add_argument("--json", action="store_true")

    p_ref = sub.add_parser("mark-refuted", help="Mark a node refuted (by counterexample) and poison downstream dependents.")
    p_ref.add_argument("node")
    p_ref.add_argument("--reason", required=True)
    p_ref.add_argument("--blueprint", default="blueprint.json")
    p_ref.add_argument("--status", default="bp_status.json")

    p_exp = sub.add_parser("export", help="Export all proved nodes in topological order into a clean `.lean` module.")
    p_exp.add_argument("--blueprint", default="blueprint.json")
    p_exp.add_argument("--status", default="bp_status.json")
    p_exp.add_argument("--route", default=None)
    p_exp.add_argument("--out", default="Exported.lean")
    p_exp.add_argument("--include-defs", action="store_true", help="Include drafted `def`/`structure` nodes.")
    p_exp.add_argument("--json", action="store_true")

    p_ea = sub.add_parser("export-architect", help="Export blueprint nodes with LeanArchitect `@[blueprint]` annotations.")
    p_ea.add_argument("--blueprint", default="blueprint.json")
    p_ea.add_argument("--status", default="bp_status.json")
    p_ea.add_argument("--route", default=None)
    p_ea.add_argument("--out", default="ArchitectBlueprint.lean")
    p_ea.add_argument("--include-defs", action="store_true")
    p_ea.add_argument("--compile", action="store_true")
    p_ea.add_argument("--project", default=None)
    p_ea.add_argument("--timeout", type=int, default=180)
    p_ea.add_argument("--json", action="store_true")

    p_ia = sub.add_parser("import-architect", help="Import `@[blueprint]` declarations from a Lean file into `blueprint.json` + `bp_status.json`.")
    p_ia.add_argument("lean_file")
    p_ia.add_argument("--blueprint", default="blueprint.json")
    p_ia.add_argument("--status", default="bp_status.json")
    p_ia.add_argument("--verify", action="store_true", help="Compile and axiom-audit the Lean file before marking nodes proved.")
    p_ia.add_argument("--project", default=None)
    p_ia.add_argument("--timeout", type=int, default=180)
    p_ia.add_argument("--json", action="store_true")

    p_fy = sub.add_parser("export-formalization-yaml", help="Export schema-compliant formalization.yaml (v0.4) manifest.")
    p_fy.add_argument("--blueprint", default="blueprint.json")
    p_fy.add_argument("--status", default="bp_status.json")
    p_fy.add_argument("--out", default="formalization.yaml")
    p_fy.add_argument("--name", default=None)
    p_fy.add_argument("--description", default=None)
    p_fy.add_argument("--arxiv", default=None)
    p_fy.add_argument("--json", action="store_true")

    args = parser.parse_args(argv)
    if args.cmd == "parse":
        return cmd_parse(args)
    if args.cmd == "validate":
        return cmd_validate(args)
    if args.cmd == "frontier":
        return cmd_frontier(args)
    if args.cmd == "skeleton":
        return cmd_skeleton(args)
    if args.cmd == "verify-node":
        return cmd_verify_node(args)
    if args.cmd == "mark-refuted":
        return cmd_mark_refuted(args)
    if args.cmd == "export":
        return cmd_export(args)
    if args.cmd == "export-architect":
        return cmd_export_architect(args)
    if args.cmd == "import-architect":
        return cmd_import_architect(args)
    if args.cmd == "export-formalization-yaml":
        return cmd_export_formalization_yaml(args)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
