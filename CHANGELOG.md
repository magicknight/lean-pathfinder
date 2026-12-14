# Lean 4 Pathfinder Changelog

## `v4.1.0` — `fp_read_api`, Tiered Global Scout, `axiom-axle v1.10.0` Cross-Version Slicer/Porter, `LEAP` Caching & Fresh Reviewer

- **Proof-Stripped API Reader, Builtin Fallback & Prefix Boundary Fix ([`pf_fp_index.py`](./skills/lean4-pathfinder/scripts/pf_fp_index.py), [`pf_fp_mcp.py`](./skills/lean4-pathfinder/scripts/pf_fp_mcp.py))**:
  - Wrapped DeepMind `formal-papers/scripts/read_lean.py` into `read_lean_api` (`read-api` CLI + `fp_read_api` MCP tool) with a zero-dependency pure-Python `_builtin_strip_lean_api` fallback when `formal-papers` is not checked out locally, fixing the `/formal-papers` vs `/formal-papers-corpus` path prefix check with boundary-safe `_is_within_dir`.
  - Measured across 10 real multi-declaration Lean files (`PaperLib`, `formal-papers-corpus`, `openai-math`): **`85.46%` total byte savings** (`798,016 B -> 116,020 B`, median `82.05%`, mean `185.98 ms`).
- **Tiered Global Scout, Disambiguation & Structural Reranking (`pf_fp_index.py`, `pf_fp_mcp.py`)**:
  - Added L1/L2/L3 reuse tier classification (`_tier_for_layer`: `L1_DIRECT_IMPORT`, `L2_SLICE_SAME_TOOLCHAIN`, `L3_PORT_CROSS_TOOLCHAIN`), word-boundary math query disambiguation (`_expand_math_query`, preventing `IntegralLattice` from expanding `integral`), O(N) expression-tree alpha-invariant WL structural reranking (`_parse_sig_structure`, `_structural_similarity`, bounded `LIMIT 80`), and `global_premise_scout` / `fp_global_scout`.
  - 15-query live `fp_unified.sqlite` benchmark: `bm25` `Recall@10 = 1.0000` (`p50 = 18.03 ms`, `p95 = 103.46 ms`); `structural` `Recall@5 = 0.9333`, `MRR = 0.9333` (`p50 = 18.72 ms`, `p95 = 103.43 ms`) — promotes goal-matching inequality lemmas on formal goal queries while bare prose queries benefit from pure BM25.
- **Offline BFS + `axiom-axle v1.10.0` Slicer & Cross-Version Porter ([`pf_slice.py`](./skills/lean4-pathfinder/scripts/pf_slice.py), `pf_fp_mcp.py`)**:
  - Integrated `axiom-axle==1.10.0` in an isolated prover virtualenv alongside `lean-lsp-mcp v0.33.0`, and built `pf_slice.py` (`slice`, `port`) + `fp_slice_decl` (expanding `pf-formal-papers-mcp` to **8** Python 3.10+-compatible tools) with missing `.olean` import pruning, `OAI` `v4.34.1 -> Mathlib v4.36.0` rewrites, `pf_repair`, and live `CollectAxioms` verification.
  - 6-target live port benchmark: **`5/6` (`83.33%`)** compiled & axiom-pure (`PaperLib` `2/2`, `Paper` `2/2`, `OAI.ComplexCancellation.BezoutFrame.exists_frame` `v4.34.1 -> v4.36.0` in `8.36s`; `Bundle.inclusion_π` failed on external sibling namespace `Determinant`).
- **`LEAP` AND–OR Blueprints, `.pf_lemma_cache.json` & `FORALL-LEAN-AGENT` Fresh Reviewer ([`pf_blueprint.py`](./skills/lean4-pathfinder/scripts/pf_blueprint.py), [`pf_audit.py`](./skills/lean4-pathfinder/scripts/pf_audit.py))**:
  - Added `_summarize_or_routes` and `_or_deps_status` for multi-route `routes`/`or_deps` ranking (`validate`, `frontier --prefer-route`) and content-addressed `.pf_lemma_cache.json` (`verify-node --use-cache` skip + empty-proof hydration).
  - Added `build_fresh_review_packet` & `pf_audit.py review-packet` combining proof-stripped API view, surface/static/`CollectAxioms`/`baseline` audits, `comparator` availability check, and a 5-point Illusion-of-Rigor prompt.
- **Open-Source Packaging, Standalone Cold-Start Mode & Verification ([`pyproject.toml`](./pyproject.toml), [`LICENSE`](./LICENSE), [`examples/`](./examples))**:
  - Added `Apache-2.0` license, zero-dependency `pyproject.toml` exposing 11 `pf-*` CLI/MCP entrypoints, cross-platform Linux/macOS/Windows process-tree & test support, `.olean`-free SQLite FTS5 `pf-scout search`, `pf-audit adversarial --no-live-axioms`, runnable offline [`examples/`](./examples) (including `cas2lean_certificate_demo.lean`), and GitHub Actions CI.
  - [`tests/test_pathfinder.py`](./tests/test_pathfinder.py) passes **`27/27`** (`20` zero-dependency offline unit/FTS5/MCP/slicer/audit tests in `~2.5s` across Linux/macOS/Windows + `7` live Lean 4.36 / full-corpus integration tests).

## `v4.0.0` — DeepMind `formal-papers` 5.0M-Decl PURE RAG, `pf-formal-papers-mcp`, Dual-Host Routing & Isolated `.olean` Kernel Lock

- **Unified 7-Layer SQLite FTS5 Search & RAG ([`pf_fp_index.py`](./skills/lean4-pathfinder/scripts/pf_fp_index.py), [`pf_scout.py`](./skills/lean4-pathfinder/scripts/pf_scout.py))**:
  - Ingested `google-deepmind/formal-papers` (`PaperLib`, `TauCeti`, `Cslib`, `CslibFrontier`) plus all 42 period repositories (`formal-papers-corpus`) and native `horizon_decl_index.tsv` (`2.1 GB`, `4,389,235` public declarations).
  - Built compact `5.9 GB` `fp_unified.sqlite` indexing **`5,007,964` declarations** across 7 layers (`PaperLib`: `3,630,767`, `Paper`: `605,302`, `TauCeti`: `367,591`, `Mathlib`: `239,495`, `CslibFrontier`: `146,840`, `Physlib`: `13,409`, `Cslib`: `4,560`), **`24,223` formalized papers** (`23,846` `PURE`, `343` `MEGATHEOREM_COROLLARY`, `34` `MEGATHEOREM`), and **`815,722` `PURE` proof patterns** (`1,431` tainted `PaperLib` modules & `49,960` transitive corollaries tagged and isolated).
  - Added query-side FTS5 optimizations (`_FTS_ENGLISH_STOPWORDS`, `_FTS_LOW_INFO_TOKENS`, `drop_common`, longest-first single-identifier term ordering, skip `OR` when `AND` finds exact hits, bounded `OR` subquery), cutting tail latencies from ~1s to **`p50 = 6.35 ms` / `p95 = 18.91 ms`**.
  - Added `pf_scout.py` commands `papers`, `proofs`, `megatheorems`, `paper-info`, and `paperlib-native`.
- **5-Tool `formal-papers` Stdio MCP Server ([`pf_fp_mcp.py`](./skills/lean4-pathfinder/scripts/pf_fp_mcp.py), [`bin/pf-formal-papers-mcp`](./bin/pf-formal-papers-mcp), [`mcp_config.json`](./mcp_config.json))**:
  - Exposes `fp_search_decls`, `fp_search_papers`, `fp_search_proofs`, `fp_megatheorems`, and `fp_paper_detail` over JSON-RPC 2.0 (`serverInfo.version = "4.0.0"`).
- **Dual-Host Lean `v4.36.0` Discovery ([`pf_env.py`](./skills/lean4-pathfinder/scripts/pf_env.py))**:
  - Preserves clean primary `Mathlib`/`Physlib` verification hubs while automatically routing `--require paperlib|tauceti|cslib|cslib_frontier` workloads to `formal-papers` with `LAKE_CACHE_DIR` awareness.
- **Lean 4.36 `module` / `public section` / `noncomputable section` Support & RAG Repair ([`pf_probe.py`](./skills/lean4-pathfinder/scripts/pf_probe.py), [`pf_repair.py`](./skills/lean4-pathfinder/scripts/pf_repair.py), [`pf_blueprint.py`](./skills/lean4-pathfinder/scripts/pf_blueprint.py))**:
  - Updated `SECTION_RE`, private-declaration exclusion, and `_prepare_snippet_code` in `pf_probe.py` so `prelude`/`module`/`public import`/`meta import` headers stay valid without `import Mathlib` prepended before `module`.
  - Extended `pf_repair.py` with `module`/`public import`-aware `_splice_imports`, Strategy B2 `PURE` RAG tactic probing filtered against target leakage (`exclude_full_name`/`exclude_module`), local `def`-unfolding candidates, and `#print axioms _root_.{d}`.
  - Added `--allow-megatheorems` draft tracking and `export-formalization-yaml` (`formalization.yaml v0.4`) in `pf_blueprint.py`.
- **Fail-Closed Purity Gates & Isolated `.olean` Baseline Lock ([`pf_audit.py`](./skills/lean4-pathfinder/scripts/pf_audit.py))**:
  - Blocked `import all`, `@[init]`/`@[builtin_init]`, and `*.megatheoremAx` by default across surface and live `CollectAxioms` audits (with explicit `--allow-megatheorems` draft mode).
  - Replaced `namespace _PFBase`/`namespace _PFCand` wrapping in `audit_kernel_baseline` with parallel isolated `PFTarget.olean` compilation + hybrid `importModules` (`searchPathRef.set` for `module` `.olean.private`) / `Lean.readModuleData` loading + `Lean.Kernel.isDefEq` comparison, eliminating namespace shadowing bugs and supporting `def` body locking.
- **Verification**: Full pytest suite [`tests/test_pathfinder.py`](./tests/test_pathfinder.py) passes `17/17` (`104.28s`).

## Batch 3 & Batch 4 (`751eb3f`, `f978890`, `d08671b`) — Security & Reliability Hardening
- Hardened timeout process-group cleanup (`os.killpg`), multiline char/comment scanning, vacuity probing, header/def preservation across `pf_env.py`, `pf_audit.py`, `pf_probe.py`, `pf_repair.py`, `pf_blueprint.py`, and `pf_scout.py`.
- Added warm Lean REPL client integration, Stage-2 repair fallback, `lake check` integration, and pytest markers (`unit`, `slow`, `live_lean`, `mcp`).

## `v3.0.0` (`8af7cf3`) — Initial Antigravity Plugin Release
- Initialized `lean-pathfinder` `v3.0.0` plugin with `pf_repair.py`, bidirectional `LeanArchitect` `@[blueprint]` DAG sync, `pf_audit.py adversarial`, and warm `lean-lsp` / `lean-explore` MCP server wrappers.
