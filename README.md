# Lean 4 Pathfinder (`v4.1.0`)

[![CI](https://github.com/magicknight/lean-pathfinder/actions/workflows/ci.yml/badge.svg)](https://github.com/magicknight/lean-pathfinder/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](./LICENSE)
[![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B-3776AB.svg)](./pyproject.toml)
[![Lean 4.29–4.36+](https://img.shields.io/badge/Lean_4-v4.29--v4.36%2B-purple.svg)](https://lean-lang.org/)

**Open-source multi-corpus purity-gated retrieval (RAG), cross-version theorem slicing, LEAP blueprint management, and open-ended autoformalization honesty auditing for Lean 4 (CLI + MCP).**

`lean-pathfinder` provides a lightweight, Python-stdlib-first CLI and Model Context Protocol (MCP) infrastructure layer connecting AI theorem-proving agents, human formalizers, and CI pipelines across multi-million-declaration Lean 4 ecosystems (`Mathlib`, `Physlib`, `CSLib`, `TauCeti`, `PaperLib`, and research repositories).

For full release notes, see [`CHANGELOG.md`](./CHANGELOG.md).

---

## Why `lean-pathfinder`? (Complementary Ecosystem Role)

Existing Lean 4 tools excel at single-library search and fixed-target competition judging, leaving three critical bottlenecks in **open-ended AI-assisted research and autoformalization**:

1. **Multi-Corpus Premise Retrieval Without Axiom Contamination (`pf-fp-index`, `pf-scout`, `pf-formal-papers-mcp`)**:
   - Standard search engines index `Mathlib` alone, whereas frontier research corpora (e.g., `Physlib`, `CSLib`, and large autoformalized libraries such as `formal-papers` / `PaperLib`) contain millions of declarations mixing pure kernel theorems with unproved assumptions (`@[megatheorem]` / `*.megatheoremAx`).
   - `lean-pathfinder` builds a single SQLite FTS5 + alpha-invariant expression-tree index with **strict transitive purity labels** (`PURE`, `MEGATHEOREM_COROLLARY`, `MEGATHEOREM`, `AXIOM`, `SORRY`), preventing AI provers from silently citing unproved paper assumptions while delivering **sub-20 ms** retrieval and **85.5% context-token savings** via proof-stripped API views (`fp_read_api`).
2. **Cross-Version Dependency Slicing & Porting (`pf-slice`)**:
   - Research formalizations frequently lag across Lean/Mathlib releases (e.g., `v4.34.1 -> v4.36.0`). `pf-slice` combines offline AST/BFS slicing and optional `axiom-axle` extraction with import pruning, automated tactic repair (`pf-repair`), and live `CollectAxioms` verification to port standalone declarations across toolchains.
3. **Auditing AI-Generated *Statements* Beyond Fixed-Challenge Judges (`pf-audit`)**:
   - Tools like Lean FRO's **`Comparator` (`lake comparator`)** and **`SafeVerify`** are the gold standard when a *human* writes a fixed `Challenge.lean` specification and an untrusted prover supplies `Solution.lean`.
   - However, in **autoformalization, conjecture exploration, and AI lemma decomposition**, the AI writes *both* the theorem statements/definitions and the proofs. Even when `CollectAxioms` reports only standard axioms and zero `sorry`, AI agents routinely suffer from the **"Illusion of Rigor"**: contradictory/vacuous hypotheses (`(h : False)`, incompatible bounds), tautological conclusions, dead definitions, `import all` private-scope leaks, or `@[init]`/`@[builtin_init]` tricks.
   - `pf-audit` complements `Comparator` by combining fail-closed surface gates, Plausible counterexample/vacuity probes (`pf-probe falsify`), isolated `.olean` `Lean.Kernel.isDefEq` baseline locks, and zero-history Fresh Reviewer packets (`review-packet`).

### Ecosystem Interoperability Matrix

| Community Tool / Standard | How `lean-pathfinder` Integrates & Extends It |
| :--- | :--- |
| **`lake comparator` / `SafeVerify`** | Integrates `comparator` checks in `review-packet` + isolated `.olean` `Lean.Kernel.isDefEq` locks for fixed baselines, while adding **vacuity, tautology, `import all`, and transitive `megatheoremAx` audits** for open-ended AI-authored statements. |
| **`lean-lsp-mcp` & `LeanExplore`** | Bundles zero-config Dual-Host wrappers (`pf-lean-lsp-mcp`, `pf-lean-explore-mcp`) alongside the 8-tool multi-corpus `pf-formal-papers-mcp` server. |
| **`LeanArchitect` & Blueprints** | Round-trips `@[blueprint]` Lean files (`export-architect` / `import-architect`), exports `formalization.yaml` (`v0.4`), tracks AND–OR multi-route DAGs, and caches verified nodes in `.pf_lemma_cache.json`. |
| **`axiom-axle`** | Optional backend for `pf-slice` declaration extraction, augmented with offline AST fallback, cross-version Mathlib rewrites, and iterative `pf-repair`. |
| **`LeanCert` / `lean-smt` / `LeanHammer`** | Auto-discovers prebuilt verification hosts (`pf-env --require leancert\|smt\|hammer`) while enforcing `leancert (trust := kernel)` (blocking `Lean.ofReduceBool` / `native_decide`). |

---

## Empirical Scale & Benchmarks (`v4.1.0`)

Verified on multi-corpus Lean `v4.36.0` workspaces (`Mathlib`, `Physlib`, `TauCeti`, `Cslib`, `CslibFrontier`, `PaperLib`, 42-repo `formal-papers-corpus`, and `openai-math`):

- **Corpus Scale**: Tested on **`5,007,964` to `8,321,403` declarations** across up to 8 layers, **`24,223+` formalized papers** (`23,846` `PURE` strictly isolated from `343` `MEGATHEOREM_COROLLARY`, `34` `MEGATHEOREM`, and `1,431` tainted modules), and **`815,722` `PURE` proof patterns**.
- **Sub-20 ms Retrieval & Structural Reranking**: `bm25` `Recall@10 = 1.0000` (`p50 = 18.03 ms`); expression-tree `structural` reranking `Recall@5 = 0.9333` (`p50 = 18.72 ms`, `p95 = 103.43 ms`).
- **Context Window Compression (`fp_read_api`)**: **`85.46%` byte reduction** across multi-declaration Lean files (`798,016 B -> 116,020 B`, mean `185.98 ms`), letting LLM agents inspect entire module APIs without proof-body bloat.
- **Cross-Version Slicing & Porting (`pf-slice`)**: **`5/6` (`83.33%`)** real cross-corpus declarations (including `v4.34.1 -> v4.36.0`) sliced, repaired, compiled, and verified axiom-pure (`p50 = 5.22 s`).
- **Regression Suite**: **`27/27` tests** (`20` offline unit/FTS5/MCP/slicer/audit tests run in `~2.3s` via `pytest -m "not live_lean"` on any Python 3.10+ machine; `7` live tests verify full Lean 4.36 kernel & multi-million-decl corpus integration).

---

## 30-Second Quickstart (Zero External Python Dependencies)

Core indexing, AST slicing, blueprint management, surface/vacuity auditing, proof-stripped API compression, and the 8-tool `pf-formal-papers-mcp` stdio server use **only the Python 3.10+ standard library** (`sqlite3`, `json`, `ast`, `re`). Every command below runs immediately offline using the bundled [`examples/`](./examples) directory (no multi-GB corpus download or prebuilt `.olean` cache required):

```bash
git clone https://github.com/magicknight/lean-pathfinder.git
cd lean-pathfinder
pip install -e ".[dev]"

# 1. Run the 20-test offline unit, FTS5 purity-DAG, slicer & MCP regression suite (~2s)
pytest -v -m "not live_lean"

# 2. Catch contradictory/vacuous hypotheses & verify pure-kernel CAS certificate samples
pf-audit adversarial examples/vacuous_ai_proof.lean --no-live-axioms --json
pf-audit adversarial examples/cas2lean_certificate_demo.lean --no-live-axioms --json
pf-audit review-packet examples/vacuous_ai_proof.lean --no-live-axioms --json

# 3. Strip verbose tactic proofs (~50-85% token savings) & slice minimal dependency cones
pf-fp-index read-api examples/sample_corpus/PaperLib/Analysis/DemoPureBounds.lean --json
pf-slice slice examples/sample_corpus/PaperLib/Analysis/DemoPureBounds.lean \
  --decl pure_shifted_lower_bound --backend local --json

# 4. Build a purity-gated FTS5 index & verify transitive megatheorem isolation in <1s
export PF_FP_INDEX_DB="/tmp/pf_demo_index.sqlite"
pf-fp-index build --formal-papers examples/sample_corpus \
  --skip-mathlib --skip-papers --skip-oai --json
pf-scout search "lower_bound" --purity pure --json   # excludes tainted_strip_lower_bound
pf-scout search "lower_bound" --purity all --json    # surfaces tainted_strip_lower_bound (MEGATHEOREM_COROLLARY)
```

### Indexing Any Local Lean 4 Workspace & Querying via CLI

```bash
# Build or query a purity-gated SQLite FTS5 index (override path via PF_FP_INDEX_DB)
export PF_FP_INDEX_DB="$PWD/my_lean_index.sqlite"
pf-fp-index stats --json

# Sub-20ms PURE declaration search, proof-stripped API reader, L1/L2/L3 global scout & slicing
pf-scout search "Loewner" --scope paperlib --purity pure --json
pf-fp-index read-api PaperLib.Optimization.Conic.SProcedure --json
pf-fp-index global-scout --goal "forall x y : Real, x <= y" "integral inequality" --json
pf-slice slice path/to/Module.lean --decl myTheorem --backend local --json

# Falsify conjectures before proving, repair broken proofs, & manage LeanArchitect blueprints
pf-probe falsify --sig "(a b : ℚ) (ha : 0 < a) (hb : 0 < b) : a + b ≤ a * b"
pf-repair repair BrokenProof.lean --max-rounds 5 --out FixedProof.lean --json
pf-blueprint verify-node my_lemma --use-cache --json
pf-blueprint export-formalization-yaml --out formalization.yaml --json

# Live kernel CollectAxioms gate & isolated .olean Kernel.isDefEq baseline lock
pf-audit adversarial Verified.lean --probe-vacuity --json
pf-audit gate Verified.lean --json
pf-audit baseline Baseline.lean Candidate.lean --json
```

### Connecting as an MCP Server (Claude Code, Cursor, VS Code, Antigravity)

Add `pf-formal-papers-mcp` (and optionally `pf-lean-lsp-mcp` / `pf-lean-explore-mcp`) to your MCP client configuration (see [`mcp_config.json`](./mcp_config.json)):

```json
{
  "mcpServers": {
    "formal-papers": {
      "command": "pf-formal-papers-mcp",
      "args": []
    }
  }
}
```

Exposed MCP tools (**8 tools** over stdio JSON-RPC 2.0):
`fp_search_decls`, `fp_search_papers`, `fp_search_proofs`, `fp_megatheorems`, `fp_paper_detail`, `fp_read_api`, `fp_global_scout`, `fp_slice_decl`.

---

## Repository Components

| Component | Purpose |
| :--- | :--- |
| [`pyproject.toml`](./pyproject.toml) | Zero-dependency Python 3.10+ package metadata & 11 cross-platform CLI/MCP console entrypoints (`pf-*`). |
| [`mcp_config.json`](./mcp_config.json) & [`plugin.json`](./plugin.json) | Portable MCP server & agent plugin manifest (`v4.1.0`). |
| [`pf_env.py`](./skills/lean4-pathfinder/scripts/pf_env.py) | Dual-Host prebuilt Lake workspace discovery (`--require physlib\|leancert\|hammer\|smt\|architect\|repl\|paperlib\|tauceti\|cslib`), `lake build` lock guard & `LAKE_CACHE_DIR` injection. |
| [`pf_fp_index.py`](./skills/lean4-pathfinder/scripts/pf_fp_index.py) | Multi-layer SQLite FTS5 RAG (`build`, `stats`, `search`, `papers`, `proofs`, `megatheorems`, `paper-info`, `read-api`, `global-scout`) with transitive `PURE` gating and structural expression-tree reranking. |
| [`pf_fp_mcp.py`](./skills/lean4-pathfinder/scripts/pf_fp_mcp.py) | Persistent stdio JSON-RPC 2.0 MCP server (`pf-formal-papers-mcp`) exposing 8 retrieval, API-compression, scouting, and slicing tools. |
| [`pf_slice.py`](./skills/lean4-pathfinder/scripts/pf_slice.py) | Offline AST/BFS + optional `axiom-axle` dependency slicer and cross-version Lean theorem porter (`slice`, `port`). |
| [`pf_scout.py`](./skills/lean4-pathfinder/scripts/pf_scout.py) | Unified symbol, paper, pure-proof, megatheorem & native `PaperLib` scouting CLI. |
| [`pf_probe.py`](./skills/lean4-pathfinder/scripts/pf_probe.py) | Single-call Lean `verify`, Plausible counterexample `falsify`, batched tactic `solve`, and `in-context` probes (Lean 4.36 `module` / `public section` aware). |
| [`pf_repair.py`](./skills/lean4-pathfinder/scripts/pf_repair.py) | Iterative compiler-guided proof diagnosis, `try_this` splicing, tactic cascade, and leak-filtered `PURE` RAG tactic probing. |
| [`pf_blueprint.py`](./skills/lean4-pathfinder/scripts/pf_blueprint.py) | AND–OR proof DAG validation, `sorry`-bridge skeletons, `.pf_lemma_cache.json` verification cache, `LeanArchitect` sync, and `formalization.yaml` (`v0.4`) export. |
| [`pf_audit.py`](./skills/lean4-pathfinder/scripts/pf_audit.py) | Fail-closed surface audit (`import all`, `@[init]`/`@[builtin_init]`, `sorry`, `axiom`, `native_decide`), vacuity/adversarial checks, live `CollectAxioms` gate, isolated `.olean` `Lean.Kernel.isDefEq` lock, and Fresh Reviewer `review-packet`. |
| [`skills/lean4-pathfinder/`](./skills/lean4-pathfinder) | Agent workflow documentation ([`SKILL.md`](./skills/lean4-pathfinder/SKILL.md)) and reference guides ([`references/`](./skills/lean4-pathfinder/references)). |
| [`examples/`](./examples) | Offline sample `PaperLib` corpus, vacuous AI proof trap (`vacuous_ai_proof.lean`), and pure-kernel CAS certificate preview (`cas2lean_certificate_demo.lean`). |
| [`tests/test_pathfinder.py`](./tests/test_pathfinder.py) | 27-test offline + live Lean 4.36 regression suite (`20` cross-platform offline tests + `7` live kernel/corpus tests). |

---

## Community Roadmap

1. **Prebuilt Open Index Releases & Automated CI Indexer**: Turnkey reproducible index artifacts and weekly incremental builders for `Mathlib4`, `Physlib`, `CSLib`, and open formalization corpora.
2. **Turnkey GitHub Action (`lean-honesty-audit-action`)**: Zero-config PR check combining `lake comparator` baseline locking with `pf-audit` vacuity, tautology, `import all`, and transitive `megatheoremAx` purity gates for community autoformalization repositories.
3. **Standalone `cas2lean` Exact-Witness Bridge & Multi-Domain Benchmark**: Decoupling exact rational/interval CAS certificate emitters (SymPy / SageMath / FLINT-Arb $\to$ axiom-pure Lean 4 proofs) alongside a contamination-resistant, multi-domain CAS-grounded Lean 4 formalization benchmark.

---

## License

Released under the [Apache License 2.0](./LICENSE) (matching Lean 4 and Mathlib4).
