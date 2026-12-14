---
name: lean4-pathfinder
description: >-
  Use Lean 4 as an interactive mathematical derivation compass, falsifier, Formal-Papers &
  PaperLib RAG scout/slicer/porter/repair engine (`axiom-axle v1.10.0` + `pf_slice.py`), LEAP
  AND-OR blueprint manager (`LeanArchitect` + `formalization.yaml v0.4` + `.pf_lemma_cache.json`),
  and FORALL-LEAN-AGENT axiom-clean kernel auditor (`v4.1.0`, multi-host `Mathlib`/`Physlib` + `formal-papers`).
  Activate whenever deriving mathematical theorems, calibrating constants/signs/hypotheses,
  searching for counterexamples via Plausible, scouting Mathlib/Physlib/TauCeti/Cslib/PaperLib/
  FormalPapers/OAI (SQLite FTS5 + 8-tool `formal-papers` / `lean-explore` / `lean-lsp v0.33.0`
  MCPs), slicing or porting theorems across Lean versions, constructing top-down sorry-bridge &
  LeanArchitect `@[blueprint]` DAGs, repairing broken proofs (`pf_repair.py`), or running
  adversarial honesty, Fresh Reviewer packets, kernel baseline lock, and axiom-purity audits (`pf_audit.py`).
---

# Lean 4 Pathfinder — Derivation, Falsification, RAG & Proof-Routing Protocol (`v4.1.0`)

Use Lean 4 **during** mathematical derivation as a compass, falsifier, and formal referee — not merely as a post-hoc transcriber after a paper draft is already finished. Every helper script lives under [scripts/](./scripts/) and requires only Python 3.10+ stdlib plus an existing prebuilt Lean 4 host.

---

## Core Operating Loop

```text
  [0] Discover prebuilt Lean host (pf_env.py --require ...) — zero clones, zero build-lock races
   │
   ▼
  [1] Translate & Calibrate — split Kernel Algebra/Analysis from ModelAssumptions
   │
   ▼
  [2] Scout Library APIs (`fp_global_scout` / `fp_read_api` / `pf_slice.py` / `lean-explore` / `lean-lsp`) — L1/L2/L3 reuse inventory
   │
   ▼
  [3] Falsify First (pf_probe.py falsify) — specialize ℝ→ℚ / E→Fin 2/3, kill false branches early
   │      └─ counterexample found? ──► tighten hypotheses OR record strict No-Go theorem
   ▼
  [4] Top-Down Blueprint & Iterative Repair (`pf_blueprint.py` + `pf_repair.py`)
   │      ├─ author .sketch DAG with AND-OR `routes`/`or_deps` (or import/export LeanArchitect `@[blueprint]` nodes)
   │      ├─ compile `sorry`-bridge skeleton FIRST (`skeleton --compile`) to lock interfaces
   │      └─ discharge Ready Frontier (`frontier`) via tactic cascade, `pf_repair.py`, & `verify-node --use-cache`
   ▼
  [5] Adversarial Honesty, Fresh Reviewer & Terminal Purity Gate (`pf_audit.py adversarial/review-packet/gate`)
          └─ zero sorry/admit/axiom/opaque + non-vacuous hyps + axioms ⊆ {propext, Classical.choice, Quot.sound}
```

---

## Step 0: Host Discovery, Warm MCPs & Compute Discipline

1. **Prefer warm Lean MCP servers (`formal-papers`, `lean-lsp`, `lean-explore`, `physlib`)**:
   - `formal-papers` (`fp_search_decls`, `fp_search_papers`, `fp_search_proofs`, `fp_megatheorems`, `fp_paper_detail`) gives sub-20ms local SQLite FTS5 retrieval (`p50 = 6.35 ms`, `p95 = 18.91 ms`) across `5,007,964` declarations (`Mathlib`, `Physlib`, `TauCeti`, `Cslib`, `CslibFrontier`, `PaperLib`, and `24,223` formalized arXiv/journal papers) and `815,722` `PURE` proof patterns with strict `PURE` vs `MEGATHEOREM` purity filtering.
   - `lean-lsp` & `lean-explore` inspect live proof states (`lean_goal`), test tactic branches (`lean_multi_attempt`), and semantically search Mathlib+Physlib, avoiding cold `lake env lean` restarts.
2. **Always locate a prebuilt `.olean` host first** (`pf_env.py` — never trigger a cold `git clone` of Mathlib; pass `--require <cap>` such as `physlib`, `leancert`, `hammer`, `smt`, `architect`, `repl`, `paperlib`, `tauceti`, `cslib`, `cslib_frontier`):
   ```bash
   python3 ./scripts/pf_env.py info --json
   ```
3. **Never run probes concurrently with `lake build`** on the same host (they share `.lake` `.olean` state). `pf_env.py` checks for active `lake build` processes automatically; pass `--project <dir>` when targeting a specific Lean repo.
4. **Batch probes** into a single Lean invocation (`pf_scout.py check` checks 20 symbols in one run; `pf_probe.py solve` tests 15+ tactics in one run).
5. **Heavy parallel search / multi-worker proof sweeps**: throttle worker concurrency (`--workers`) on interactive laptops/workstations, or offload large corpus indexing and multi-file repair sweeps to dedicated remote CPU workers / CI runners so concurrent `lake env lean` processes do not exhaust host RAM.

---

## Step 1: Translate, Split & Calibrate

Before attempting any proof:

1. **Separate Pure Kernel from Empirical/Physical Inputs**:
   - **Kernel layer**: algebraic identities, bounds, spectral/matrix inequalities, analytic limits proved purely from Mathlib/Physlib.
   - **Model-assumptions layer**: empirical laws or unformalized physical closures. Record them as explicit named predicates/structures (e.g., `ModelAssumptions`), **never** as global `axiom` declarations or silent hypothesis smuggling.
2. **Calibrate Constants & Signs Early**:
   - Whenever an exact factor (`√d`, `1/2`, `λ_min`, exponent sign, dimension shift `d - 1`) is uncertain in a paper derivation, test concrete values (`d = 2, 3`, `x = 1`, explicit `2×2` matrices) via `pf_probe.py verify` / `#eval` before trying to prove the symbolic theorem.

---

## Step 2: Library Scout & Route Selection (`pf_scout.py`)

Never build infrastructure from scratch or commit to an abstract formulation before checking what the pinned Mathlib/Physlib revision actually provides:

```bash
# 1. Search Mathlib / Physlib / TauCeti / Cslib / PaperLib / FormalPapers via SQLite FTS5 (PURE default!)
python3 ./scripts/pf_scout.py search "divisibility" --scope paperlib --purity pure --json
python3 ./scripts/pf_scout.py papers "Yang-Mills" --arxiv-cat math-ph --purity pure --with-notes --json
python3 ./scripts/pf_scout.py proofs "n + 0 = n" --limit 5 --json
python3 ./scripts/pf_scout.py megatheorems "Riemann" --json

# 2. Batch-verify candidate lemma names in ONE `lake env lean` call
python3 ./scripts/pf_scout.py check \
  ContDiffAt.implicitFunction \
  Matrix.PosDef.det_pos \
  ProperSpace.isCompact_closedBall

# 3. Native PaperLib reverse-dep / citation / DOI search or external Loogle
python3 ./scripts/pf_scout.py paperlib-native Loewner --json
python3 ./scripts/pf_scout.py paperlib-native --suggest-module IntegralLattice
python3 ./scripts/pf_scout.py online --loogle "?a * _ < ?a * _ ↔ _"
```

**Purity Rule for `PaperLib` & Formal Papers**:
- Always prefer `--purity pure` (default). Any declaration tagged `MEGATHEOREM` or `MEGATHEOREM_COROLLARY` depends on an unproved `*.megatheoremAx` axiom and MUST NOT enter terminal `pf_audit.py gate` outputs.
- Read `README.md` `#formalization-notes` (`pf_scout.py paper-info <id>`) before reusing a paper's definitions, since AI translations can contain known divergences or counterexamples.

Record a concise **`HAS` vs `LACKS` Route Decision**:
- **Example A (Geometry)**: Pinned Mathlib lacks Riemann/Ricci/scalar curvature and Kähler/Sasakian manifolds, while having bundle metrics and `CovariantDerivative` $\implies$ pick an explicit **coordinate-patch / matrix** model instead of abstract manifold bundles.
- **Example B (Analysis)**: Pinned Mathlib lacks analytic implicit-function germs while having `ContDiffAt.implicitFunction` $\implies$ state the finite-regularity `ContDiff` theorem in Lean and document analytic strengthening separately.

---

## Step 3: Falsification & Counterexample Gate (`pf_probe.py falsify`)

**Fail-fast rule**: Before spending effort proving any newly conjectured intermediate lemma, test whether it is even true!

```bash
python3 ./scripts/pf_probe.py falsify \
  --sig "(a b : ℚ) (ha : 0 < a) (hb : 0 < b) : a + b ≤ a * b"
```

Because `ℝ`, `ℂ`, and abstract `Type*` often lack computable `Decidable` / `Plausible.SampleableExt` instances, apply the specialization recipes in [references/falsification-and-nogo.md](./references/falsification-and-nogo.md):
- `ℝ → ℚ` (or `ℤ`), `NormedSpace ℝ E → Fin 2 → ℚ`, `Matrix (Fin 2) (Fin 2) ℚ`, orthogonal matrices $\to$ rational Cayley transforms `(I - A) * (I + A)⁻¹`.
- Test degenerate boundaries: `r = 0`, collinear vectors, empty compact complements, rank-1 projections.
- **When a counterexample appears**:
  1. Diagnose the exact violated guard or missing hypothesis.
  2. Either sharpen the statement (`0 < ε`, `2 ≤ d`, `Aᵀ = -A`) OR promote the counterexample into a persistent **Strict No-Go Theorem** (`theorem ..._no_go : ∃ ..., ¬ ...`), and if working inside a blueprint DAG, run `pf_blueprint.py mark-refuted <node> --reason "..."` to prune poisoned branches automatically.

---

## Step 4: Top-Down `sorry`-Bridge & Blueprint DAG (`pf_blueprint.py`)

For multi-step derivations, manage proof discovery as an explicit DAG in a `.sketch` file (format and multi-route branching documented in [references/blueprint-and-honesty.md](./references/blueprint-and-honesty.md)):

1. **Compile the Bridge First** (`sorry`-skeleton validation):
   Write the sink theorem (`target:`) and prove it *assuming* intermediate lemmas `L1, L2, ...` whose bodies are still `sorry`, then compile the bridge:
   ```bash
   python3 ./scripts/pf_blueprint.py parse derivation.sketch
   python3 ./scripts/pf_blueprint.py validate
   python3 ./scripts/pf_blueprint.py skeleton --compile --out Skeleton.lean
   ```
   If `BRIDGE_TYPECHECKS=yes`, you know the intermediate lemma signatures actually compose into the goal *before* proving a single leaf!
2. **Work the Ready Frontier by Impact**:
   ```bash
   python3 ./scripts/pf_blueprint.py frontier
   ```
   Pick the highest-impact ready leaf (or compare competing routes via `--route route_A` vs `--route route_B`).
3. **Probe & Discharge Each Node**:
   Use batched tactic search first, then escalate using [references/tactic-cascade.md](./references/tactic-cascade.md):
   ```bash
   python3 ./scripts/pf_probe.py solve --with-exact-search \
     --sig "(n : ℕ) (S J : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S) (hJ : Jᵀ = J) : (S * J - J * S)ᵀ = -(S * J - J * S)"
   ```
4. **Verify Node in Isolation** (dependency-hygiene lock):
   ```bash
   python3 ./scripts/pf_blueprint.py verify-node commutator_symm_symm_is_skew
   ```
   `verify-node` turns declared `deps` into local `private axiom` stubs and checks `#print axioms <node> ⊆ ALLOWED ∪ declared_deps` — guaranteeing zero `sorry`, fast elaboration (~7s), and zero undeclared shortcuts.
5. **APOLLO + Formal-Papers RAG Proof Repair (`pf_repair.py`)**:
   ```bash
   python3 ./scripts/pf_repair.py repair BrokenProof.lean --max-rounds 5 --out FixedProof.lean --json
   ```
   Applies compiler `try_this` suggestions, local batched tactic cascades (`grind`, `omega`, `linarith`, `nlinarith`, `leancert (trust := kernel)`, `smt`, `hammer []`, `all_goals ring`, `ext <;> simp`), local `def`-unfolding candidates, and leak-filtered Strategy B2 `PURE` proof-pattern RAG from `fp_unified.sqlite` (`exclude_full_name`/`exclude_module`), preserving Lean 4.36 `module`/`public import` headers while populating `open_holes[i].rag_hints`.
6. **Export & In-Context Verify (incl. `LeanArchitect` & `formalization.yaml v0.4`)**:
   ```bash
   python3 ./scripts/pf_blueprint.py export --out VerifiedDerivation.lean
   python3 ./scripts/pf_blueprint.py export-architect --out ArchitectBlueprint.lean --compile --json
   python3 ./scripts/pf_blueprint.py import-architect ArchitectBlueprint.lean --verify --json
   python3 ./scripts/pf_blueprint.py export-formalization-yaml --out formalization.yaml --json
   # Or when integrating a single new theorem into an existing target file:
   python3 ./scripts/pf_probe.py in-context \
     --target-file Path/To/Target.lean \
     --snippet-file ./snip.lean \
     --decl my_new_theorem
   ```
   (`export-architect`/`import-architect` round-trip DAG edges via `-- @pf_deps:` comments, handle nested `/-- ... -/` docstrings & `structure ... where`, and reject `admit`/`native_decide`/`axiom`/`partial`.)

---

## Step 5: Adversarial Honesty Check & Terminal Purity Audit (`pf_audit.py`)

**Never cheat to eliminate a `sorry`.** A theorem whose hypotheses smuggle its conclusion is worthless; an honest, documented `sorry` (or an explicit `ModelAssumptions` predicate) is strictly superior.

1. **Adversarial Honesty & Vacuity Review** (`pf_audit.py adversarial`, see [references/blueprint-and-honesty.md](./references/blueprint-and-honesty.md)):
   ```bash
   python3 ./scripts/pf_audit.py adversarial VerifiedDerivation.lean --require leancert --probe-vacuity --json
   ```
   Flags trivial conclusions (`: True`), absurd/vacuous hypotheses (`(h : False)`, `(h : 0 = 1)`, contradictory numeric bounds), and verifies transitive axiom closure (`Lean.ofReduceBool` / `Lean.trustCompiler` / `sorryAx` rejected).
2. **Run the Terminal Audit Gate & Kernel Baseline Lock**:
   ```bash
   python3 ./scripts/pf_audit.py gate VerifiedDerivation.lean
   # Or on a compiled Lake module / specific capability host:
   python3 ./scripts/pf_audit.py gate MyModule/*.lean --module MyModule --project /path/to/lake_root --require smt
   # Kernel-level baseline declaration lock (compiles isolated PFTarget.olean + hybrid loader + Lean.Kernel.isDefEq;
   # supports Lean 4.36 module / public section / noncomputable section / def body locking without namespace shadowing):
   python3 ./scripts/pf_audit.py baseline Baseline.lean Candidate.lean --json
   ```
   Require `PATHFINDER AUDIT GATE: PASSED` (includes `surface`, adversarial static check, and live zero-filter `env.constants.map₂` + per-run nonce `CollectAxioms`; `pf_probe.py verify` exits non-zero on `SORRY_PASS` unless `--allow-sorry`):
   - Zero forbidden surface tokens (`sorry`, `sorryAx`, `admit`, `axiom`, `opaque`, `native_decide`, `decide +native`, `implemented_by`, `unsafe`, `partial`, `import all`, `#exit`, `@[extern/csimp/implemented_by/init/builtin_init]`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `set_option warn.sorry`).
   - Zero empty `structure ... where` blocks.
   - Zero tautological `(h : T) : T` hypotheses.
   - Zero `*.megatheoremAx` dependencies in terminal mode (use `--allow-megatheorems` only for draft blueprint auditing).
   - Lean 4 `CollectAxioms` closure across every declaration (audited count `> 0`) $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$.

### v4.1 Corpus Application & Independent Review Tools

- **Proof-stripped API reader (`fp_read_api` / `pf_fp_index.py read-api`)**: Wraps DeepMind `formal-papers/scripts/read_lean.py` so scouts inspect signatures without wasting context on proof bodies.
- **Global tiered + structural scout (`fp_global_scout` / `pf_fp_index.py global-scout`)**: Classifies `PaperLib` (`L1_DIRECT_IMPORT`), `formal-papers` `Paper` (`L2_SLICE_SAME_TOOLCHAIN`), and `OAI` (`L3_PORT_CROSS_TOOLCHAIN`), applying word-boundary disambiguation and expression-tree structural reranking.
- **Offline dependency slicer & `v4.34.1 -> v4.36.0` porter (`fp_slice_decl` / `pf_slice.py slice|port`)**: Extracts transitive local deps (offline BFS + optional `axiom-axle v1.10.0`), maps `OAI` -> Mathlib `v4.36.0`, repairs via `pf_repair`, and compiles + axiom-audits in-place.
- **LEAP AND–OR blueprints & `.pf_lemma_cache.json`**: `pf_blueprint.py validate|frontier` recommends the shallowest unrefuted route (`routes` / `or_deps`), and `verify-node --use-cache` hydrates/reuses pure cached node proofs.
- **FORALL-LEAN-AGENT Fresh Reviewer (`pf_audit.py review-packet`)**: Generates a zero-history review packet pairing proof-stripped API surface, surface/static/axiom/`baseline` checks, and the 5-point Illusion-of-Rigor checklist.

---

## Reference Index

- Tactic decision tree & Lean v4.29.1 / v4.36.0 patterns: [references/tactic-cascade.md](./references/tactic-cascade.md)
- Counterexample search & No-Go theorems (`Plausible` specialization): [references/falsification-and-nogo.md](./references/falsification-and-nogo.md)
- `.sketch` / `blueprint.json` multi-route DAG & Honesty Judge checklist: [references/blueprint-and-honesty.md](./references/blueprint-and-honesty.md)
