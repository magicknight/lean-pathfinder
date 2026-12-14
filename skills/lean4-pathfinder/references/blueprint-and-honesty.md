# Blueprint `.sketch` DAG, Multi-Route Pathfinding & Adversarial Honesty

---

## 1. `.sketch` File Specification

A `.sketch` file records a human-readable derivation graph and compiles cleanly to `blueprint.json` + `bp_status.json` via `pf_blueprint.py`.

```text
target: thm_main_bound
imports: import Mathlib
open: Matrix RealInnerProductSpace
namespace: MyDerivation

=== DimConfig [structure]
nl: Minimal dimension and regularization configuration
sig: where
proof:
  d : ℕ
  ε : ℝ
  hd : 0 < d
  hε : 0 < ε

=== lem_denom_pos [lemma]
route: default
nl: Denominator ‖x‖² + ε is strictly positive
sig: {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : DimConfig) (x : E) : 0 < ‖x‖ ^ 2 + c.ε
deps: DimConfig
proof: by
  have := c.hε
  positivity

=== lem_norm_bound [lemma]
route: route_radial
nl: Radial embedding norm is strictly below √d
sig: {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : DimConfig) (x : E) : ‖(Real.sqrt c.d / Real.sqrt (‖x‖ ^ 2 + c.ε)) • x‖ < Real.sqrt c.d
deps: DimConfig, lem_denom_pos
proof: by
  sorry

=== thm_main_bound [theorem]
route: route_radial
nl: Final bound composed directly from lem_norm_bound
sig: {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : DimConfig) (x : E) : ‖(Real.sqrt c.d / Real.sqrt (‖x‖ ^ 2 + c.ε)) • x‖ ≤ Real.sqrt c.d
deps: DimConfig, lem_norm_bound
proof: by
  exact le_of_lt (lem_norm_bound c x)
```

### Supported Node Kinds (`[kind]`)
- `def`, `abbrev`, `structure`: definitions/carriers emitted with real bodies when building skeletons or verifying downstream nodes.
- `interface`: explicit external/model-assumption predicate (`ModelAssumptions` layer), never treated as a hidden `axiom`.
- `lemma`, `theorem`: deductive claims. During `verify-node <N>`, upstream `lemma`/`theorem` `deps` of `<N>` are stubbed as local `private axiom`s inside the ephemeral probe so `<N>` elaborates in ~7s while `#print axioms <N>` enforces that `<N>` uses NO `sorry` and NO undeclared sibling lemmas!

### Multi-Route Branching (`route:`)
Tag competing proof strategies with distinct route labels (e.g., `route: route_coord` vs `route: route_bundle`, while shared definitions/axioms keep `route: default`). Use:
- `pf_blueprint.py frontier --route route_coord`
- `pf_blueprint.py skeleton --route route_coord --compile`
- `pf_blueprint.py export --route route_coord --out CoordProof.lean`

---

## 2. Top-Down vs Bottom-Up Workflow

1. **Top-Down Bridge Check First**: Draft `thm_main_bound` (the target) with its real proof calling `lem_1`, `lem_2`, leaving `lem_1`/`lem_2` as `sorry`. Run:
   ```bash
   python3 ./scripts/pf_blueprint.py parse derivation.sketch
   python3 ./scripts/pf_blueprint.py validate
   python3 ./scripts/pf_blueprint.py skeleton --compile --out Skeleton.lean
   ```
   A `BRIDGE_TYPECHECKS=yes` confirms all type parameters, typeclass brackets (`[Fintype ...] [DecidableEq ...]`), coercions (`(d : ℝ)`), and binder orders compose cleanly before you spend time proving leaves.
2. **Falsify Unproved Leaves**: Run `pf_probe.py falsify` on specialized `ℚ` / `Fin 2` versions of each unproved leaf.
3. **Discharge Ready Frontier**:
   ```bash
   python3 ./scripts/pf_blueprint.py frontier
   python3 ./scripts/pf_blueprint.py verify-node lem_denom_pos
   ```
4. **Graduate to Persistent `.lean` Module**:
   ```bash
   python3 ./scripts/pf_blueprint.py export --include-defs --out MyDerivation.lean
   python3 ./scripts/pf_audit.py gate MyDerivation.lean
   ```

---

## 3. Adversarial Honesty Protocol (Preventing Circular "Carrier Caps")

When formalizing applied mathematics or physics where certain upstream inputs are external (empirical closure laws, unformalized PDE/operator theory), **carrier capping** — bundling genuine upstream data as named hypotheses/structure fields and deriving the theorem's actual content from them — is legitimate ONLY under strict honesty rules.

### Default-Reject Honesty Checklist
Before accepting any theorem (especially when auditing your own or a subagent's proof), verify ALL four criteria:

1. **`assumes_conclusion == false`**:
   - Does any single hypothesis `(h : P)` directly state the conclusion?
   - Do multiple hypotheses jointly assemble the conclusion without deductive work (e.g., assuming both `h1 : x = c` and `h2 : y = c` to prove uniqueness `x = y`)?
   - Does a structure field quietly encode the theorem's target property `∀ x, TargetProp x`?
   - Run `pf_audit.py surface` to catch obvious tautologies mechanically, AND perform a semantic reading against the informal/TeX claim.
2. **Genuine Load-Bearing Derivation**:
   - The proof body must perform non-trivial algebraic, analytic, or structural reasoning connecting the input predicates to the conclusion — not merely `exact h` on an opaque wrapper of the conclusion.
3. **No Forbidden Escapes**:
   - Zero `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `@[implemented_by]`, `unsafe`, or empty `structure Foo where` (zero-field structures act as fake unit tokens).
4. **Honest Scope Labeling**:
   - Never label a `ContDiff` finite-regularity proof as "analytic", a finite-dimensional coordinate check as "arbitrary Riemannian manifold", or a `Plausible` `SURVIVED` result as "proved". When a node genuinely exceeds available library machinery, leave an honest `sorry` in the blueprint/ledger and document the exact missing mathlib machinery.

---

## 4. `LeanArchitect`, `formalization.yaml v0.4`, Fail-Closed Purity & Kernel Baseline Lock (`v4.0.0 -> v4.1.0`)

- **`LeanArchitect` & `formalization.yaml v0.4` Export/Import** (`pf_blueprint.py`):
  ```bash
  python3 ./scripts/pf_blueprint.py export-architect --out ArchitectBlueprint.lean --compile --json
  python3 ./scripts/pf_blueprint.py import-architect ArchitectBlueprint.lean --verify --json
  python3 ./scripts/pf_blueprint.py export-formalization-yaml --out formalization.yaml --json
  ```
  Emits and parses `@[blueprint "bp:<name>" (statement := /-- ... -/)]` declarations cleanly against prebuilt Lean verification hubs (`has_architect: true`), and tracks per-node purity/axiom status (use `--allow-megatheorems` only for intermediate blueprint debt tracking).
- **Adversarial Honesty, Vacuity & Strict Purity Checks** (`pf_audit.py adversarial` / `gate`):
  ```bash
  python3 ./scripts/pf_audit.py adversarial MyModule.lean --require leancert --probe-vacuity --json
  python3 ./scripts/pf_audit.py gate MyModule.lean --json
  ```
  Flags trivial `: True` / `trivial` conclusions, absurd `(h : False)` / `(h : 0 = 1)` or contradictory bound binders, provably vacuous hypothesis sets (`--probe-vacuity`), and disallowed tokens/axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `import all`, `@[init]`, `@[builtin_init]`, `*.megatheoremAx`), while allowing legitimate implication binders `(hpq : p → q)`.
- **Isolated `.olean` Kernel Baseline Lock** (`pf_audit.py baseline`):
  ```bash
  python3 ./scripts/pf_audit.py baseline Baseline.lean Candidate.lean --json
  ```
  Compiles baseline and candidate into isolated `PFTarget.olean` artifacts, loads modules via hybrid `importModules` (`searchPathRef.set` for Lean 4.36 `module` `.olean.private`) or `Lean.readModuleData`, and checks exact `Lean.Kernel.isDefEq` equality across types and `def` bodies without `_PFBase` namespace-shadowing issues.
- **LEAP AND–OR Route Prioritization & Lemma Caching** (`pf_blueprint.py`):
  - Multi-route `.sketch` / `blueprint.json` files (`routes` and optional node `or_deps` alternatives) are evaluated by `pf_blueprint.py validate` and `frontier`, automatically filtering pruned/refuted branches and ranking the shallowest feasible route (`--prefer-route`).
  - `pf_blueprint.py verify-node --use-cache` hashes transitive context (`imports`, `open`, `namespace`, ancestor defs/sigs, target signature) into `.pf_lemma_cache.json` to skip recompiling unchanged pure nodes and hydrate empty proof bodies cleanly.
- **FORALL-LEAN-AGENT Zero-History Fresh Reviewer** (`pf_audit.py review-packet`):
  ```bash
  python3 ./scripts/pf_audit.py review-packet Verified.lean --baseline Spec.lean --json
  ```
  Assembles proof-stripped API surface (`pf_fp_index.read_lean_api`), surface + adversarial static signals, `CollectAxioms`, optional `baseline` + `comparator` status, and a 5-point Illusion-of-Rigor prompt (`vacuity`, `weakened_conclusion`, `definition_smuggling`, `axiom_kernel_purity`, `baseline_fidelity`) for zero-history review.
- **APOLLO + `PURE` RAG Proof Repair & Cross-Version Slicing** (`pf_repair.py`, `pf_slice.py`):
  ```bash
  python3 ./scripts/pf_repair.py repair BrokenProof.lean --max-rounds 5 --out FixedProof.lean --json
  python3 ./scripts/pf_slice.py port OAI.ComplexCancellation.BezoutFrame.exists_frame --json
  ```
  Applies compiler `try_this` suggestions, batched localized tactic cascades (`leancert (trust := kernel)`, `smt`, `hammer []`, `all_goals ring`, `ext <;> simp`), local `def`-unfolding candidates, and leak-filtered Strategy B2 `PURE` proof-pattern RAG (`exclude_full_name`/`exclude_module` against `fp_unified.sqlite`), isolating unclosed obligations into `open_holes` with `rag_hints`. `pf_slice.py` adds offline AST/BFS + optional `axiom-axle v1.10.0` dependency slicing and cross-version (`v4.34.1 -> v4.36.0`) `OAI -> Mathlib` porting.
