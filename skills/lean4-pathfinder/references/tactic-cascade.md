# Lean v4.29.1 / v4.36.0 Tactic Cascade & Proven Patterns

Use `pf_probe.py solve --with-exact-search --sig "..."` first to test the curated single-tactic cascade in one `lake env lean` invocation. When a goal needs structured multi-step reasoning, match the mathematical domain below.

---

## 1. Domain Decision Tree

| Mathematical Goal Family | First-Line Cascade | Escalation Pattern |
|---|---|---|
| Equalities / inequalities in `ℚ`, `ℕ`, `ℤ` | `norm_num`, `omega`, `grind`, `decide` | `refine ⟨rfl, ?_, ?_⟩ <;> decide` for conjunctions of finite decidable facts |
| Polynomial / module identities over `ℝ`, `ℂ`, `V` | `ring`, `grind`, `noncomm_ring`, `module`, `abel` | Normalize casts (`push_cast`) before `ring` or `grind` |
| Rational / `Real.sqrt` / `Real.exp` / `Real.log` algebra | `positivity` + `field_simp; grind` / `field_simp; ring` | Establish strict positivity denominators `have hden : (0 : ℝ) < ... := by positivity` first; then `field_simp; nlinarith` (or `leancert (trust := kernel)`) |
| Linear / quadratic scalar inequalities | `linarith`, `grind`, `nlinarith [sq_nonneg ...]` | `gcongr` to reduce monotone `≤` / `<` structurally, discharging side positivity with `positivity` |
| Bitvector / finite-domain SAT goals | `bv_decide`, `decide` | Bit-blasting via CaDiCaL/Kissat reflection certificates (`bv_decide`) |
| Matrix algebra (`Matrix (Fin n) (Fin n) ℝ`) | `simp [Matrix.transpose_mul, ...]; noncomm_ring` | Entrywise `ext i j; simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]` (zeta-unfolds `let` bindings cleanly) |
| Positive-definite / invertible matrices | `hpd.det_pos`, `Matrix.rank_of_isUnit` | `isUnit_iff_ne_zero.mpr hpd.det_pos.ne'` $\to$ `(Matrix.isUnit_iff_isUnit_det _).mpr` $\to$ `Matrix.rank_of_isUnit _ _` |
| Inner product spaces (`InnerProductSpace ℝ E`) | `real_inner_self_eq_norm_sq`, `norm_smul`, `smul_smul` | Reduce `⟪x, x⟫` to `‖x‖ ^ 2`, rewrite scalar factors, conclude with `congr 1; field_simp; ring` |
| Limits (`Filter.Tendsto ... Filter.atTop (nhds _)`) | `tendsto_const_div_atTop_nhds_zero_nat`, `Filter.Tendsto.div_atTop` | Compose continuous maps via `(Real.continuous_sqrt.tendsto _).comp h`, rewrite eventually-equal functions with `exact key.congr' heq` + `filter_upwards [Filter.eventually_gt_atTop 0]` |
| Calculus & Implicit Function Theorem | `HasDerivAt`, `HasFDerivAt.comp`, `ContDiffAt.implicitFunction` | Package domain in product order `(E × F → G)`, verify `.IsInvertible` for partial derivative, then invoke `ContDiffAt.eventually_apply_implicitFunction` |
| Compactness & Extreme Values | `ProperSpace.isCompact_closedBall`, `IsCompact.exists_isMinOn` | Split empty-set case explicitly before calling `exists_isMinOn` or `exists_forall_le'` |

---

## 2. Copy-Pasteable Patterns Validated on Lean v4.29.1 / v4.36.0

### A. Positivity + `Real.sqrt` + `field_simp`
```lean
have hs : (0 : ℝ) < ‖x‖ ^ 2 + ε := by positivity
have hden : Real.sqrt (‖x‖ ^ 2 + ε) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ ...)]
field_simp
ring
```
Gotcha: `field_simp` needs explicit `≠ 0` hypotheses in context when expressions involve `Real.sqrt (...)` or `((d : ℝ) - 1)`. Prove those denominators positive/nonzero *before* `field_simp`.

### B. `Real.log` / `Real.exp` Rearrangements
```lean
have h1 : β * E0 = Real.log (c / (1 - c) * ((N - 1) * Real.exp (β * Eb))) := by
  rw [← h, Real.log_exp]
rw [Real.log_mul (ne_of_gt hcc) (by positivity),
    Real.log_mul (ne_of_gt hN1) (Real.exp_ne_zero _),
    Real.log_exp] at h1
```

### C. `Complex.exp` Powers
```lean
rw [mul_pow, hpow, mul_one, ← Complex.exp_nat_mul]
congr 1
push_cast
ring
```

### D. Matrix Transpose / Commutator / Concrete Literals
```lean
-- Abstract skew/symmetric matrix parity:
rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hS, hJ, neg_sub]

-- Concrete !![...] matrix entries (note: simp zeta-unfolds let-bindings; avoid referencing let-names directly):
ext i j
fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] <;> norm_num
```

### E. `calc` Chains for Clean Inequality Proof Search
When `linarith` / `nlinarith` chokes on nonlinear ratios or logs, write an explicit 2–3 step `calc` chain so each link uses a single verified lemma (`mul_lt_mul_of_pos_left`, `Real.exp_lt_exp.mpr`, `div_mul_cancel₀`):
```lean
calc Real.sqrt ↑d / Real.sqrt (‖x‖ ^ 2 + ε) * ‖x‖
    < Real.sqrt ↑d / Real.sqrt (‖x‖ ^ 2 + ε) * Real.sqrt (‖x‖ ^ 2 + ε) :=
      mul_lt_mul_of_pos_left hlt hpos
  _ = Real.sqrt ↑d := div_mul_cancel₀ _ (ne_of_gt hden)
```

### F. Derivative Identity at a Point (`HasDerivAt.deriv`)
Avoid trying to `simp` inside `deriv (fun r => ...) R0` directly. Instead construct `h1 : HasDerivAt (fun r => ...) val R0` bottom-up via `Real.hasDerivAt_log`, `hasDerivAt_pow`, `.const_mul`, `.sub`, and then `rw [h1.deriv]`.

### G. Lemma Discovery Probes & `grind` / `bv_decide`
When `pf_scout.py search` does not immediately reveal a name, run `pf_probe.py solve --with-exact-search --with-grind-trace --sig "..."` or query the warm `lean-explore` / `lean-lsp` MCP servers (`lean_goal`, `lean_multi_attempt`, `lean_diagnostic_messages`).

### H. Lean 4.29+/4.36+ SMT-Inspired Automation & Hub Escalation (`grind`, `bv_decide`, `LeanCert`, `lean-smt`, `LeanHammer`)
- **`grind`**: Unifies congruence closure, E-matching, CutSat linear arithmetic (`Int`/`Nat`/ordered types), and a native **Gröbner basis commutative-ring solver** inside the Lean kernel (`grind?` prints minimal instantiated lemmas).
- **`bv_decide`**: Discharges heavy bitvector and finite Boolean/combinatorial goals via external SAT reflection certificates.
- **Hub Escalation (`--require leancert / hammer / smt`)**: On a prebuilt Lean 4.36+ verification hub (`LEAN_PROJECT_PATH` or auto-discovered via `pf-env`):
  - **Interval & transcendental bounds**: Always invoke **`by leancert (trust := kernel)`** (never bare `leancert`, which depends on `Lean.ofReduceBool`).
  - **SMT solver (`lean-smt`)**: Pass local hypotheses explicitly as **`by smt [h1, h2]`** (`pf_env.py` automatically passes `--load-dynlib=.../libcvc5_cvc5.so`).
  - **Superposition ATP (`LeanHammer`)**: Use **`by hammer []`** for offline premise-free proof search (or **`by hammer [h1, h2]`** with explicit lemmas).

### I. Lean 4.36 `module` Headers, Post-`field_simp` Linter Hygiene & `.lake-cache` Artifacts
- **`module` header ordering**: `module` MUST be the very first command in a Lean 4.36 module file (before any `import`, `public import`, or `meta import`). Keep `@[expose] public section` / `noncomputable section` / `namespace` scopes balanced (`noncomputable section` requires a closing `end`).
- **`all_goals ring` after `field_simp`**: `field_simp` often closes subgoals on its own in Lean 4.36; follow it with `all_goals ring` (instead of bare `ring` or `try ring`) to avoid unused-tactic linter or "no goals to be solved" errors.
- **Matrix / struct extensionality & unfolding**: Prefer `ext <;> simp`, `ext : 1 <;> simp`, or `unfold ...; omega` for concrete definition unfolding and matrix/product extensionality.
- **Restoring lazy `TauCeti` / `PaperLib` `.olean` artifacts**: Inside your `formal-papers` checkout, run `LAKE_CACHE_DIR=~/work/lean4/.lake-cache LAKE_RESTORE_ARTIFACTS=true lake build --no-ansi -q <Module>` to restore prebuilt artifacts without cold recompilation.
