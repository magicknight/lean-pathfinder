# Falsification, Boundary Probing & Strict No-Go Theorems

In exploratory mathematical derivations, roughly 20–40% of initial intermediate lemmas have a missing guard (`0 < ε`, `2 ≤ d`, `Aᵀ = -A`, non-empty compact set, injectivity). Trying to prove a false lemma wastes entire sessions. Use Lean 4 to **try to break every conjecture before proving it**.

---

## 1. Running `pf_probe.py falsify`

Direct decidable conjecture:
```bash
python3 ./scripts/pf_probe.py falsify \
  --sig "(a b : ℚ) (ha : 0 < a) (hb : 0 < b) : a + b ≤ a * b"
```
Output:
```text
FALSIFY STATUS: COUNTEREXAMPLE
Counterexample:
  a := 1
  b := 1
  guard: 0 < 1
  guard: 0 < 1
  issue: 2 ≤ 1 does not hold
```

---

## 2. Specialization Recipes for Non-Decidable Research Types

When `pf_probe.py falsify` reports `UNTESTABLE` (`Failed to create a testable instance`), the conjecture involves uncomputable types (`ℝ`, `ℂ`, abstract `InnerProductSpace ℝ E`, `Filter.Tendsto`, `Measure`). Specialize down to a faithful computable testbed in `--setup` + `--sig`:

| Abstract Object | Faithful Computable Surrogate (`Plausible` / `#eval`) |
|---|---|
| `x : ℝ`, `ε : ℝ` | `x : ℚ`, `ε : ℚ` (in Lean v4.29.1 / v4.36.0, `import Mathlib` provides `Rat.sampleableExt`) |
| `x v : E` (`InnerProductSpace ℝ E`) | `x v : Fin 2 → ℚ` or `Fin 3 → ℚ` with `dot x v := ∑ i, x i * v i`, `norm2 x := dot x x` |
| Symmetric `n × n` matrix | `a b c : ℚ` forming `!![a, b; b, c]` (`2×2` symmetric) or `Fin 3 → Fin 3 → ℚ` |
| Skew-symmetric `n × n` matrix | `a : ℚ` forming `!![0, a; -a, 0]` (`2×2`) or `3×3` `(a, b, c)` |
| Orthogonal matrix $Q \in SO(2)$ / $SO(3)$ | Rational Cayley map `(I - A) * (I + A)⁻¹` from skew `A` (over `ℚ`, always orthogonal and rational!) |
| Finite Markov kernel / probability row | `(p : Fin n → ℚ)` with `∀ i, 0 < p i` and `∑ i, p i = 1` (or unnormalized positive weights `w : Fin n → ℚ`, `p i = w i / ∑ j, w j`) |
| Asymptotic limit $c \to \infty$ | Evaluate at `c = 10^3, 10^6` in `ℚ` via `#eval` to check sign, leading constant, and scaling exponent (`c` vs `c^2` vs `√d`) |
| Derivative / Fréchet identity | Finite-difference ratio `(f (x + h • v) - f x) / h` at `h = 1/10000` over `ℚ` vs claimed `Df x v` |

### Example: Testing a Vector Space Identity over `Fin 2 → ℚ`
```bash
python3 ./scripts/pf_probe.py falsify \
  --setup "def dot2 (x v : Fin 2 → ℚ) : ℚ := x 0 * v 0 + x 1 * v 1" \
  --sig "(x v : Fin 2 → ℚ) (ε : ℚ) (hε : 0 < ε) (hx : dot2 x v = 0) : dot2 x (fun i => v i - (dot2 x v / (dot2 x x + ε)) * x i) = 0"
```

---

## 3. High-Yield Edge Cases to Probe Manually

Always test these boundary regimes even if random sampling says `SURVIVED`:
1. **Zero / origin / degenerate point**: `x = 0`, `‖x‖ = 0`, `det M = 0`, `d = 0` or `d = 1` (e.g., `(d - 1) / (2 * lam)` flips sign at `d = 0`!).
2. **Empty set / vacuous domain**: compact complement `Q = ∅` when root neighborhoods cover the entire closed ball.
3. **Equal eigenvalues / repeated roots**: `λ₁ = λ₂`, non-simple leading root where Implicit Function Theorem fails.
4. **Non-abelian order defect**: test `2×2` skew/symmetric pairs where `A * B ≠ B * A` (`!![0, 1; -1, 0]` and `!![1, 0; 0, 2]`).
5. **Dimension mismatch / normalization constants**: check whether radius is `1` or `√d`, whether variance scales as `d` or `1/d`.
6. **AI-formalized corpus definitions (`formal-papers`)**: before adopting a paper's definitions from `PaperLib` / `Paper`, check `pf_scout.py paper-info <id> --with-lean` (`#formalization-notes`) and run `pf_probe.py falsify` to catch known formalization divergences early.

---

## 4. Pivoting a Refutation into a Strict No-Go Theorem

When a natural conjecture fails falsification and cannot be rescued without destroying the physical/mathematical point, formalize the **counterexample itself** as a strict, axiom-clean **No-Go Theorem**:

```lean
/-- Strict No-Go: scalar count-collapse fails to separate distinct endpoint pairs. -/
theorem endpoint_collapse_no_go :
    ∃ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℚ),
      Aᵀ = -A ∧ Bᵀ = -B ∧ A * B ≠ B * A := by
  refine ⟨2, !![0, 1; -1, 0], !![1, 0; 0, -1], ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro h
    have := congr_fun (congr_fun h 0) 0
    simp at this
```

And if tracking the derivation in a `.sketch` blueprint:
```bash
python3 ./scripts/pf_blueprint.py mark-refuted <node_name> --reason "Falsified at a=1, b=1; missing 2 ≤ a guard."
```
`pf_blueprint.py frontier` then automatically isolates and hides downstream nodes poisoned by `<node_name>` so derivation search pivots cleanly to surviving routes.
