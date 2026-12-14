/-!
# Example: Pure-Kernel `cas2lean` Exact Certificate Preview (Zero-Mathlib Core Lean 4)

Representative cleared-denominator proof certificates emitted from exact Computer Algebra System
(CAS) computations (SymPy / SageMath / FLINT) and verified directly by the Lean 4 kernel (`grind`
commutative-ring Gröbner solver + `Int.mul_self_nonneg` + `omega`) with **zero `sorry`**, **zero
custom `axiom`s**, and **zero `native_decide` (`Lean.ofReduceBool`)**:

1. **Sum-of-Squares (SOS)**: Exact Gram/SOS decomposition for a bivariate quartic.
2. **Pivoted Exact `LDLᵀ`**: Cleared-denominator `LDLᵀ` spectral margin (`λ_min ≥ 1`).
3. **Gröbner Cofactors**: Exact polynomial ideal-membership witness on `{x² + y² = 1, xy = z}`.

Run:
  pf-audit adversarial examples/cas2lean_certificate_demo.lean --no-live-axioms --json
  pf-audit gate examples/cas2lean_certificate_demo.lean --json
-/

namespace Cas2LeanDemo

/-- Core integer square nonnegativity in pure Lean 4 `Init` (zero external imports). -/
theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n => exact Int.zero_le_ofNat (n * n)
  | negSucc n => exact Int.zero_le_ofNat (Nat.succ n * Nat.succ n)

/-- Certificate Class 1 (SOS): Exact sum-of-squares decomposition for a bivariate quartic. -/
theorem sos_bivariate_quartic_nonneg (x y : Int) :
    0 ≤ 4 * x ^ 4 - 4 * x ^ 3 * y + 5 * x ^ 2 * y ^ 2 - 4 * x * y ^ 3 + 4 * y ^ 4 := by
  have h_sos :
      4 * x ^ 4 - 4 * x ^ 3 * y + 5 * x ^ 2 * y ^ 2 - 4 * x * y ^ 3 + 4 * y ^ 4 =
        (2 * x ^ 2 - x * y) * (2 * x ^ 2 - x * y) +
          (2 * y ^ 2 - x * y) * (2 * y ^ 2 - x * y) +
          3 * ((x * y) * (x * y)) := by
    grind
  have h1 : 0 ≤ (2 * x ^ 2 - x * y) * (2 * x ^ 2 - x * y) := int_mul_self_nonneg _
  have h2 : 0 ≤ (2 * y ^ 2 - x * y) * (2 * y ^ 2 - x * y) := int_mul_self_nonneg _
  have h3 : 0 ≤ (x * y) * (x * y) := int_mul_self_nonneg _
  omega

/-- Certificate Class 2 (Pivoted Exact LDLᵀ): Cleared-denominator LDLᵀ spectral bound `λ_min ≥ 1`. -/
theorem ldlt_spectral_margin_ge_one (x y z : Int) :
    x ^ 2 + y ^ 2 + z ^ 2 ≤
      3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 - 2 * x * y - 2 * x * z - 2 * y * z := by
  have h_ldlt :
      2 * ((3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 - 2 * x * y - 2 * x * z - 2 * y * z) -
          (x ^ 2 + y ^ 2 + z ^ 2)) =
        (2 * x - y - z) * (2 * x - y - z) + 3 * ((y - z) * (y - z)) := by
    grind
  have h1 : 0 ≤ (2 * x - y - z) * (2 * x - y - z) := int_mul_self_nonneg _
  have h2 : 0 ≤ (y - z) * (y - z) := int_mul_self_nonneg _
  omega

/-- Certificate Class 3 (Gröbner Cofactors): Exact polynomial cofactor witness on `{x² + y² = 1, xy = z}`. -/
theorem groebner_ideal_cofactor_cert (x y z : Int)
    (h1 : x ^ 2 + y ^ 2 - 1 = 0) (h2 : x * y - z = 0) :
    x ^ 4 + y ^ 4 + 2 * z ^ 2 = 1 := by
  have h_cert :
      x ^ 4 + y ^ 4 + 2 * z ^ 2 - 1 =
        (x ^ 2 + y ^ 2 + 1) * (x ^ 2 + y ^ 2 - 1) - 2 * (x * y + z) * (x * y - z) := by
    grind
  rw [h1, h2] at h_cert
  omega

end Cas2LeanDemo
