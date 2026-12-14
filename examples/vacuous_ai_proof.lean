import Mathlib

/-!
# Example: The "Illusion of Rigor" in Open-Ended Autoformalization

This file contains **zero `sorry`**, **zero `admit`**, and **zero custom `axiom`s**.
In open-ended autoformalization (where an AI model authors both the theorem
statements and the proofs), standard compilation and fixed-target judges pass,
yet both claims below are mathematically vacuous or trivial:

1. `vacuous_spectral_gap` assumes incompatible bounds `(h1 : x > 5)` and `(h2 : x < 3)`.
2. `trivial_ergodic_claim` weakens the target conclusion to `: True`.

Run:
  pf-audit adversarial examples/vacuous_ai_proof.lean --no-live-axioms --json
  pf-audit review-packet examples/vacuous_ai_proof.lean --no-live-axioms --json
-/

/-- AI-authored theorem with contradictory hypotheses proving an arbitrary false claim. -/
theorem vacuous_spectral_gap (x : Int) (h1 : x > 5) (h2 : x < 3) : 1 = 2 := by
  omega

/-- AI-authored theorem that silently weakened the conclusion to `True`. -/
theorem trivial_ergodic_claim (n : Nat) : True := by
  trivial
