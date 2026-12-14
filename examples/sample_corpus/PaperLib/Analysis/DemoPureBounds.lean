import Mathlib

namespace PaperLib.Analysis

/-- Unrelated helper excluded during minimal dependency slicing. -/
def unusedAuxiliaryWeight (n : Nat) : Nat :=
  n * n + 42

/-- Base positive shift operator. -/
def quadShift (n : Nat) : Nat :=
  n + 1

/-- Strictly positive lower bound for `quadShift`. -/
lemma quadShift_pos (n : Nat) : quadShift n >= 1 := by
  unfold quadShift
  have h0 : n >= 0 := Nat.zero_le n
  have h1 : n + 1 >= 1 := by omega
  exact h1

/-- Pure Cauchy-type discrete lower bound with verbose tactic body (for API compression & slicing demo). -/
theorem pure_shifted_lower_bound (n : Nat) : quadShift (quadShift n) >= 2 := by
  have h_inner : quadShift n >= 1 := quadShift_pos n
  unfold quadShift
  have h_step1 : quadShift n + 1 >= 1 + 1 := by
    omega
  have h_step2 : 1 + 1 = 2 := by
    rfl
  have h_step3 : quadShift n + 1 >= 2 := by
    omega
  exact h_step3

end PaperLib.Analysis
