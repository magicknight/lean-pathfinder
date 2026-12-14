import PaperLib.Analysis.DemoMegatheorem

namespace PaperLib.Analysis

/-- Corollary whose proof contains no `sorry`, but transitively imports a megatheorem module. -/
theorem tainted_strip_lower_bound (t : Real) : |t| + 2 > 0 := by
  have h := riemann_zero_free_strip_bound t
  linarith

end PaperLib.Analysis
