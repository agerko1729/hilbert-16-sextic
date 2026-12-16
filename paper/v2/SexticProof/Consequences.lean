import Sextic

/-! Two additional checks for the statements in Section 1. -/

namespace Sextic

/-- The return regularity in `NestedCycles` implies real analyticity. -/
theorem return_analytic {P : ℝ → ℝ} {y : ℝ} (h : ContDiffAt ℝ ⊤ P y) :
    AnalyticAt ℝ P y := h.analyticAt

/-- At this even degree the guaranteed count exceeds both the leading term
and the entire proposed even-degree upper polynomial of Pedregal (v4). -/
theorem even_quartic_comparison :
    let n : ℕ := 40600
    5 * n^4 < 2 * countAt n ∧
    (5 : ℤ) * (n:ℤ)^4 - 23*(n:ℤ)^3 + 43*(n:ℤ)^2 - 37*(n:ℤ) + 14 <
      2 * (countAt n : ℤ) ∧
    (countAt n : ℕ∞) ≤ Hilbert16.hilbertNumber n := by
  refine ⟨?_, ?_, hilbert_lower (by norm_num)⟩ <;> norm_num [countAt, count, sizeAt]

end Sextic

#print axioms Sextic.return_analytic
#print axioms Sextic.even_quartic_comparison
