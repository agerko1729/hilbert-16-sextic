module

public import Sextic.Assembly
public import Sextic.Circuit
public import Sextic.AsymptoticError

@[expose] public section

/-! Unconditional lower bounds for real polynomial fields in the plane. -/
noncomputable section
open Filter Topology Hilbert16
open scoped ENNReal
namespace Sextic

theorem return_approximation : ReturnApproximation :=
  return_approximation_of_circuit circuit_return

theorem field_even {b : ℕ} (hb : 2 ≤ b) (he : Even b) :
    ∃ V : Field, DegreeLE V (29*b-1) ∧ (↑((b^2-1)*b^4 : ℕ) : ℕ∞) ≤ (limitCycles V).encard :=
  field_of_approximation hb (return_approximation b hb he)

theorem one_field {n : ℕ} (hn : 58 ≤ n) :
    ∃ V : Field, DegreeLE V n ∧ (countAt n : ℕ∞) ≤ (limitCycles V).encard :=
  one_field_of_approximation return_approximation hn

theorem hilbert_lower {n : ℕ} (hn : 58 ≤ n) : (countAt n : ℕ∞) ≤ hilbertNumber n :=
  hilbert_of_approximation return_approximation hn

theorem sextic : ENNReal.ofReal (1/(29:ℝ)^6) ≤ liminf
    (fun n : ℕ => (hilbertNumber n : ℝ≥0∞) / (n : ℝ≥0∞)^6) atTop :=
  sextic_of_approximation return_approximation

theorem exceeds_quartic : ∀ᶠ n : ℕ in atTop, (↑(n^4 : ℕ) : ℕ∞) < hilbertNumber n :=
  exceeds_quartic_of_approximation return_approximation

end Sextic
