module

public import Sextic.Result
public import Sextic.Exact
public import Sextic.Shared

@[expose] public section

/-! Public entry point. See also 'Sextic.sextic' and 'Sextic.field_even'
in Sextic.Result for the limit inferior and the sharper degree sequence. -/
noncomputable section
open Hilbert16
namespace Sextic

/-- All the counted cycles belong to the same field of exact degree n.
Their unique intersections with the common section have hyperbolic returns. -/
theorem exact_shared {n : ℕ} (hn : 58 ≤ n) :
    ∃ V : Field, DegreeLE V n ∧ (V 1).totalDegree = n ∧ SharedCycles V (countAt n) :=
  exact_shared_of_circuit circuit_return hn

theorem exact_field {n : ℕ} (hn : 58 ≤ n) :
    ∃ V : Field, DegreeLE V n ∧ (V 1).totalDegree = n ∧
      (countAt n : ℕ∞) ≤ (limitCycles V).encard :=
  exact_field_of_circuit circuit_return hn

theorem shared {n : ℕ} (hn : 58 ≤ n) :
    ∃ V : Field, DegreeLE V n ∧ SharedCycles V (countAt n) :=
  shared_of_approximation return_approximation hn

end Sextic
