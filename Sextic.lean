module

public import Sextic.Result
public import Sextic.Exact
public import Sextic.Shared
public import Sextic.Whole

@[expose] public section

/-! The full statement of Theorem 1.1 and its earlier projections. -/
noncomputable section
open Hilbert16 Filter
open scoped ENNReal
namespace Sextic

/-- A single field has the counted nested hyperbolic cycles, each meeting
one open ray once. One first-return map is real analytic at every point
of the closed segment spanned by the intersections, including both endpoints. -/
theorem exact_nested {n : ℕ} (hn : 58 ≤ n) :
    ∃ V : Field, DegreeLE V n ∧ (V 1).totalDegree = n ∧ NestedCycles V (countAt n) :=
  exact_nested_of_whole (@whole_approximation) hn

/-- Theorem 1.1. The error estimate concerns the guaranteed count.
The limit inferior is taken in the extended nonnegative reals. -/
theorem theorem_1_1 :
    (∀ n : ℕ, 58 ≤ n → ∃ V : Field, DegreeLE V n ∧ (V 1).totalDegree = n ∧
      NestedCycles V (countAt n)) ∧
    Asymptotics.IsBigO atTop (fun n : ℕ => (countAt n : ℝ) - (n : ℝ)^6 / 29^6)
      (fun n : ℕ => (n : ℝ)^5) ∧
    ENNReal.ofReal (1/(29:ℝ)^6) ≤ liminf
      (fun n : ℕ => (hilbertNumber n : ℝ≥0∞) / (n : ℝ≥0∞)^6) atTop :=
  ⟨fun _ hn => exact_nested hn, countAt_bigO, sextic⟩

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
