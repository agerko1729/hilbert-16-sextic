module

public import Statement

@[expose] public section

/-! The proofs have the names and types specified in Challenge.lean. -/

noncomputable section
open Filter Hilbert16
open scoped ENNReal
namespace Sextic.Palomar

theorem sextic : ENNReal.ofReal (1 / (29 : ℝ)^6) ≤ liminf
    (fun n : ℕ => (hilbertNumber n : ℝ≥0∞) / (n : ℝ≥0∞)^6) atTop :=
  Sextic.sextic

/-- One field of exact degree n has at least the indicated number of
distinct isolated periodic images, each traced by a global solution. -/
theorem isolated_trajectories (n : ℕ) (hn : 58 ≤ n) :
    let b := 2 * (n / 58)
    ∃ V : Field, DegreeLE V n ∧ (V 1).totalDegree = n ∧
      ∃ γ : Fin ((b^2 - 1) * b^4) → ℝ → Plane,
        Function.Injective (fun i => Set.range (γ i)) ∧ ∀ i,
          Solves V (γ i) ∧ (∃ t, γ i t ≠ γ i 0) ∧
          (∃ T : ℝ, 0 < T ∧ Function.Periodic (γ i) T) ∧
          ∃ U : Set Plane, IsOpen U ∧ Set.range (γ i) ⊆ U ∧
            ∀ z : ℝ → Plane, Solves V z → (∃ t, z t ≠ z 0) →
              (∃ T : ℝ, 0 < T ∧ Function.Periodic z T) →
              Set.range z ⊆ U → Set.range z = Set.range (γ i) :=
  _root_.isolated_trajectories n hn

end Sextic.Palomar
