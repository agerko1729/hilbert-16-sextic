import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Real.ENatENNReal
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! The two placeholders specify statements for Comparator. The proof is
in Solution.lean, which does not import this file. -/

noncomputable section
open Set
namespace Hilbert16

abbrev Plane := Fin 2 → ℝ
abbrev Field := Fin 2 → MvPolynomial (Fin 2) ℝ

def velocity (V : Field) (x : Plane) : Plane :=
  fun i ↦ MvPolynomial.eval x (V i)

def DegreeLE (V : Field) (d : ℕ) : Prop :=
  ∀ i, (V i).totalDegree ≤ d

def Solves (V : Field) (γ : ℝ → Plane) : Prop :=
  ∀ t, HasDerivAt γ (velocity V (γ t)) t

def PeriodicOrbit (V : Field) (C : Set Plane) : Prop :=
  ∃ γ : ℝ → Plane, Solves V γ ∧ (∃ t, γ t ≠ γ 0) ∧
    (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧ range γ = C

def LimitCycle (V : Field) (C : Set Plane) : Prop :=
  PeriodicOrbit V C ∧ ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧
    ∀ D, PeriodicOrbit V D → D ⊆ U → D = C

def limitCycles (V : Field) : Set (Set Plane) := {C | LimitCycle V C}

def hilbertNumber (d : ℕ) : ℕ∞ :=
  ⨆ (V : Field) (_ : DegreeLE V d), (limitCycles V).encard

end Hilbert16

open Filter Hilbert16
open scoped ENNReal
namespace Sextic.Palomar

set_option warningAsError false in
/-- An unconditional asymptotic lower bound for the Hilbert number. -/
theorem sextic : ENNReal.ofReal (1 / (29 : ℝ)^6) ≤ liminf
    (fun n : ℕ => (hilbertNumber n : ℝ≥0∞) / (n : ℝ≥0∞)^6) atTop := by
  sorry

set_option warningAsError false in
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
              Set.range z ⊆ U → Set.range z = Set.range (γ i) := by
  sorry

end Sextic.Palomar
