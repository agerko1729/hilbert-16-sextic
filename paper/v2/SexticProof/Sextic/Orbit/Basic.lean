/- Adapted from A. Gerko, hilbert-16-uniform, Hilbert16/Basic.lean. -/
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ENat.Lattice

/-!
# Real polynomial fields, periodic orbits and the Hilbert number

The finite products have the usual product topology. A cycle is an entire image
set. The bound uses extended natural cardinality, so an infinite set violates
every natural bound. The lower bound does not assume uniform finiteness.
-/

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

/-- Isolation is among *all* periodic orbits contained in the neighborhood. -/
def LimitCycle (V : Field) (C : Set Plane) : Prop :=
  PeriodicOrbit V C ∧ ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧
    ∀ D, PeriodicOrbit V D → D ⊆ U → D = C

def limitCycles (V : Field) : Set (Set Plane) := {C | LimitCycle V C}

def hilbertNumber (d : ℕ) : ℕ∞ :=
  ⨆ (V : Field) (_ : DegreeLE V d), (limitCycles V).encard

theorem PeriodicOrbit.isCompact {V : Field} {C : Set Plane} (h : PeriodicOrbit V C) :
    IsCompact C := by
  obtain ⟨γ, hγ, _, ⟨T, hT, hp⟩, rfl⟩ := h
  rw [← hp.image_Icc hT 0]
  exact isCompact_Icc.image (continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt)

theorem PeriodicOrbit.nonempty {V : Field} {C : Set Plane} (h : PeriodicOrbit V C) :
    C.Nonempty := by
  obtain ⟨γ, _, _, _, rfl⟩ := h
  exact ⟨γ 0, mem_range_self 0⟩

end Hilbert16
