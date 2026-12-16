module

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

/-!
# A sextic lower bound for the Hilbert number

The two statements below concern real autonomous polynomial systems in the
plane. Only the degree is bounded. The Hilbert number may be infinite.
Each isolated image of a nonconstant periodic solution counts once.

The two placeholders specify statements for Comparator. Solution.lean
proves them without importing this file.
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

/-- Both coordinate functions solve the polynomial ODE on the whole real line. -/
def Solves (V : Field) (γ : ℝ → Plane) : Prop :=
  ∀ t, HasDerivAt γ (velocity V (γ t)) t

def PeriodicOrbit (V : Field) (C : Set Plane) : Prop :=
  ∃ γ : ℝ → Plane, Solves V γ ∧ (∃ t, γ t ≠ γ 0) ∧
    (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧ range γ = C

/-- Some open neighbourhood contains no other whole periodic orbit. -/
def LimitCycle (V : Field) (C : Set Plane) : Prop :=
  PeriodicOrbit V C ∧ ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧
    ∀ D, PeriodicOrbit V D → D ⊆ U → D = C

def limitCycles (V : Field) : Set (Set Plane) := {C | LimitCycle V C}

/-- The supremum counts distinct images and allows infinity. -/
def hilbertNumber (d : ℕ) : ℕ∞ :=
  ⨆ (V : Field) (_ : DegreeLE V d), (limitCycles V).encard

end Hilbert16

open Filter Hilbert16
open scoped ENNReal
namespace Sextic.Palomar

/-- An unconditional asymptotic lower bound for the Hilbert number. -/
theorem sextic : ENNReal.ofReal (1 / (29 : ℝ)^6) ≤ liminf
    (fun n : ℕ => (hilbertNumber n : ℝ≥0∞) / (n : ℝ≥0∞)^6) atTop := by
  sorry

/-- One field of exact degree n has at least the indicated number of
distinct isolated periodic images, each traced by a global solution.
The division in b is natural-number division, so b = 2⌊n/58⌋. -/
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
