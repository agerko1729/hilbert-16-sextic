module

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology

@[expose] public section

/-!
# A sextic lower bound for the Hilbert number

The four statements below concern real autonomous polynomial systems in the
plane. Only the degree is bounded. The Hilbert number may be infinite.
Each isolated image of a nonconstant periodic solution counts once.

The four placeholders specify statements for Comparator. Solution.lean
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

open Set Topology

/-- The cycles of one field are nested around a common point. Each intersects
the same open vertical ray once. The single function P gives positive-time
first returns on the entire closed segment of intersections, and near each
counted intersection. It is real analytic at every point of the segment,
including both endpoints. Each counted fixed point has a positive multiplier
different from one.

Here inside C collects the bounded components of the complement of C.
The equality at the common point makes this a single bounded component. -/
theorem nested_trajectories (n : ℕ) (hn : 58 ≤ n) :
    let b := 2 * (n / 58)
    let Index := Fin ((b^2 - 1) * b^4)
    let Plane := Fin 2 → ℝ
    let pt := fun y : ℝ => (![0,y] : Plane)
    let inside := fun C : Set Plane =>
      {x | x ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ x)}
    ∃ V : Fin 2 → MvPolynomial (Fin 2) ℝ,
      (∀ j, (V j).totalDegree ≤ n) ∧ (V 1).totalDegree = n ∧
      ∃ (cut : ℝ) (P : ℝ → ℝ) (γ : Index → ℝ → Plane) (r : Index → ℝ),
        let C := fun i => range (γ i)
        let v := fun (x : Plane) j => MvPolynomial.eval x (V j)
        let periodic := fun z : ℝ → Plane =>
          (∀ t, HasDerivAt z (v (z t)) t) ∧
          (∃ t, z t ≠ z 0) ∧ (∃ T : ℝ, 0 < T ∧ ∀ t, z (t + T) = z t)
        let first := fun (x y T : ℝ) (z : ℝ → Plane) =>
          x < cut ∧ y < cut ∧ v (pt x) 0 ≠ 0 ∧ 0 < T ∧
          z 0 = pt x ∧ z T = pt y ∧
          (∀ t ∈ Icc 0 T, HasDerivAt z (v (z t)) t) ∧
          (∀ t ∈ Ioo 0 T, ∀ u < cut, z t ≠ pt u)
        Function.Injective C ∧ Function.Injective r ∧
        (∀ i, periodic (γ i) ∧
          (∃ U : Set Plane, IsOpen U ∧ C i ⊆ U ∧
            ∀ z, periodic z → range z ⊆ U → range z = C i) ∧
          C i ∩ (pt '' Iio cut) = {pt (r i)} ∧
          (∃ T z, first (r i) (r i) T z ∧ z '' Icc 0 T = C i) ∧
          P (r i) = r i ∧ 0 < deriv P (r i) ∧ deriv P (r i) ≠ 1 ∧
          (∀ᶠ y in 𝓝 (r i), ∃ T z, first y (P y) T z)) ∧
        (∃ x : Plane, ∀ i, x ∈ inside (C i) ∧
          connectedComponentIn (C i)ᶜ x = inside (C i)) ∧
        (∀ i j, r i < r j → C j ∪ inside (C j) ⊆ inside (C i)) ∧
        (∀ i j y, r i ≤ y → y ≤ r j →
          ContDiffAt ℝ ⊤ P y ∧ ∃ T z, first y (P y) T z) := by
  sorry

/-- The error estimate concerns the guaranteed count N(n). It places
no upper bound on the Hilbert number. -/
theorem count_error :
    Asymptotics.IsBigO atTop
      (fun n : ℕ =>
        let b := 2 * (n / 58)
        (↑((b^2 - 1) * b^4 : ℕ) : ℝ) - (n : ℝ)^6 / 29^6)
      (fun n : ℕ => (n : ℝ)^5) := by
  sorry

end Sextic.Palomar
