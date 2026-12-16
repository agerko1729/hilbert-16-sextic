module

public import Sextic.ReferenceCircuit

@[expose] public section

/-! The first variation on a complete circuit in the ordinate coordinate. -/

noncomputable section
namespace Sextic

def Spectrum.data {m K : ℕ} (a : Spectrum m K) (v : Turning.Far a.u)
    (P : Polynomial ℝ) (h : ℝ) : Degree.Data :=
  a.u.fieldData a.W P (Turning.radius a.u h) h⁻¹ (v.plus.t h 0) (v.minus.t h 0) 1 0 K

def CircuitReturn : Prop :=
  ∀ {m K : ℕ} (a : Spectrum m K) (v : Turning.Far a.u) (P : Polynomial ℝ) {h : ℝ},
    (m : ℝ) < Turning.radius a.u h → 3 ≤ K → Odd K →
    ∀ (i : Fin (m - 1)) (θ : ℝ), θ ∈ window K →
      Turning.Geometry v h (phaseEnergy a.e i θ) →
      LocalReturn (a.data v P h) (Degree.canonical (a.data v P h))
        (phaseOrdinate (Turning.radius a.u h) a.e i θ)
        (-(Real.pi / (K : ℝ)) * a.weight i * a.corrected v P i h θ)

end Sextic
