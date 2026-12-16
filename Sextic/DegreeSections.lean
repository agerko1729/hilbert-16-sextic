module

public import Sextic.DegreeOrdinaryFlow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

/-! Labelled transverse sections and ordinary energy-preserving arcs. -/

noncomputable section
namespace Sextic.Degree
open Hilbert16 Set Filter Topology

theorem energy_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) (R : ℝ) :
    ContDiff ℝ ⊤ (energy g R) := by
  have h (i : Fin 2) : ContDiff ℝ ⊤ (fun p : Plane => p i) := contDiff_apply ℝ (fun _ : Fin 2 => ℝ) _
  exact ((hg.comp (h 0)).add (h 1)).add (((h 1).pow 2).div_const (4*R))

/-- The free coordinate is locally open, since its derivative cannot
vanish on a labelled transverse chart. -/
theorem Section.inverse {g : ℝ → ℝ} {A : Data} {s : ℝ} {i : Fin 2} {X : ℝ → Plane}
    (h : Section g A s i X) (hg : ContDiff ℝ ⊤ g) :
    ∀ᶠ x in 𝓝 (X s), x i = X s i → X (energy g A.R x) = x := by
  let j := Fin.rev i
  have hij (k : Fin 2) : k = i ∨ k = j := by fin_cases i <;> fin_cases k <;> simp [j]
  let f := fun t => X t j
  have hf : ContDiffAt ℝ ⊤ f s := (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) j).contDiffAt.comp _ h.smooth
  have hne : deriv f s ≠ 0 := by
    intro hn
    have hx : HasDerivAt X 0 s := by
      apply hasDerivAt_pi.mpr
      intro k
      rcases hij k with rfl | rfl
      · exact (hasDerivAt_const s _).congr_of_eventuallyEq h.fixed
      · have hd := (hf.differentiableAt (by simp)).hasDerivAt
        rw [hn] at hd
        exact hd
    have he := ((energy_smooth hg A.R).differentiable (by simp) (X s)).hasFDerivAt.comp_hasDerivAt s hx
    have he' : HasDerivAt (fun x : ℝ => x) 0 s := by
      rw [map_zero] at he
      exact he.congr_of_eventuallyEq (show (energy g A.R ∘ X) =ᶠ[𝓝 s] id from h.label).symm
    exact zero_ne_one (he'.unique (hasDerivAt_id' s))
  have ht : ∀ᶠ y in 𝓝 (X s j), ∃ t, X t j = y ∧ X t i = X s i ∧ energy g A.R (X t) = t := by
    change ∀ᶠ y in 𝓝 (f s), _
    rw [← (hf.hasStrictDerivAt (by simp)).map_nhds_eq hne,eventually_map]
    filter_upwards [h.fixed,h.label] with t h₁ h₂
    exact ⟨t,rfl,h₁,h₂⟩
  filter_upwards [(continuous_apply j).continuousAt.eventually ht] with x hx he
  obtain ⟨t,hj,hi,hlabel⟩ := hx
  have hx' : X t = x := by
    funext k
    rcases hij k with rfl | rfl
    · exact hi.trans he.symm
    · exact hj
  rw [← hx',hlabel]

theorem energy_constant {A : Data} (ha : A.regular) {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g)
    (hd : ∀ t, deriv g t = gPrime A t) {ε T : ℝ} (hT : 0 ≤ T) {z : ℝ → Plane}
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (velocity (ordinaryField A (0,ε)) (z t)) t) :
    energy g A.R (z T) = energy g A.R (z 0) := by
  have hz' (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (energy g A.R ∘ z) 0 t := by
    have h := hz t ht
    rw [zeroVelocity ha] at h
    have hx := hasDerivAt_pi.mp h 0
    have hy := hasDerivAt_pi.mp h 1
    have hder := (hg.differentiable (by simp) (z t 0)).hasDerivAt
    rw [hd] at hder
    have he := ((hder.comp t hx).add hy).add ((hy.pow 2).div_const (4*A.R))
    have hr := ha.2.2.1.ne'
    convert! he using 1
    simp [reference]
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (fun t ht => (hz' t ht).continuousAt.continuousWithinAt)
    (fun t ht => hz' t ⟨ht.1.le,ht.2.le⟩) intervalIntegrable_const
  simpa using sub_eq_zero.mp (by simpa using h.symm)

end Sextic.Degree
