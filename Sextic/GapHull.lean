module

public import Sextic.ReferenceCircuit

@[expose] public section

/-!
# The interval spanned by the section windows

At the largest selected energy all real crossings are strictly between
the two side sections. Beyond either section the rational function exceeds
that energy, by continuity and its value at the corresponding turn.
-/
noncomputable section
open Set
namespace Sextic.Gap

variable {m K : ℕ}

private theorem above_on_tails (a : Spectrum m K) (v : Turning.Far a.u)
    {h s : ℝ} (hR : 0 < Turning.radius a.u h) (hg : Turning.Geometry v h s)
    (ho : Oriented a.u a.W K s) : ∀ t, 1 ≤ |t| → s < a.u.gReal t := by
  intro t ht
  by_contra! hh
  have hc := (Scales.gReal_smooth a.ppos).continuous
  rcases le_total t 0 with hn|hn
  · rw [abs_of_nonpos hn] at ht
    have ht' : t ∈ Iic (-1:ℝ) := by change t ≤ -1; linarith
    have hw : s ≤ a.u.gReal (v.minus.t h s) := by rw [hg.left_eq]; linarith
    obtain ⟨x,hx,he⟩ := isPreconnected_Iic.intermediate_value ht' hg.left.le hc.continuousOn ⟨hh,hw⟩
    exact not_le_of_gt (abs_lt.mp (ho x he).2.1).1 hx
  · rw [abs_of_nonneg hn] at ht
    have hw : s ≤ a.u.gReal (v.plus.t h s) := by rw [hg.right_eq]; linarith
    obtain ⟨x,hx,he⟩ := isPreconnected_Ici.intermediate_value
      (show t ∈ Ici (1:ℝ) from ht) hg.right.le hc.continuousOn ⟨hh,hw⟩
    exact not_le_of_gt (abs_lt.mp (ho x he).2.1).2 hx

theorem hull (a : Spectrum m K) (v : Turning.Far a.u) {h : ℝ}
    (hm : 2 ≤ m) (hK : 3 ≤ K) (hR : (m:ℝ) < Turning.radius a.u h)
    (hg : ∀ s ∈ Icc 0 (m:ℝ), Turning.Geometry v h s) :
    let R := Turning.radius a.u h
    let Y := phaseOrdinate R a.e
    ∃ l r : ℝ, l ≤ r ∧ (∃ i θ, θ ∈ window K ∧ Y i θ = l) ∧
      (∃ i θ, θ ∈ window K ∧ Y i θ = r) ∧
      (∀ i θ, θ ∈ window K → Y i θ ∈ Icc l r) ∧
      ∀ y ∈ Icc l r, ∃ s ∈ Ioc 0 (m:ℝ),
        y = ordinate m R s ∧ (∀ t, 1 ≤ |t| → a.u.gReal t ≠ s) := by
  let R := Turning.radius a.u h
  let S := ⋃ i, phaseEnergy a.e i '' window K
  have hS : IsCompact S :=
    isCompact_iUnion fun i => isCompact_Icc.image (phaseEnergy_contDiff a.e i).continuous
  have hi (i : Fin (m-1)) (θ : ℝ) (hθ : θ ∈ window K) : phaseEnergy a.e i θ ∈ S :=
    mem_iUnion_of_mem i ⟨θ,hθ,rfl⟩
  have hne : S.Nonempty := by
    let j : Fin (K-1) := ⟨0,by omega⟩
    let i : Fin (m-1) := ⟨0,by omega⟩
    exact ⟨_, hi i (phaseRoot K j) (Ioo_subset_Icc_self (phaseRoot_mem hK j))⟩
  obtain ⟨s₀,h₀,hle⟩ := hS.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨s₁,h₁,hge⟩ := hS.exists_isMaxOn hne continuous_id.continuousOn
  have hss : s₀ ≤ s₁ := hle h₁
  obtain ⟨i,θ,hθ,he⟩ := mem_iUnion.mp h₀
  obtain ⟨j,φ,hφ,hf⟩ := mem_iUnion.mp h₁
  have hs₀ : 0 < s₀ := by rw [← he]; exact (phaseEnergy_bounds (a.small i) θ).1
  have hs₁ : 0 < s₁ ∧ s₁ < m := by rw [← hf]; exact phaseEnergy_bounds (a.small j) φ
  have ht := above_on_tails a v ((Nat.cast_nonneg m).trans_lt hR)
    (hg s₁ ⟨hs₁.1.le,hs₁.2.le⟩) (hf ▸ a.oriented j φ hφ)
  have hy := (ordinate_strictAntiOn hR).antitoneOn
  refine ⟨ordinate m R s₁, ordinate m R s₀, hy hs₀ hs₁.1 hss,
    ⟨j,φ,hφ,congrArg (ordinate m R) hf⟩, ⟨i,θ,hθ,congrArg (ordinate m R) he⟩, ?_, ?_⟩
  · intro k τ hτ
    have h := hi k τ hτ
    have hs := (phaseEnergy_bounds (a.small k) τ).1
    exact ⟨hy hs hs₁.1 (hge h), hy hs₀ hs (hle h)⟩
  · intro y hh
    have hc : ContinuousOn (ordinate m R) (Icc s₀ s₁) := fun s hs =>
      (ordinate_contDiffAt hR (hs₀.trans_le hs.1)).continuousAt.continuousWithinAt
    obtain ⟨s,hs,hsy⟩ := intermediate_value_Icc' hss hc hh
    exact ⟨s, ⟨hs₀.trans_le hs.1,hs.2.trans hs₁.2.le⟩, hsy.symm,
      fun t hg => (hs.2.trans_lt (ht t hg)).ne'⟩

end Sextic.Gap
