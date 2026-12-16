module

public import Sextic.Journey

@[expose] public section

/-! Continuation of an inverse label and compact intervals with moving endpoints. -/
noncomputable section
open Hilbert16 Set Filter Topology
namespace Sextic.Gap

abbrev Pair := ℝ × ℝ

/-- At zero parameters the map is locally the identity. The intermediate
value theorem suffices to prescribe the exit label of a nearby transition. -/
theorem solve {F : Transition} {s f : ℝ} (hF : F.Jet s f)
    {P : Params → Prop} (hp : ∀ᶠ p in 𝓝 (Transition.base s), P p) :
    ∀ᶠ p in 𝓝 (Transition.base s), ∃ t, P (p.1,t) ∧ F (p.1,t) = p.2 := by
  have hc := (hF.1.1.mono (fun p h => h.1)).and hp
  have hb : Continuous Transition.base := continuous_const.prodMk continuous_id
  have ht := (hb.continuousAt.eventually hc.eventually_nhds).and hF.2.1
  obtain ⟨a,b,hab,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  obtain ⟨l,hal,hls⟩ := exists_between hab.1
  obtain ⟨r,hsr,hrb⟩ := exists_between hab.2
  have hlr := hls.trans hsr
  have hlt := h ⟨hal,hlr.trans hrb⟩
  have hrt := h ⟨hal.trans hlr,hrb⟩
  have hh : ∀ᶠ q : Pair in 𝓝 (0,0), ∀ t ∈ Icc l r, ContinuousAt F (q,t) ∧ P (q,t) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t hh =>
      (h ⟨hal.trans_le hh.1,hh.2.trans_lt hrb⟩).1
  have h₁ : ContinuousAt (fun p : Params => F (p.1,l)) (Transition.base s) :=
    hlt.1.self_of_nhds.1.comp_of_eq (continuousAt_fst.prodMk continuousAt_const) rfl
  have h₂ : ContinuousAt (fun p : Params => F (p.1,r)) (Transition.base s) :=
    hrt.1.self_of_nhds.1.comp_of_eq (continuousAt_fst.prodMk continuousAt_const) rfl
  have he₁ : F (Transition.base l) < s := by rw [hlt.2]; exact hls
  have he₂ : s < F (Transition.base r) := by rw [hrt.2]; exact hsr
  filter_upwards [continuousAt_fst.eventually hh, h₁.eventually_lt continuousAt_snd he₁,
    continuousAt_snd.eventually_lt h₂ he₂] with p hh h₁ h₂
  have hc' : ContinuousOn (fun t => F (p.1,t)) (Icc l r) :=
    fun t ht => ((hh t ht).1.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hlr.le hc' ⟨h₁.le,h₂.le⟩
  exact ⟨t,(hh t ht).2,he⟩

/-- Uniformity up to slightly moving endpoints. -/
theorem moving {P : Params → Prop} {F G : Pair → ℝ} {l r : ℝ}
    (hlr : l ≤ r) (hf : ContinuousAt F (0,0)) (hg : ContinuousAt G (0,0))
    (hl : F (0,0) = l) (hr : G (0,0) = r)
    (hP : ∀ y ∈ Icc l r, ∀ᶠ p in 𝓝 (Transition.base y), P p) :
    ∀ᶠ q : Pair in 𝓝 (0,0), ∀ y ∈ uIcc (F q) (G q), P (q,y) := by
  let J := fun (q : Pair) (t : ℝ) => (1-t)*F q + t*G q
  have hb (t : ℝ) (ht : t ∈ Icc 0 1) : J (0,0) t ∈ Icc l r := by
    simp only [J,hl,hr]
    constructor <;> nlinarith [ht.1,ht.2]
  have hc (t : ℝ) : ContinuousAt (fun p : Params => (p.1,J p.1 p.2)) (Transition.base t) :=
    continuousAt_fst.prodMk (((continuousAt_const.sub continuousAt_snd).mul
      (hf.comp_of_eq continuousAt_fst rfl)).add (continuousAt_snd.mul (hg.comp_of_eq continuousAt_fst rfl)))
  have hd : ∀ᶠ q : Pair in 𝓝 (0,0), ∀ t ∈ Icc (0:ℝ) 1, P (q,J q t) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (hc t).eventually (hP _ (hb t ht))
  filter_upwards [hd] with q hq y hy
  have hj : Continuous (J q) := by unfold J; fun_prop
  have he := intermediate_value_uIcc (a:=(0:ℝ)) (b:=1) hj.continuousOn
  simp only [J,sub_zero,one_mul,zero_mul,sub_self,add_zero,zero_add,
    uIcc_of_le zero_le_one] at he
  obtain ⟨t,ht,rfl⟩ := he hy
  exact hq t ht

end Sextic.Gap
