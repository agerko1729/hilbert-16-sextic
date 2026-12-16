module

public import Sextic.GapArc

@[expose] public section

/-! Gluing by intermediate values on the upper section. -/
noncomputable section
open Hilbert16 Set Filter Topology
namespace Sextic.Gap

variable {V : Field} {cut cap r s u v T : ℝ} {z : ℝ → Plane}

theorem Across.unique (h : Across V r u) (k : Across V r v) : u = v := by
  have aux {u v T S : ℝ} {z w : ℝ → Plane} (ht : 0 < T) (hle : T ≤ S)
      (h₀ : z 0 = w 0) (hu : z T = point u) (hv : w S = point v)
      (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (velocity V (z t)) t)
      (hw : ∀ t ∈ Icc 0 S, HasDerivAt w (velocity V (w t)) t)
      (ha : ∀ t ∈ Ioo 0 S, w t 0 ≠ 0) : u = v := by
    have he := Degree.agree_arc hz (fun t ht => hw t ⟨ht.1,ht.2.trans hle⟩) h₀ ⟨ht.le,le_rfl⟩
    rcases hle.eq_or_lt with rfl|hlt
    · exact injective_point (hu.symm.trans (he.trans hv))
    · exact (ha T ⟨ht,hlt⟩ (congrFun (he.symm.trans hu) 0)).elim
  obtain ⟨T,ht,z,hz,hu,hd,ha⟩ := h
  obtain ⟨S,hs,w,hw,hv,he,hb⟩ := k
  rcases le_total T S with le|le
  · exact aux ht le (hz.trans hw.symm) hu hv hd he hb
  · exact (aux hs le (hw.trans hz.symm) hv hu he hd ha).symm

theorem Across.after (h : Across V r u) (hv : Signs V cut) (hu : cut < u)
    (k : Degree.StrictHit V cut r s T z) : Across V u s := by
  obtain ⟨S,hs,w,hw,he,hd,ha⟩ := h
  have hst : S < T := by
    by_contra! hle
    have hh := Degree.agree_arc k.ode (fun t ht => hd t ⟨ht.1,ht.2.trans hle⟩)
      (k.start.trans hw.symm) ⟨k.positive.le,le_rfl⟩
    rcases hle.eq_or_lt with rfl|hlt
    · have := injective_point (k.finish.symm.trans (hh.trans he))
      linarith [k.outgoing]
    · exact ha T ⟨k.positive,hlt⟩ (congrFun (hh.symm.trans k.finish) 0)
  have hstart := (Degree.agree_arc hd (fun t ht => k.ode t ⟨ht.1,ht.2.trans hst.le⟩)
    (hw.trans k.start.symm) ⟨hs.le,le_rfl⟩).symm.trans he
  have hrun : Run V cut (point u) (point s) := by
    refine ⟨T-S,sub_pos.mpr hst,fun t => z (t+S),by simpa using hstart,
      by simpa using k.finish,?_,?_⟩
    · exact fun t ht => (k.ode (t+S) ⟨by linarith [ht.1],by linarith [ht.2]⟩).comp_add_const t S
    · exact fun t ht => k.clearance (t+S) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact hrun.across hv (Or.inl hu)

/-- An arc from a lower crossing to the upper section, in either field. -/
def Half (V : Field) (cut cap r : ℝ) : Prop :=
  r < cut ∧ ∃ y ∈ Ioo cut cap, Across V r y

theorem maps {S : Set ℝ} (hs : ∀ y, y ≠ cut → velocity V (point y) 0 ≠ 0)
    (h : ∀ r ∈ S, Half V cut cap r) :
    ∃ f : ℝ → ℝ, ContinuousOn f S ∧ InjOn f S ∧
      ∀ r ∈ S, cut < f r ∧ Across V r (f r) := by
  let f := Degree.returnMap V cap
  have main (r : ℝ) (hr : r ∈ S) :
      ContinuousAt f r ∧ cut < f r ∧ Across V r (f r) := by
    obtain ⟨hl,y,hy,hc⟩ := h r hr
    obtain ⟨T,z,hz⟩ := hc.run.strict (hl.trans (hy.1.trans hy.2)) hy.2
      (hs r hl.ne) (hs y hy.1.ne')
    have he : f r = y := Degree.returnMap_eq hz.toHit
    have hd := (hz.stable (κ:=0) (Hilbert16.constant_runs V)).1
    have hp : ContinuousAt (fun x : ℝ => ((0:ℝ),x)) r :=
      continuousAt_const.prodMk continuousAt_id
    refine ⟨hd.continuousAt.comp hp,?_,?_⟩
    · exact he.symm ▸ hy.1
    · exact he.symm ▸ hc
  refine ⟨f,fun r hr => (main r hr).1.continuousWithinAt,?_,fun r hr => (main r hr).2⟩
  intro s hs' t ht he
  have hr := (main s hs').2.2.reverse
  rw [he] at hr
  exact hr.unique (main t ht).2.2.reverse

theorem between {l r a b : ℝ} (hv : Signs V cut) (hlr : l ≤ r)
    (hl : ∃ T z, Degree.StrictHit V cut l a T z)
    (hr : ∃ T z, Degree.StrictHit V cut r b T z)
    (hf : ∀ x ∈ Icc l r, Half V cut cap x)
    (hg : ∀ y ∈ uIcc a b, Half (-V) cut cap y) :
    ∀ x ∈ Icc l r, ∃ y T z, Degree.StrictHit V cut x y T z := by
  have hs (x : ℝ) (hx : x ≠ cut) : velocity V (point x) 0 ≠ 0 :=
    (lt_or_gt_of_ne hx).elim (fun h => (hv.1 x h).ne) (fun h => (hv.2 x h).ne')
  have ht (x : ℝ) (hx : x ≠ cut) : velocity (-V) (point x) 0 ≠ 0 := by
    rw [neg_velocity,Pi.neg_apply]
    exact neg_ne_zero.mpr (hs x hx)
  obtain ⟨F,hF,hFi,hFa⟩ := maps hs hf
  obtain ⟨G,hG,_,hGa⟩ := maps ht hg
  have at_end (x y : ℝ) (hx : x ∈ Icc l r) (hy : y ∈ uIcc a b)
      (h : ∃ T z, Degree.StrictHit V cut x y T z) : F x = G y := by
    obtain ⟨T,z,hz⟩ := h
    exact ((hFa x hx).2.after hv (hFa x hx).1 hz).reverse.unique (hGa y hy).2
  have hla := at_end l a ⟨le_rfl,hlr⟩ left_mem_uIcc hl
  have hrb := at_end r b ⟨hlr,le_rfl⟩ right_mem_uIcc hr
  intro x hx
  have hmid : F x ∈ uIcc (G a) (G b) := by
    rw [← hla,← hrb]
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hlr hF hFi with hm | hm
    · exact mem_uIcc_of_le (hm.monotoneOn ⟨le_rfl,hlr⟩ hx hx.1)
        (hm.monotoneOn hx ⟨hlr,le_rfl⟩ hx.2)
    · rw [uIcc_comm]
      exact mem_uIcc_of_le (hm.antitoneOn hx ⟨hlr,le_rfl⟩ hx.2)
        (hm.antitoneOn ⟨le_rfl,hlr⟩ hx hx.1)
  obtain ⟨y,hy,he⟩ := intermediate_value_uIcc hG hmid
  have hback := (hGa y hy).2.reverse
  rw [neg_neg,he] at hback
  have hrun := (hFa x hx).2.run.join (cut:=cut) hback.run (Or.inr (hFa x hx).1)
  exact ⟨y,hrun.strict (hf x hx).1 (hg y hy).1 (hs x (hf x hx).1.ne)
    (hs y (hg y hy).1.ne)⟩

end Sextic.Gap
