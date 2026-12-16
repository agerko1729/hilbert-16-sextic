import Extras.AvoidBasics
import Sextic.TailLeg

/-! # Turns outside the rectangle, tail arcs -/
noncomputable section
open Filter Set Topology
namespace Sextic.Tail
open Degree Passage

theorem flow_avoid {A : Data} {z a b : ℝ} (h : A.regular) (ha : 1 < |a|)
    (hb : 0 < b * -gPrime A a) :
    ∃ F : Space → ℝ, F (start z a) = a ∧
      ∀ᶠ p in 𝓝 (start z a), stable F p ∧ (∃ u : Curve A b p (F p), ∀ v ∈ Icc (-1) 1, 1 < |u.t v|) := by
  obtain ⟨δ,hδ,hb'⟩ := small_box A (z:=z) h hb
  let C := coeffs z hδ
  obtain ⟨hF,hS⟩ := regular A C h (fun p hp => right_ne_zero_of_mul (hb' p hp).ne')
  obtain ⟨P⟩ := Family.exists_patch (w:=scale.main) (e:=scale.error)
    (Family.Acts.scalar 0) hF.acts hS.acts
  let m : Space → Family.Params × D := fun p => (reorder p,settings p)
  have hm : Continuous m := reorder_cont.prodMk settings_cont
  let F : Space → ℝ := fun p => P.exitPoint (reorder p) (settings p)
  let t := fun p v => P.state (reorder p) (settings p,v)
  have ht : Tendsto reorder (𝓝 (start z a)) (𝓝 (a,0,0)) := by
    simpa only [reorder_zero] using reorder_cont.tendsto (start z a)
  have tt (v : ℝ) : t (start z a) v = a := by
    unfold t; rw [reorder_zero,P.state_zero,Family.flat_apply]
  have hstate : ∀ᶠ p in 𝓝 (start z a), ∀ v ∈ Icc (-1:ℝ) 1,
      C.atTime (settings p,v) = (p.1.1.1,height p.1.2 v) ∧
      0 < b * Z A (p.1.1.1,height p.1.2 v) (t p v) ∧ 1 < |t p v| := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro v _
    let u := fun p : Space × ℝ => (p.1.1.1.1,height p.1.1.2 p.2)
    have hc : Continuous u := by unfold u height mid step; fun_prop
    have hu : u (start z a,v) = (0,z) := by simp [u,start,height,mid,step]
    have hbox : box z δ ∈ 𝓝 (0,z) := by
      exact prod_mem_nhds (Icc_mem_nhds (by linarith) hδ) (Icc_mem_nhds (by linarith) (by linarith))
    have hsc : ContinuousAt (fun p : Space × ℝ => t p.1 p.2) (start z a,v) := by
      have hc2 : ContinuousAt (fun p : Space × ℝ => (reorder p.1,(settings p.1,p.2))) (start z a,v) :=
        ((reorder_cont.comp continuous_fst).prodMk
          ((settings_cont.comp continuous_fst).prodMk continuous_snd)).continuousAt
      exact (Family.evaluated_continuous P.state_smooth (settings (start z a),v)).1.comp_of_eq hc2
        (by simp only [reorder_zero])
    have hc' : ContinuousAt (fun p : Space × ℝ => b * Z A (u p) (t p.1 p.2)) (start z a,v) :=
      continuousAt_const.mul ((Z_cont A h).continuousAt.comp (hc.continuousAt.prodMk hsc))
    have hv : 0 < b * Z A (u (start z a,v)) (t (start z a) v) := by rw [hu,tt,(zero A z a).1]; exact hb
    filter_upwards [(hu ▸ hc.tendsto (start z a,v)).eventually hbox,
      hc'.tendsto.eventually (lt_mem_nhds hv),hsc.abs.tendsto.eventually (lt_mem_nhds ((tt v).symm ▸ ha))]
      with q hv h1 h2
    refine ⟨?_,h1,h2⟩
    exact Prod.ext (clip_eq (by simpa only [zero_sub,zero_add] using hv.1)) (clip_eq hv.2)
  have hv : ∀ᶠ p in 𝓝 (start z a), stable F p ∧ (∃ u : Curve A b p (F p), ∀ v ∈ Icc (-1) 1, 1 < |u.t v|) := by
    filter_upwards [ht.eventually (Strip.finite_ode P),ht.eventually P.stability,hstate] with p hp hs he
    obtain ⟨h₁,h₂,h₃⟩ := hs (settings p)
    have hc : stable F p :=
      ⟨h₂.comp (f:=m) (x:=p) hm.continuousAt,h₁,h₃.comp (f:=m) (x:=p) hm.continuousAt⟩
    obtain ⟨hl,hr,hd⟩ := hp (settings p) zero_lt_one
    simp only [scale,inv_one] at hl hr
    refine ⟨hc,⟨t p,hl,hr,(P.state _).continuous.comp (continuous_const.prodMk continuous_id),
      fun v hv => ⟨(he v hv).2.1,abs_pos.mp (zero_lt_one.trans (he v hv).2.2)⟩,?_⟩,
      fun v hv => (he v hv).2.2⟩
    intro v hv
    have heq := (he v ⟨hv.1.le,hv.2.le⟩).1
    have he' := hd v (by simpa only [scale,one_mul,abs_lt,mem_Ioo] using hv)
    simp only [scale,zero_mul,one_mul,mul_one,zero_add,heq] at he'
    change HasDerivAt (t p) ((step p.1.2*p.1.1.2)*_ + step p.1.2*_) v at he'
    convert he' using 1
    dsimp only [t]
    ring
  refine ⟨F,?_,hv⟩
  have hh := (ht.eventually (Strip.finite_ode P)).self_of_nhds (settings (start z a)) zero_lt_one
  have hh' := hh.2.1
  simp only [scale,inv_one] at hh'
  exact hh'.symm.trans (tt 1)
variable {A : Data} {b e : ℝ} {p : Space}

theorem Curve.leg_avoid (c : Curve A b p e) (h : A.regular) (hr : 0 < p.1.1.1)
    (hsafe : ∀ v ∈ Icc (-1) 1, 1 < |c.t v|)
    (hband : outsideBand A b p.1.1.1 p.1.2) :
    Avoid.Leg (perturbed A p.1.1.1 p.1.1.2) (-2*A.R) ![p.2,p.1.2.1] ![e,p.1.2.2] := by
  let r := p.1.1.1
  let ε := p.1.1.2
  let y := p.1.2
  let V := perturbed A r ε
  have hv : V.regular := ⟨pow_pos hr _,h.2⟩
  have hy : 0 < b * step y := hband.1
  have hs (v : ℝ) (hx : v ∈ Icc (-1) 1) :
      0 < step y * rational V ![c.t v, height y v] 1 ∧
      Passage.slope V (c.t v) (height y v) =
        slow A (r,height y v) (c.t v) + ε*fast A (r,height y v) (c.t v) := by
    obtain ⟨h₁,h₂⟩ := hband.2 _ (height_between y hx)
    have hpos := (c.sign v hx).1
    refine ⟨?_,slope_exact A ε _ hr h₁ h₂ (right_ne_zero_of_mul hpos.ne')⟩
    change 0 < step y * Degree.Z (perturbed A p.1.1.1 ε) (c.t v) (height y v)
    rw [← (outside A ε _ hr h₁ h₂).1]
    rcases mul_pos_iff.mp hy with h | h
    · exact mul_pos h.2 ((mul_pos_iff_of_pos_left h.1).mp hpos)
    · exact mul_pos_of_neg_of_neg h.2 (neg_of_mul_pos_right hpos h.1.le)
  have hd (v : ℝ) (hx : v ∈ Ioo (-1) 1) :
      HasDerivAt c.t (step y * Passage.slope V (c.t v) (height y v)) v := by
    rw [(hs v ⟨hx.1.le,hx.2.le⟩).2]
    exact c.ode v hx
  have he := Avoid.Leg.graph (cut:=-2*A.R) (z₀:=mid y) (s:=step y) hv (by norm_num : (-1:ℝ)<1)
    c.cont.continuousOn (fun v hx => (hs v hx).1) hd
    (fun v hx => Or.inl (c.sign v ⟨hx.1.le,hx.2.le⟩).2)
    (fun v hx hbox => (hsafe v hx).not_le hbox.1)
  change Avoid.Leg V _ ![c.t (-1),height y (-1)] ![c.t 1,height y 1] at he
  rwa [height_start,height_finish,c.left,c.right] at he

end Sextic.Tail
