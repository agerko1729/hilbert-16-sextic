module

public import Sextic.TailBox

@[expose] public section

/-! A bounded time interval of arbitrary small vertical length. -/
noncomputable section
open Filter Set Topology
namespace Sextic.Tail
open Degree Passage
abbrev Space := (Pair × Pair) × ℝ
def start (z a : ℝ) : Space := (((0,0),(z,z)),a)
def reorder (q : Space) : Family.Params := (q.2,step q.1.2*q.1.1.2,step q.1.2)
def settings (q : Space) : D := (q.1.1.1,q.1.2)
lemma reorder_cont : Continuous reorder := by unfold reorder step; fun_prop
lemma settings_cont : Continuous settings := by unfold settings; fun_prop
@[simp] lemma reorder_zero (z a : ℝ) : reorder (start z a) = (a,0,0) := by simp [reorder,start,step]

def stable (F : Space → ℝ) (p : Space) : Prop :=
  ContinuousAt F p ∧ DifferentiableAt ℝ (fun s => F (p.1,s)) p.2 ∧ ContinuousAt (vertical F) p

structure Curve (A : Data) (b : ℝ) (p : Space) (e : ℝ) where
  t : ℝ → ℝ
  left : t (-1) = p.2
  right : t 1 = e
  cont : Continuous t
  sign : ∀ v ∈ Icc (-1) 1, 0 < b * Z A (p.1.1.1,height p.1.2 v) (t v) ∧ t v ≠ 0
  ode : ∀ v ∈ Ioo (-1) 1, HasDerivAt t (step p.1.2 *
    (slow A (p.1.1.1,height p.1.2 v) (t v) + p.1.1.2*fast A (p.1.1.1,height p.1.2 v) (t v))) v

theorem flow {A : Data} {z a b : ℝ} (h : A.regular) (ha : a ≠ 0)
    (hb : 0 < b * -gPrime A a) :
    ∃ F : Space → ℝ, F (start z a) = a ∧
      ∀ᶠ p in 𝓝 (start z a), stable F p ∧ Nonempty (Curve A b p (F p)) := by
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
      0 < b * Z A (p.1.1.1,height p.1.2 v) (t p v) ∧ t p v ≠ 0 := by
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
      hc'.tendsto.eventually (lt_mem_nhds hv),hsc.eventually_ne ((tt v).symm ▸ ha)]
      with q hv h1 h2
    refine ⟨?_,h1,h2⟩
    exact Prod.ext (clip_eq (by simpa only [zero_sub,zero_add] using! hv.1)) (clip_eq hv.2)
  have hv : ∀ᶠ p in 𝓝 (start z a), stable F p ∧ Nonempty (Curve A b p (F p)) := by
    filter_upwards [ht.eventually (Strip.finite_ode P),ht.eventually P.stability,hstate] with p hp hs he
    obtain ⟨h₁,h₂,h₃⟩ := hs (settings p)
    have hc : stable F p :=
      ⟨h₂.comp (f:=m) (x:=p) hm.continuousAt,h₁,h₃.comp (f:=m) (x:=p) hm.continuousAt⟩
    obtain ⟨hl,hr,hd⟩ := hp (settings p) zero_lt_one
    simp only [scale,inv_one] at hl hr
    refine ⟨hc,⟨⟨t p,hl,hr,(P.state _).continuous.comp (continuous_const.prodMk continuous_id),
      fun v hv => (he v hv).2,?_⟩⟩⟩
    intro v hv
    have heq := (he v ⟨hv.1.le,hv.2.le⟩).1
    have he' := hd v (by simpa only [scale,one_mul,abs_lt,mem_Ioo] using hv)
    simp only [scale,zero_mul,mul_one,zero_add,heq] at he'
    change HasDerivAt (t p) ((step p.1.2*p.1.1.2)*_ + step p.1.2*_) v at he'
    convert he' using 1
    dsimp only [t]
    ring
  refine ⟨F,?_,hv⟩
  have hh := (ht.eventually (Strip.finite_ode P)).self_of_nhds (settings (start z a)) zero_lt_one
  have hh' := hh.2.1
  simp only [scale,inv_one] at hh'
  exact hh'.symm.trans (tt 1)
end Sextic.Tail
