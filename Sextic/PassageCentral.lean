module

public import Sextic.PassageInnerFinite
public import Sextic.PassageLeg

@[expose] public section

/-!
# Rational central crossing as a transition jet

At both boundaries the chart coordinate u is 1/(1+r^28). Conjugating
by this smoothly varying chart restores the physical horizontal
coordinate without changing the zero-width first variation.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Sextic.Passage

open Strip
namespace Inner

def enter (K : ℕ) : Transition := fun p => xi (coeff K) p.2 (edgeU p.1.1)
def leave (K : ℕ) : Transition := fun p => path K p.2 (edgeU p.1.1)

private theorem identity_jet {F : Transition} {a : ℝ}
    (h : ContDiffAt ℝ ⊤ F (Transition.base a)) (he : ∀ ε x, F ((0,ε),x) = x) :
    Transition.Jet F a 0 := by
  have hr := Transition.regular_of_smooth h
  refine ⟨hr, Eventually.of_forall (he 0), ?_⟩
  rw [horizontal_eq (hr.2.differentiableAt (by simp))]
  simp only [Transition.zeroWidth, he, deriv_const]

theorem charts {K : ℕ} (hK : 1 < K) (ho : Odd K) {a : ℝ} (ha : a ≠ 0) :
    Transition.Jet (enter K) a 0 ∧ Transition.Jet (leave K) a 0 := by
  let f := fun p : Sextic.Params => (p.2,edgeU p.1.1)
  have he : f (Transition.base a) = (a,1) := by simp [f,Transition.base]
  have hf : ContDiffAt ℝ ⊤ f (Transition.base a) :=
    contDiffAt_snd.prodMk (contDiffAt_const.div
      (contDiffAt_const.add (contDiffAt_fst.fst.pow 28)) (by norm_num [Transition.base]))
  constructor
  · apply identity_jet
    · have h := xi_smooth (c := coeff K) (show base a 1 ≠ 0 by simp [base])
      rw [← he] at h
      exact h.comp _ hf
    · intro ε x; simp [enter]
  · apply identity_jet
    · obtain ⟨g,hg,hg'⟩ := path_extension hK ho ha (show (1:ℝ) ∈ Icc 0 1 by simp)
      rw [← he] at hg hg'
      apply (hg.comp _ hf).congr_of_eventuallyEq
      filter_upwards [hf.continuousAt.eventually hg'] with p hp
      exact hp.2 (edgeU_mem _)
    · intro ε x; simp [leave,path_one hK]

variable {A : Degree.Data} {K : ℕ} {δ a s : ℝ} {hd : δ ≤ 1}

theorem limiting (P : Crossing A K (orient A K a) hd a)
    (hK : 1 < K) (hc : (K : ℝ) = A.K) (ho : Odd K) (ha : a ≠ 0)
    (Q : FlowPatch (centralField K A.W a) a) (d : Width δ) (hd₀ : (d : ℝ) = 0) :
    ∀ᶠ p in 𝓝 (a,0,0), P.exitPoint p d = Q.exitPoint (p.1,p.2.1) := by
  refine limit_exit P (by simp [powerScale, hd₀]) Q ?_
  filter_upwards [states_nonzero ha] with f hf v
  rw [hd₀]
  exact limit_eq A hK hc ho a v _ (hf _)

theorem finite (P : Crossing A K s hd a)
    (hδ : 0 < δ) (hR : 0 < A.R) (hK : 1 < K) (hc : (K : ℝ) = A.K) (ho : Odd K)
    (hs : |s| = 1) (hsq : s^2 = 1) (ha : a ≠ 0) (he : ∀ t, A.E.eval t ≠ 0)
    (hz : ∀ᶠ p in 𝓝 (a,0,0), ∀ v, 0 < s * Z A K (params s v.1 v.2) (P.state p v)) :
    ∀ᶠ p in 𝓝 (Transition.base a), 0 < p.1.1 →
      Degree.Leg (perturbed A p.1.1 p.1.2) (-2*A.R)
        ![leave K p,-s*p.1.1^2]
        ![Transition.comp (leave K) (endpoint hδ P) p,s*p.1.1^2] := by
  have hn := (P.state_zero ▸ P.state_smooth.continuousAt.tendsto).eventually (states_nonzero ha)
  have ht := continuous_reorder.tendsto (Transition.base a)
  have hb : ∀ᶠ p in 𝓝 (Transition.base a), p.1.1 < δ :=
    (continuous_fst.fst.tendsto (Transition.base a)).eventually (eventually_lt_nhds hδ)
  filter_upwards [ht.eventually (finite_ode P), ht.eventually hz, ht.eventually hn, hb]
    with p hp hsign hne hδ' hr
  let r := clipped hδ p.1.1
  have heq : (r : ℝ) = p.1.1 := clipped_eq hδ ⟨hr.le,hδ'.le⟩
  have hr' : 0 < (r : ℝ) := heq.symm ▸ hr
  obtain ⟨hl,hu,hd'⟩ := hp r (pow_pos hr' 30)
  let f := fun v => P.state (reorder p) (r,v)
  let t := fun v => T K (params s r v) (f v)
  have hcf : Continuous f := (P.state _).continuous.comp (continuous_const.prodMk continuous_id)
  have hnf : ∀ v, f v ≠ 0 := fun v => hne (r,v)
  have hct : Continuous t := T_continuous hK ho hcf hnf s r
  have hh := pullback (ε := p.1.2) hK hc ho hr' hs hsq hnf (fun v => hsign (r,v))
    (by
      change ∀ v, _ → HasDerivAt f (p.1.2 * (_ + _) + p.1.1 * _) v at hd'
      rw [← heq] at hd'
      exact hd')
  have hK' : 1 < A.K := by rw [← hc]; exact_mod_cast hK
  have hV : (perturbed A r p.1.2).regular := ⟨pow_pos hr' _,hK',hR,he⟩
  have h := strip_leg (k := 30) (s := s) (cut := -2*A.R) (z₀ := 0)
    hV hr' hct.continuousOn (fun v _ => (hh.1 v).1)
    (fun v _ => by rw [zero_add]; exact (hh.1 v).2)
    (fun v hv => by rw [zero_add]; exact hh.2 v hv)
  change f (-((r:ℝ)^30)⁻¹) = p.2 at hl
  change f ((r:ℝ)^30)⁻¹ = endpoint hδ P p at hu
  have hed := edge_eq hr' hsq
  have hl' : t (-((r:ℝ)^30)⁻¹) = leave K p := by
    unfold t T
    rw [hl,hed.2,heq]; rfl
  have hu' : t ((r:ℝ)^30)⁻¹ = Transition.comp (leave K) (endpoint hδ P) p := by
    unfold t T
    rw [hu,hed.1,heq]; rfl
  rwa [hl',hu',heq,zero_add,zero_sub,← neg_mul] at h

end Inner

/-- Passage of the actual rational field from z=-s r² to z=s r².
The width r⁸ may tend to zero at fixed small perturbation. -/
theorem central_transition (A : Degree.Data) (K : ℕ) (a : ℝ) (hR : 0 < A.R)
    (hK : 1 < K) (hk : (K : ℝ) = A.K) (ho : Odd K) (hE : ∀ t, A.E.eval t ≠ 0)
    (ha : a ≠ 0) (hq : 0 < Inner.orient A K a * -Degree.gPrime A a)
    (hW : ∀ t ∈ uIcc a (a^K), 0 < Inner.orient A K a * A.W.eval t) :
    ∃ F : Transition, Transition.Jet F a (Real.pi / K * a ^ (K+1)) ∧
      ∀ᶠ p in 𝓝 (Transition.base a), 0 < p.1.1 →
        Degree.Leg (perturbed A p.1.1 p.1.2) (-2*A.R)
          ![p.2,-Inner.orient A K a * p.1.1 ^ 2]
          ![F p,Inner.orient A K a * p.1.1 ^ 2] := by
  let s := Inner.orient A K a
  obtain ⟨δ,hδ,hd,P,hP⟩ := Inner.exists_crossing A K s hR hK hk ho ha hq (fun t _ => hE t) hW
  have hw : A.W.eval (a ^ K) ≠ 0 := right_ne_zero_of_mul (hW _ right_mem_uIcc).ne'
  obtain ⟨Q⟩ := exists_central hw
  have hjet := endpoint_jet hδ P Q
    (Inner.limiting P hK hk ho ha Q _ (clipped_eq hδ ⟨le_rfl,hδ.le⟩))
    (central_variation hw Q).self_of_nhds.2.1
  obtain ⟨henter,hleave⟩ := Inner.charts hK ho ha
  let G := Transition.comp (Inner.leave K) (endpoint hδ P)
  refine ⟨Transition.comp G (Inner.enter K), ?_, ?_⟩
  · simpa only [zero_add,add_zero] using henter.comp (hjet.comp hleave)
  · have hfe := Inner.finite P hδ hR hK hk ho (direction_abs _) (direction_sq _) ha hE hP
    have hc : Tendsto (Transition.advance (Inner.enter K))
        (𝓝 (Transition.base a)) (𝓝 (Transition.base a)) := by
      have h := (continuousAt_fst.prodMk henter.1.1.self_of_nhds.1).tendsto
      rw [henter.value] at h
      exact h
    filter_upwards [hc.eventually hfe] with p hp hr
    have h := hp hr
    have he : Inner.leave K (Transition.advance (Inner.enter K) p) = p.2 :=
      path_eq_of_xi hK (Inner.edgeU_mem _) rfl
    rw [he] at h
    exact h

end Sextic.Passage
