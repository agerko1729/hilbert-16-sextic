module

public import Sextic.PassageStrip
public import Sextic.Transition

@[expose] public section

/-! Endpoints in the parameter order shared with the return itinerary. -/

noncomputable section

open Set Filter
open scoped Topology

namespace Sextic.Passage

namespace Strip

variable {δ : ℝ} (hδ : 0 < δ)

def clipped (r : ℝ) : Width δ :=
  ⟨max 0 (min δ r), le_max_left _ _, max_le hδ.le (min_le_left _ _)⟩

theorem clipped_eq {r : ℝ} (h : r ∈ Icc 0 δ) : (clipped hδ r : ℝ) = r := by
  simp [clipped, max_eq_right h.1, min_eq_right h.2]

theorem continuous_clipped : Continuous (clipped hδ) :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

def reorder (p : Sextic.Params) : Family.Params := (p.2,p.1.2,p.1.1)

theorem continuous_reorder : Continuous reorder :=
  continuous_snd.prodMk (continuous_fst.snd.prodMk continuous_fst.fst)

variable {S : Scale (Width δ)} {F G H : Width δ × ℝ → ℝ → ℝ} {a : ℝ}
  (P : Family.Patch S.main S.error F G H a)

def endpoint : Transition := fun p => P.exitPoint (reorder p) (clipped hδ p.1.1)

theorem stable_endpoint : ∀ᶠ p in 𝓝 (Transition.base a), Transition.stable (endpoint hδ P) p := by
  have hc : Continuous (fun p : Sextic.Params => (reorder p,clipped hδ p.1.1)) :=
    continuous_reorder.prodMk ((continuous_clipped hδ).comp continuous_fst.fst)
  filter_upwards [(continuous_reorder.tendsto (Transition.base a)).eventually P.stability]
    with p hp
  obtain ⟨h₁,h₂,h₃⟩ := hp (clipped hδ p.1.1)
  let f := fun q : Sextic.Params => (reorder q,clipped hδ q.1.1)
  exact ⟨h₂.comp (f := f) (x := p) hc.continuousAt, h₁,
    h₃.comp (f := f) (x := p) hc.continuousAt⟩

theorem endpoint_jet {L : ℝ → ℝ → ℝ} (Q : FlowPatch L a) {b : ℝ}
    (he : ∀ᶠ p in 𝓝 (a,0,0), P.exitPoint p (clipped hδ 0) = Q.exitPoint (p.1,p.2.1))
    (hv : HasDerivAt (fun ε => Q.exitPoint (a,ε)) b 0) :
    Transition.Jet (endpoint hδ P) a b := by
  have hc : Continuous (fun p : ℝ × ℝ => (p.2,p.1,(0 : ℝ))) :=
    continuous_snd.prodMk (continuous_fst.prodMk continuous_const)
  have he' : Transition.zeroWidth (endpoint hδ P) =ᶠ[𝓝 (0,a)]
      (fun p => Q.exitPoint (p.2,p.1)) := (hc.tendsto (0,a)).eventually he
  have hd : ContDiffAt ℝ ⊤ (Transition.zeroWidth (endpoint hδ P)) (0,a) :=
    (Q.exit_smooth.comp (f := fun p : ℝ × ℝ => (p.2,p.1)) (0,a)
      (contDiffAt_snd.prodMk contDiffAt_fst)).congr_of_eventuallyEq he'
  refine ⟨⟨stable_endpoint hδ P, hd⟩, ?_, ?_⟩
  · have hx : ContinuousAt (fun x : ℝ => ((0 : ℝ),x)) a :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hx.eventually he', Q.zero_variation] with x heq hq
    exact heq.trans hq.2.1
  · rw [horizontal_eq (hd.differentiableAt (by simp))]
    have hx : ContinuousAt (fun x : ℝ => (x,a)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    exact (hv.congr_of_eventuallyEq (hx.eventually he')).deriv

end Strip

end Sextic.Passage
