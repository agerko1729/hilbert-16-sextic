module

public import Sextic.Journey

@[expose] public section

/-! Glue the patchwise limits of the positive-width first-return maps. -/

noncomputable section
open Set Filter Topology

namespace Sextic
open Transition

def reflectWidth (p : Params) : Params := ((|p.1.1|,p.1.2),p.2)

def fill (ret : Transition) : Transition := fun p =>
  if p.1.1 = 0 then limUnder (𝓝[>] (0:ℝ)) (fun r => ret ((r,p.1.2),p.2))
  else ret (reflectWidth p)

theorem fill_of_pos (ret : Transition) {p : Params} (hp : 0 < p.1.1) :
    fill ret p = ret p := by simp [fill,reflectWidth,hp.ne',abs_of_pos hp]

private theorem reflect_continuous : Continuous reflectWidth :=
  ((continuous_fst.fst.abs).prodMk continuous_fst.snd).prodMk continuous_snd

private theorem reflect_base (r : ℝ) : reflectWidth (base r) = base r := by
  simp [reflectWidth,base]

private theorem fill_near {ret M : Transition} {r : ℝ}
    (hc : ∀ᶠ p in 𝓝 (base r), ContinuousAt M p)
    (he : ∀ᶠ p in 𝓝 (base r), 0 < p.1.1 → ret p = M p) :
    fill ret =ᶠ[𝓝 (base r)] M ∘ reflectWidth := by
  have ht : Tendsto reflectWidth (𝓝 (base r)) (𝓝 (base r)) := by
    simpa only [reflect_base] using reflect_continuous.tendsto (base r)
  filter_upwards [ht.eventually he, hc, he.eventually_nhds] with p hpos hc' he'
  by_cases hz : p.1.1 = 0
  · have hfix : reflectWidth p = p := by simp [reflectWidth,abs_of_nonneg hz.ge]
    let line := fun t : ℝ => ((t,p.1.2),p.2)
    have hline : Tendsto line (𝓝[>] (0:ℝ)) (𝓝 p) := by
      have h : Continuous line := (continuous_id.prodMk continuous_const).prodMk continuous_const
      have h₀ : line 0 = p := by simp [line,←hz]
      simpa only [h₀] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hh : M ∘ line =ᶠ[𝓝[>] (0:ℝ)] ret ∘ line := by
      filter_upwards [hline.eventually he',self_mem_nhdsWithin] with t ht ht'
      exact (ht ht').symm
    rw [fill, ite_eq_left hz, Function.comp_apply, hfix]
    exact ((hc'.tendsto.comp hline).congr' hh).limUnder_eq
  · rw [fill,ite_eq_right hz]
    exact hpos (abs_pos.mpr hz)

private theorem slice_congr {M N : Transition} {p : Params} (h : N =ᶠ[𝓝 p] M ∘ reflectWidth) :
    (fun x => N (p.1,x)) =ᶠ[𝓝 p.2] (fun x => M ((reflectWidth p).1,x)) :=
  (continuousAt_const.prodMk continuousAt_id).eventually h

private theorem Jet.reflect_congr {M N : Transition} {r f : ℝ} (h : M.Jet r f)
    (he : N =ᶠ[𝓝 (base r)] M ∘ reflectWidth) : N.Jet r f := by
  have ht : Tendsto reflectWidth (𝓝 (base r)) (𝓝 (base r)) := by
    simpa only [reflect_base] using reflect_continuous.tendsto (base r)
  have he₀ : zeroWidth N =ᶠ[𝓝 (0,r)] zeroWidth M := by
    have hp : Tendsto (fun p : ℝ × ℝ => (((0:ℝ),p.1),p.2)) (𝓝 (0,r)) (𝓝 (base r)) :=
      ((continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd).tendsto
    filter_upwards [hp.eventually he] with p hp'
    simpa only [Function.comp_apply,reflectWidth,abs_zero,zeroWidth] using hp'
  have hv : vertical N =ᶠ[𝓝 (base r)] vertical M ∘ reflectWidth := by
    filter_upwards [he.eventually_nhds] with p hp
    exact (slice_congr hp).deriv_eq
  have ha : ∀ᶠ p in 𝓝 (base r), stable N p := by
    filter_upwards [ht.eventually h.1.1,he.eventually_nhds,hv.eventually_nhds] with p hp he' hv'
    exact ⟨(hp.1.comp reflect_continuous.continuousAt).congr_of_eventuallyEq he',
      hp.2.1.congr_of_eventuallyEq (slice_congr he'),
      (hp.2.2.comp reflect_continuous.continuousAt).congr_of_eventuallyEq hv'⟩
  refine ⟨⟨ha,h.1.2.congr_of_eventuallyEq he₀⟩,?_,?_⟩
  · have hs : Tendsto (fun t => ((0:ℝ),t)) (𝓝 r) (𝓝 (0,r)) :=
      (continuousAt_const.prodMk continuousAt_id).tendsto
    filter_upwards [hs.eventually he₀,h.2.1] with t he' ht'
    exact he'.trans ht'
  · unfold horizontal
    rw [he₀.fderiv_eq]
    exact h.2.2

theorem LocalReturn.fill {A : Degree.Data} {ret : Transition} {r f : ℝ}
    (h : LocalReturn A ret r f) :
    (Sextic.fill ret).Jet r f ∧ ∀ᶠ p in 𝓝 (base r), 0 < p.1.1 →
      ∃ T z, Degree.RationalHit (Passage.perturbed A p.1.1 p.1.2)
        (-2*A.R) p.2 (Sextic.fill ret p) T z := by
  obtain ⟨M,hM,hnear⟩ := h
  have hc := hM.1.1.mono (fun p hp => hp.1)
  have he := hnear.mono (fun p hp h => (hp h).1)
  refine ⟨Jet.reflect_congr hM (fill_near hc he),?_⟩
  filter_upwards [hnear] with p hp h
  rw [fill_of_pos ret h]
  exact (hp h).2

end Sextic
