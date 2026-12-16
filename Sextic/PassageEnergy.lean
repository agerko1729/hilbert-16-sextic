module

public import Sextic.ChartOrder
public import Sextic.TailLeg

@[expose] public section

/-!
# Moving gates in the energy chart

Convert scalar transitions in the horizontal coordinate into energy
transitions on height sections. Tails have identically zero energy
variation at zero width, and the central jump acquires a factor g′.
-/

noncomputable section

open Set Filter Hilbert16
open scoped Topology

namespace Sextic.Passage

namespace Gates

variable {g : ℝ → ℝ} {A : Degree.Data} {s t z : ℝ}

def input (c : SectionChart g A.R t z s) (U : ℝ → ℝ) : Transition :=
  fun p => c.x (U p.1.1,p.2)

def output (g : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ) : Transition :=
  fun p => Tail.E g R p.2 (V p.1.1)

def gate (c : SectionChart g A.R t z s) (U : ℝ → ℝ) (p : ℝ × ℝ) : Plane :=
  c.atZ (U p.1) p.2

variable (c : SectionChart g A.R t z s) {U V : ℝ → ℝ}

theorem smooth_input (hU : ContDiff ℝ ⊤ U) (hx : ContDiffAt ℝ ⊤ c.x (U 0,s)) :
    ContDiffAt ℝ ⊤ (input c U) (Transition.base s) :=
  hx.comp (f := fun p : Sextic.Params => (U p.1.1,p.2)) _
    ((hU.comp contDiff_fst.fst).prodMk contDiff_snd).contDiffAt

theorem smooth_output (hg : ContDiff ℝ ⊤ g) (hV : ContDiff ℝ ⊤ V) :
    ContDiff ℝ ⊤ (output g A.R V) :=
  ((hg.comp contDiff_snd).add (hV.comp contDiff_fst.fst)).add
    (((hV.comp contDiff_fst.fst).pow 2).div_const _)

theorem gate_continuous (hU : Continuous U) (hu : U 0 = z) : ContinuousAt (gate c U) (0,s) := by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact c.smooth.continuousAt.comp_of_eq
      (((hU.comp continuous_fst).prodMk continuous_snd).continuousAt) (by simp [hu])
  · exact (hU.comp continuous_fst).continuousAt

theorem gate_away (ht : t ≠ 0) (hu : U 0 = z) : Degree.Away (-2*A.R) (gate c U (0,s)) := by
  left
  change c.x (U 0,s) ≠ 0
  rwa [hu,c.base]

private theorem stable_comp {F G : Transition} {s : ℝ}
    (hf : ∀ᶠ p in 𝓝 (Transition.base s), Transition.stable F p)
    (hg : ∀ᶠ p in 𝓝 (Transition.base (F (Transition.base s))), Transition.stable G p) :
    ∀ᶠ p in 𝓝 (Transition.base s), Transition.stable (Transition.comp G F) p := by
  have ha : ContinuousAt (Transition.advance F) (Transition.base s) :=
    continuousAt_fst.prodMk hf.self_of_nhds.1
  have he := hf.and (ha.tendsto.eventually hg)
  filter_upwards [he, eventually_eventually_nhds.mpr he] with p hp hh
  have ha' : ContinuousAt (Transition.advance F) p := continuousAt_fst.prodMk hp.1.1
  refine ⟨hp.2.1.comp ha',hp.2.2.1.comp (f := fun r => F (p.1,r)) p.2 hp.1.2.1,?_⟩
  have eq' : vertical (Transition.comp G F) =ᶠ[𝓝 p]
      fun q => vertical G (Transition.advance F q) * vertical F q :=
    hh.mono fun _ h => Transition.vertical_comp h.1 h.2
  exact ((hp.2.2.2.comp ha').mul hp.1.2.2).congr_of_eventuallyEq eq'

theorem strip_move (hg : ContDiff ℝ ⊤ g) (hU : ContDiff ℝ ⊤ U) (hV : ContDiff ℝ ⊤ V)
    (hu : U 0 = z) (hv : V 0 = z) {F : Transition} {f : ℝ} (hj : Transition.Jet F t f)
    (hl : ∀ᶠ p in 𝓝 (Transition.base t), 0 < p.1.1 →
      Degree.Leg (perturbed A p.1.1 p.1.2) (-2*A.R) ![p.2,U p.1.1] ![F p,V p.1.1]) :
    Move A s (deriv g t * f) (gate c U) (gate c V) := by
  let X := input c U
  let Y := output g A.R V
  let M := Transition.comp F X
  let G := Transition.comp Y M
  have hx : X (Transition.base s) = t := by change c.x (U 0,s) = _; rw [hu,c.base]
  have hm : M (Transition.base s) = t := by
    change F (Transition.base (X (Transition.base s))) = _
    rw [hx,hj.value]
  have hX : Transition.Regular X s := Transition.regular_of_smooth
    (smooth_input c hU (by rw [hu]; exact c.smooth))
  have hM : Transition.Regular M s := hX.comp (by rw [hx]; exact hj.1)
  have hG : Transition.Regular G s := hM.comp (Transition.regular_of_smooth
    (smooth_output (A := A) hg hV).contDiffAt)
  have ht : Tendsto (Transition.advance X) (𝓝 (Transition.base s)) (𝓝 (Transition.base t)) := by
    have h : ContinuousAt (Transition.advance X) (Transition.base s) :=
      continuousAt_fst.prodMk hX.1.self_of_nhds.1
    convert h.tendsto using 1
    simp only [Transition.advance,hx]
    rfl
  refine ⟨G,⟨hG,?_,?_⟩,?_⟩
  · have hc : Tendsto (fun x : ℝ => c.x (z,x)) (𝓝 s) (𝓝 t) := by
      have h : Tendsto c.x (𝓝 (z,s)) (𝓝 t) := by
        simpa only [c.base] using c.smooth.continuousAt.tendsto
      exact h.comp (continuousAt_const.prodMk continuousAt_id)
    have h : ContinuousAt (fun x : ℝ => (z,x)) s := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually hj.2.1, h.eventually c.energy] with x he hcx
    change Tail.E g A.R (F (Transition.base (c.x (U 0,x)))) (V 0) = x
    rw [hu,hv,he]
    exact hcx
  · rw [horizontal_eq (hG.2.differentiableAt (by simp))]
    change deriv (fun ε => Tail.E g A.R (F ((0,ε),c.x (U 0,s))) (V 0)) 0 = _
    rw [hu,hv,c.base]
    have hd := (hj.1.2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 t))
    change HasDerivAt (fun ε => F ((0,ε),t)) (horizontal (Transition.zeroWidth F) (0,t)) 0 at hd
    rw [hj.2.2] at hd
    have hd' := ((hg.differentiable (by simp) t).hasDerivAt.comp_of_eq 0 hd hj.value.symm)
    exact ((hd'.add_const z).add_const (z^2/(4*A.R))).deriv
  · have hs : Tendsto (fun p : Sextic.Params => (M p,V p.1.1))
        (𝓝 (Transition.base s)) (𝓝 (t,z)) := by
      have h := (hM.1.self_of_nhds.1.prodMk (hV.continuous.comp continuous_fst.fst).continuousAt).tendsto
      change Tendsto _ _ (𝓝 (M (Transition.base s),V 0)) at h
      rwa [hm,hv] at h
    filter_upwards [ht.eventually hl, hs.eventually c.inverse] with p hp he hr
    change Degree.Leg _ _ ![X p,U p.1.1] ![c.x (V p.1.1,G p),V p.1.1]
    change c.x (V p.1.1,G p) = M p at he
    rw [he]
    exact hp hr

end Gates

namespace Gates

variable {g : ℝ → ℝ} {A : Degree.Data} {s t z b : ℝ}

private theorem jet_of_identity {F : Transition} {x : ℝ}
    (hs : ∀ᶠ p in 𝓝 (Transition.base x), Transition.stable F p)
    (he : Transition.zeroWidth F =ᶠ[𝓝 (0,x)] Prod.snd) : Transition.Jet F x 0 := by
  have hd : ContDiffAt ℝ ⊤ (Transition.zeroWidth F) (0,x) :=
    contDiffAt_snd.congr_of_eventuallyEq he
  refine ⟨⟨hs,hd⟩,?_,?_⟩
  · have h : ContinuousAt (fun y : ℝ => ((0 : ℝ),y)) x := continuousAt_const.prodMk continuousAt_id
    exact h.eventually he
  · rw [horizontal_eq (hd.differentiableAt (by simp))]
    have h : ContinuousAt (fun y : ℝ => (y,x)) 0 := continuousAt_id.prodMk continuousAt_const
    exact ((hasDerivAt_const 0 x).congr_of_eventuallyEq (h.eventually he)).deriv

private def attach (U V : ℝ → ℝ) (p : Sextic.Params) : Tail.Space :=
  ((p.1,(U p.1.1,V p.1.1)),p.2)

private theorem continuous_attach {U V : ℝ → ℝ} (hU : Continuous U) (hV : Continuous V) :
    Continuous (attach U V) :=
  (continuous_fst.prodMk ((hU.comp continuous_fst.fst).prodMk
    (hV.comp continuous_fst.fst))).prodMk continuous_snd

private theorem stable_attach {U V : ℝ → ℝ} {p : Sextic.Params} {F : Tail.Space → ℝ}
    (hc : Continuous (attach U V)) (hF : Tail.stable F (attach U V p)) :
    Transition.stable (F ∘ attach U V) p :=
  ⟨hF.1.comp hc.continuousAt, hF.2.1, hF.2.2.comp hc.continuousAt⟩

/-- Both heights may move with the width, provided the tail at positive
width stays outside both strips and is traversed in the desired direction. -/
theorem tail_move (c : SectionChart g A.R t z s) (hA : A.regular)
    (hg : ContDiff ℝ ⊤ g) (hd : ∀ x, deriv g x = Degree.gPrime A x)
    (ht : t ≠ 0) (hb : 0 < b * -Degree.gPrime A t) :
    ∀ᶠ y in 𝓝 (z,z), ∀ U V : ℝ → ℝ, ContDiff ℝ ⊤ U → ContDiff ℝ ⊤ V →
      (U 0,V 0) = y → (∀ᶠ r in 𝓝 (0:ℝ), 0 < r → Tail.outsideBand A b r (U r,V r)) →
      Move A s 0 (gate c U) (gate c V) := by
  obtain ⟨F,hF₀,hF⟩ := Tail.flow (z := z) hA ht hb
  let I := fun y : ℝ × ℝ => (y.1,s)
  let Q := fun y : ℝ × ℝ => ((((0 : ℝ),(0 : ℝ)),y),c.x (I y))
  let O := fun p : Tail.Space => (F p,p.1.2.2)
  have hi : Tendsto I (𝓝 (z,z)) (𝓝 (z,s)) :=
    (continuous_fst.prodMk continuous_const).tendsto (z,z)
  have hQ : Tendsto Q (𝓝 (z,z)) (𝓝 (Tail.start z t)) := by
    have hh : ContinuousAt Q (z,z) := (continuousAt_const.prodMk continuousAt_id).prodMk
      (c.smooth.continuousAt.comp_of_eq (continuousAt_fst.prodMk continuousAt_const) rfl)
    simpa only [Q,I,Tail.start,c.base] using hh.tendsto
  have hO : Tendsto O (𝓝 (Tail.start z t)) (𝓝 (t,z)) := by
    have hh : ContinuousAt O (Tail.start z t) :=
      hF.self_of_nhds.1.1.prodMk continuousAt_fst.snd.snd
    have he : O (Tail.start z t) = (t,z) := by unfold O; rw [hF₀]; rfl
    simpa only [he] using hh.tendsto
  have h := hF.and (hO.eventually c.inverse)
  filter_upwards [hQ.eventually (eventually_eventually_nhds.mpr h),
    hi.eventually (c.smooth.eventually (by simp)),
    hi.eventually (eventually_eventually_nhds.mpr c.energy)] with y hf hc hen U V hU hV he hband
  subst y
  let X := input c U
  let M := F ∘ attach U V
  let Y := output g A.R V
  let G := Transition.comp Y (Transition.comp M X)
  have hX : Transition.Regular X s := Transition.regular_of_smooth (smooth_input c hU hc)
  have ha := continuous_attach hU.continuous hV.continuous
  have hq : Tendsto (attach U V) (𝓝 (Transition.base (X (Transition.base s)))) (𝓝 (Q (U 0,V 0))) :=
    ha.tendsto _
  have hq' : Tendsto (attach U V ∘ Transition.advance X) (𝓝 (Transition.base s))
      (𝓝 (Q (U 0,V 0))) := hq.comp (continuousAt_fst.prodMk hX.1.self_of_nhds.1).tendsto
  have hM : ∀ᶠ p in 𝓝 (Transition.base (X (Transition.base s))), Transition.stable M p :=
    (hq.eventually hf).mono fun p hp => stable_attach ha hp.1.1
  have hG : ∀ᶠ p in 𝓝 (Transition.base s), Transition.stable G p :=
    stable_comp (stable_comp hX.1 hM) (Transition.regular_of_smooth
      (smooth_output (A := A) hg hV).contDiffAt).1
  have hcurve : ∀ᶠ p in 𝓝 (Transition.base s),
      Nonempty (Tail.Curve A b (attach U V (Transition.advance X p)) (Transition.comp M X p)) ∧
      c.x (V p.1.1,G p) = Transition.comp M X p :=
    (hq'.eventually hf).mono fun p hp => ⟨hp.1.2,hp.2⟩
  refine ⟨G, jet_of_identity hG ?_, ?_⟩
  · have hz : Tendsto (fun p : ℝ × ℝ => (((0 : ℝ),p.1),p.2)) (𝓝 (0,s))
        (𝓝 (Transition.base s)) :=
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).tendsto (0,s)
    have he : Tendsto (fun p : ℝ × ℝ => (U 0,p.2)) (𝓝 (0,s)) (𝓝 (I (U 0,V 0))) :=
      (continuous_const.prodMk continuous_snd).tendsto (0,s)
    filter_upwards [hz.eventually hcurve,he.eventually hen] with p hp hen'
    obtain ⟨u⟩ := hp.1
    have hge : ∀ x, HasDerivAt g (Degree.gPrime A x) x :=
      fun x => (hd x) ▸ (hg.differentiable (by simp) x).hasDerivAt
    exact (u.preserve hA.2.2.1.ne' hge rfl).trans hen'
  · have hb : ∀ᶠ p in 𝓝 (Transition.base s), 0 < p.1.1 → Tail.outsideBand A b p.1.1 (U p.1.1,V p.1.1) :=
      (continuous_fst.fst.tendsto (Transition.base s)).eventually hband
    filter_upwards [hcurve,hb] with p hp hb hr
    obtain ⟨u⟩ := hp.1
    change Degree.Leg _ _ ![X p,U p.1.1] ![c.x (V p.1.1,G p),V p.1.1]
    rw [hp.2]
    exact u.leg hA hr (hb hr)

end Gates

end Sextic.Passage
