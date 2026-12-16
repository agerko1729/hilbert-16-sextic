module

public import Sextic.DegreeSections

@[expose] public section

/-!
# Ordinary transitions between strip boxes

Both the incoming and outgoing sections are parametrized by energy. The
cleared flow is analytic near the compact reference traversal. At zero
width it conserves energy for every perturbation, so its first variation
is zero. At positive width we recover the original rational time.
-/

noncomputable section
namespace Sextic.Degree
open Hilbert16 Hilbert16.Continuation Set Filter Topology

private abbrev Pair := ℝ × ℝ

private theorem section_time {g : ℝ → ℝ} {A : Data} (ha : A.regular)
    {F : Evolution Pair} {q : State Pair} (hq : q.2 = (0,0)) {t s : ℝ}
    (hf : Regular (ordinaryField A) F (q,t)) {i : Fin 2} {X : ℝ → Plane}
    (hx : Section g A s i X) (he : F (q,t) = X s) (ho : Ordinary A (X s)) :
    ∃ H : State Pair → ℝ, H q = t ∧ ContDiffAt ℝ ⊤ H q ∧
      (∀ᶠ p in 𝓝 q, F (p,H p) i = X s i) ∧
      (∀ᶠ z in 𝓝 (q,t), F z i = X s i → z.2 = H z.1) ∧
      (∀ᶠ z in 𝓝 (q,t), Away (-2*A.R) (F z) ∨ z.2 = H z.1) := by
  let f := fun z : Source Pair => F z i
  have hd : ContDiffAt ℝ ⊤ f (q,t) :=
    (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) i).contDiffAt.comp _ hf.1.contDiffAt
  have hv : Sextic.vertical f (q,t) ≠ 0 := by
    have heq : Sextic.vertical f (q,t) = velocity (ordinaryField A q.2) (F (q,t)) i :=
      (hasDerivAt_pi.mp hf.2.self_of_nhds i).deriv
    rw [heq,hq,he,zeroVelocity ha,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero (zeroSpeed_positive ha ho).ne' hx.transverse
  obtain ⟨G,hG,hT,hs,hu⟩ := local_branch hd hv
  have he' : f (q,t) = X s i := congrFun he i
  rw [he'] at hG hT hs
  let H := fun p => G (p,X s i)
  have hh : ContDiffAt ℝ ⊤ H q := hG.comp q (contDiffAt_id.prodMk contDiffAt_const)
  have hu' : ∀ᶠ z in 𝓝 (q,t), F z i = X s i → z.2 = H z.1 := by
    filter_upwards [hu] with p hp h₀
    change f p = X s i at h₀
    rw [h₀] at hp
    exact hp.symm
  refine ⟨H,hT,hh,?_,hu',?_⟩
  · have ht : Tendsto (fun p : State Pair => (p,X s i)) (𝓝 q) (𝓝 (q,X s i)) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    exact (ht.eventually hs).mono fun p hp => hp.1
  · rcases hx.safe with h|⟨rfl,h⟩
    · rw [← he] at h
      exact (hf.1.continuousAt.eventually h.eventually).mono fun _ hz => Or.inl hz
    filter_upwards [hu'] with z hz
    by_cases he : F z 0 = 0
    · exact Or.inr (hz (he.trans h.symm))
    · exact Or.inl (Or.inl he)

private theorem stable_ordinary {V : Pair → Field} {F : Evolution Pair} {q : State Pair}
    {T cut : ℝ} (hT : 0 < T) (hF : Runs V F q T) {H G : State Pair → ℝ}
    (hc : ContinuousAt H q) (he : H q = T)
    (hG : ∀ᶠ z in 𝓝 (q,0), Away cut (F z) ∨ z.2 = G z.1)
    (hH : ∀ᶠ z in 𝓝 (q,T), Away cut (F z) ∨ z.2 = H z.1)
    (havoid : ∀ t ∈ Ioo 0 T, Away cut (F (q,t))) :
    ∀ᶠ p in 𝓝 q, ∀ t ∈ Icc 0 (H p), ODE V F (p,t) ∧
      (Away cut (F (p,t)) ∨ t = G p ∨ t = H p) := by
  let M := fun z : Source Pair => (z.1, z.2 * H z.1)
  have hnear : ∀ᶠ p in 𝓝 q, ∀ t ∈ Icc (0:ℝ) 1, ODE V F (M (p,t)) ∧
      (Away cut (F (M (p,t))) ∨ t*H p = G p ∨ t*H p = H p) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have ht' : t*T ∈ Icc 0 T :=
      ⟨mul_nonneg ht.1 hT.le, by simpa using mul_le_mul_of_nonneg_right ht.2 hT.le⟩
    have hm : ContinuousAt M (q,t) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (hc.comp_of_eq continuousAt_fst rfl))
    have hm' : Tendsto M (𝓝 (q,t)) (𝓝 (q,t*T)) := by
      rw [← he]
      exact hm
    have hf := hF.2 (t*T) ht'
    have hp : ∀ᶠ z in 𝓝 (q,t*T), Away cut (F z) ∨ z.2 = G z.1 ∨ z.2 = H z.1 := by
      rcases ht'.1.eq_or_lt with h|h
      · rw [←h]
        exact hG.mono fun _ hz => hz.imp_right Or.inl
      rcases ht'.2.eq_or_lt with h'|h'
      · rw [h']
        exact hH.mono fun _ hz => hz.imp_right Or.inr
      exact (hf.1.continuousAt.eventually (havoid _ ⟨h,h'⟩).eventually).mono fun _ hz => Or.inl hz
    exact hm'.eventually (hf.2.and hp)
  filter_upwards [hnear, hc.eventually (lt_mem_nhds (he.symm ▸ hT))] with p hp hpos t ht
  have hm : t/H p ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).mpr ht.2⟩
  simpa only [M, div_mul_cancel₀ t hpos.ne'] using hp _ hm

private theorem Leg.from_cleared {A : Data} (ha : A.regular) {cut T : ℝ} (hT : 0 < T)
    {z : ℝ → Plane}
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt z (velocity (clearedField A) (z t)) t)
    (haway : ∀ t ∈ Ioo 0 T, Away cut (z t)) :
    Leg A cut (z 0) (z T) := by
  have hc : ContinuousOn z (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  refine Leg.reparam ha hT hc ((denominator A).continuous_eval.comp_continuousOn hc)
    (fun t ht => denominator_pos ha _) ?_ haway
  intro t ht
  simpa only [Function.comp_apply,cleared_velocity ha] using hd _ ⟨ht.1.le,ht.2.le⟩

theorem ReferenceLeg.journey {g : ℝ → ℝ} {A : Data} {i j : Fin 2} {s : ℝ}
    {X Y : ℝ → Plane} (ha : A.regular) (hg : ContDiff ℝ ⊤ g)
    (hd : ∀ t, deriv g t = gPrime A t) (hx : Section g A s i X) (hy : Section g A s j Y)
    (h : ReferenceLeg A (-2*A.R) (X s) (Y s)) : Journey A s 0 X Y := by
  obtain ⟨T,hT,F,hF,hfin,ho₀,ho₁,haway⟩ := h.runs ha
  let q : State Pair := (X s,(0,0))
  have hstart : F (q,0) = X s := hF.1.self_of_nhds
  have hf₀ := hF.2 0 ⟨le_rfl,hT.le⟩
  have hf₁ := hF.2 T ⟨hT.le,le_rfl⟩
  obtain ⟨G,_,_,_,hUG,hG⟩ := section_time ha (q := q) rfl hf₀ hx hstart ho₀
  obtain ⟨H,heH,hcH,hout,_,hH⟩ := section_time ha (q := q) rfl hf₁ hy hfin ho₁
  have hfirst := stable_ordinary hT hF hcH.continuousAt heH hG hH haway
  let w := Transition.base s
  let L := fun p : Params => (X p.2,p.1)
  have hL : ContDiffAt ℝ ⊤ L w :=
    (hx.smooth.comp (f := Prod.snd) w contDiffAt_snd).prodMk contDiffAt_fst
  have htL : Tendsto L (𝓝 w) (𝓝 q) := hL.continuousAt
  let B := fun p : Params => F (L p,H (L p))
  have hB : ContDiffAt ℝ ⊤ B w := by
    have hp : ContDiffAt ℝ ⊤ (fun u : State Pair => (u,H u)) q :=
      contDiffAt_id.prodMk hcH
    rw [← heH] at hf₁
    have hb : ContDiffAt ℝ ⊤ (fun u : State Pair => F (u,H u)) (L w) :=
      hf₁.1.contDiffAt.comp q hp
    exact hb.comp w hL
  have htB : Tendsto B (𝓝 w) (𝓝 (Y s)) := by
    have hb : B w = Y s := by change F (q,H q) = Y s; rw [heH]; exact hfin
    rw [← hb]
    exact hB.continuousAt
  let M : Transition := fun p => energy g A.R (B p)
  have hsmooth : ContDiffAt ℝ ⊤ M w := (energy_smooth hg A.R).contDiffAt.comp w hB
  have hzero : ∀ᶠ p in 𝓝 w, G (L p) = 0 := by
    have hpair : Tendsto (fun p => (L p,(0 : ℝ))) (𝓝 w) (𝓝 (q,0)) :=
      htL.prodMk_nhds tendsto_const_nhds
    filter_upwards [hpair.eventually hUG, htL.eventually hF.1,
      continuousAt_snd.eventually hx.fixed] with p hp hi he
    exact (hp ((congrFun hi i).trans he)).symm
  have hpos := htL.eventually (hcH.continuousAt.eventually (lt_mem_nhds (heH.symm ▸ hT)))
  have hnear : ∀ᶠ p in 𝓝 w, (p.1.1 = 0 → M p = p.2) ∧
      (0 < p.1.1 → Leg (Passage.perturbed A p.1.1 p.1.2) (-2*A.R) (X p.2) (Y (M p))) := by
    filter_upwards [htL.eventually hF.1, htL.eventually hout, hzero, htL.eventually hfirst, hpos,
      htB.eventually (hy.inverse hg), continuousAt_snd.eventually hx.label] with p hi he hz hh hp hY hX
    let z := fun t => F (L p,t)
    have hi' : z 0 = X p.2 := hi
    have he' : Y (M p) = z (H (L p)) := hY he
    have hd' (t : ℝ) (ht : t ∈ Icc 0 (H (L p))) :
        HasDerivAt z (velocity (ordinaryField A p.1) (z t)) t := (hh t ht).1
    constructor
    · intro h₀
      have hq' : p.1 = (0,p.1.2) := Prod.ext h₀ rfl
      rw [hq'] at hd'
      have hconst := energy_constant ha hg hd hp.le hd'
      rw [hi',hX] at hconst
      exact hconst
    · intro hr
      rw [← hi',he']
      apply Leg.from_cleared (perturbed_regular ha hr _) hp hd'
      intro t ht
      rcases (hh t ⟨ht.1.le,ht.2.le⟩).2 with hu|hu|hu
      · exact hu
      · rw [hz] at hu; exact (ht.1.ne' hu).elim
      · exact (ht.2.ne hu).elim
  refine ⟨M,⟨Transition.regular_of_smooth hsmooth,?_,?_⟩,hnear.mono (fun _ h => h.2)⟩
  · have ht : Tendsto Transition.base (𝓝 s) (𝓝 w) :=
      (continuousAt_const.prodMk continuousAt_id).tendsto
    exact (ht.eventually hnear).mono fun u hu => hu.1 rfl
  · have ht : Tendsto (fun ε : ℝ => (((0:ℝ),ε),s)) (𝓝 0) (𝓝 w) :=
      ((continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const).tendsto
    have he : (fun ε : ℝ => Transition.zeroWidth M (ε,s)) =ᶠ[𝓝 0] fun _ => s :=
      (ht.eventually hnear).mono fun u hu => hu.1 rfl
    rw [horizontal_eq ((Transition.regular_of_smooth hsmooth).2.differentiableAt (by simp)),
      he.deriv_eq, deriv_const]

end Sextic.Degree
