import Extras.LowerSpectrum
import Extras.Projective
import Extras.Trace
import Extras.CoprimeTransverse
import Sextic.ReferenceCircuit

/-!
# The selected zeros of the complete-trace displacement

The hypotheses on the fibre refer only to the pencil at a single
energy. All branch regularity and the local identity with the omitted
conjugate pair are derived before testing the derivative of the
displacement.
-/

noncomputable section
namespace Sextic.Residue
open Filter Topology
open Trace (val pencil)

private theorem scalar_inverse {𝕜 : Type*} [RCLike 𝕜] (g : 𝕜 → 𝕜) {z s : 𝕜}
    (hs : g z = s) (h : ContDiffAt 𝕜 ⊤ g z) (hn : deriv g z ≠ 0) :
    ∃ w : 𝕜 → 𝕜, w s = z ∧ DifferentiableAt 𝕜 w s ∧ ∀ᶠ t in 𝓝 s, g (w t) = t := by
  subst s
  have hd := h.hasStrictDerivAt le_top
  have hf := hd.hasStrictFDerivAt_equiv hn
  exact ⟨hd.localInverse g _ _ hn, hf.localInverse_apply_image,
    (hd.to_localInverse hn).hasDerivAt.differentiableAt, hf.eventually_right_inverse⟩

private lemma smooth_val (p : Polynomial ℝ) : ContDiff ℂ ⊤ (val p) := by
  change ContDiff ℂ ⊤ (fun z : ℂ => p.eval₂ Complex.ofRealHom z)
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum]
  apply ContDiff.sum
  exact fun _ _ => contDiff_const.mul (contDiff_id.pow _)

variable {m : ℕ} (u : Scales m)

private theorem smooth_g {z : ℂ} (hE : val u.E z ≠ 0) : ContDiffAt ℂ ⊤ u.g z := by
  apply ((smooth_val u.N).contDiffAt.div (smooth_val u.E).contDiffAt hE).congr_of_eventuallyEq
  filter_upwards [(smooth_val u.E).continuous.continuousAt.eventually_ne hE] with t ht
  exact u.g_eq_div ht

private theorem factors_ne {z : ℂ} (hE : val u.E z ≠ 0) (j : Fin m) :
    z^2 + u.p2 j ≠ 0 := by
  intro h
  apply hE
  rw [← u.poleFactor_mul_rest j]
  simp [val,Scales.poleFactor,h]

private lemma persist_injection {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {s : ℝ}
    (hi : Function.Injective (fun i => f i s)) (hc : ∀ i, ContinuousAt (f i) s) :
    ∀ᶠ t in 𝓝 s, Function.Injective (fun i => f i t) := by
  have hd (i j : ι) : ∀ᶠ t in 𝓝 s, f i t = f j t → i = j := by
    by_cases h : i = j
    · exact Eventually.of_forall (fun _ _ => h)
    filter_upwards [((hc i).sub (hc j)).eventually_ne (sub_ne_zero.mpr (hi.ne h))] with t ht heq
    exact False.elim (ht (sub_eq_zero.mpr heq))
  exact eventually_all.mpr (fun i => eventually_all.mpr (hd i))

/-- Complete real sum minus the complete complex trace. -/
def displacement (K : ℕ) (P : Polynomial ℝ) (s : ℝ) := u.realSum K s - P.eval s

theorem onePair_local {s : ℝ} {z : ℂ} (hm : 0 < m) (hl : ∀ i, 0 < u.L i)
    (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2) (h : OnePair u s z)
    {K : ℕ} {P : Polynomial ℝ} (hP : u.CompleteTrace K P) :
    ∃ w : ℝ → ℂ, w s = z ∧ DifferentiableAt ℝ w s ∧ val u.E (w s) ≠ 0 ∧
      (∀ᶠ t in 𝓝 s, u.g (w t) = (t:ℂ)) ∧
      (displacement u K P =ᶠ[𝓝 s] fun t => -2*(u.measure K (w t)).re) := by
  classical
  have hl' (i : Fin m) := (hl i).ne'
  obtain ⟨hE,hg,hn,hr⟩ := h.regular u hm hl' hp hd
  obtain ⟨W,hW,hW',hWg⟩ := scalar_inverse u.g hg (smooth_g u hE) hn
  let w := fun t : ℝ => W (t:ℂ)
  have hw : w s = z := hW
  have hw' : DifferentiableAt ℝ w s :=
    (hW'.restrictScalars ℝ).comp s Complex.ofRealCLM.differentiableAt
  have hwg : ∀ᶠ t in 𝓝 s, u.g (w t) = (t:ℂ) :=
    Complex.continuous_ofReal.continuousAt.tendsto.eventually hWg
  have he : val u.E (w s) ≠ 0 := by rw [hw]; exact hE
  refine ⟨w,hw,hw',he,hwg,?_⟩
  let S : Finset ℝ := ⟨u.realRoots s, h.2.1⟩
  have hc : Fintype.card S + 2 = 3*m := by
    rw [Fintype.card_coe]
    exact h.card u hm hl'
  have hri (a : ↥S) := hr a.val a.property
  choose r hreq hrd hrg using fun a : ↥S =>
    scalar_inverse u.gReal (hri a).1 (Scales.gReal_smooth hp).contDiffAt (hri a).2
  have hi : Function.Injective (fun a => r a s) := by
    intro a b hab
    exact Subtype.ext ((hreq a).symm.trans (hab.trans (hreq b)))
  have hpos : ∀ᶠ t in 𝓝 s, 0 < (w t).im :=
    (Complex.continuous_im.continuousAt.comp hw'.continuousAt).eventually
      (lt_mem_nhds (show 0 < (w s).im by rw [hw]; exact h.1))
  have hden : ∀ᶠ t in 𝓝 s, val u.E (w t) ≠ 0 :=
    ((smooth_val u.E).continuous.continuousAt.comp hw'.continuousAt).eventually_ne he
  filter_upwards [hpos,hwg,hden,persist_injection hi (fun a => (hrd a).continuousAt),
    eventually_all.mpr hrg] with t hpt hgt het hit hrt
  obtain ⟨_,_,ht⟩ := u.exhaust hl hp hd hpt hgt (factors_ne u het) (fun a => r a t) hc hit hrt
  rw [displacement, ht K P hP, u.measure_eq K het, mul_comm (deriv u.g (w t))]

/-- Simple zero of the prescribed displacement at an energy with
exactly one conjugate pair omitted from the real sum. -/
def Selected (K : ℕ) (P : Polynomial ℝ) (s : ℝ) (z : ℂ) : Prop :=
  OnePair u s z ∧ displacement u K P s = 0 ∧ deriv (displacement u K P) s ≠ 0

variable {K : ℕ} {P : Polynomial ℝ} {s : ℝ} {z : ℂ}

theorem selected_branch (hm : 0 < m) (hl : ∀ i, 0 < u.L i)
    (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2) (hP : u.CompleteTrace K P)
    (h : Selected u K P s z) : ∃ w : ℝ → ℂ, w s = z ∧ SimpleBranch u K w s := by
  obtain ⟨w,hw,hw',he,hg,heq⟩ := onePair_local u hm hl hp hd h.1 hP
  have hzero := heq.self_of_nhds
  rw [h.2.1] at hzero
  change 0 = -2*(u.measure K (w s)).re at hzero
  refine ⟨w, hw, hw', he, hg, by linarith, ?_⟩
  have hrev : (fun t => (u.measure K (w t)).re) =ᶠ[𝓝 s]
      (fun t => (-1/2) * displacement u K P t) := by
    filter_upwards [heq] with t ht
    rw [ht]
    ring
  have hdiff := (differentiableAt_of_deriv_ne_zero h.2.2).hasDerivAt
  rw [((hdiff.const_mul (-1/2)).congr_of_eventuallyEq hrev).deriv]
  exact mul_ne_zero (by norm_num) h.2.2

theorem selected_transverse (hm : 0 < m) (hl : ∀ i, 0 < u.L i)
    (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2) (hP : u.CompleteTrace K P)
    (h : Selected u K P s z) : Transverse (energy u) (moving u K) (z,starRingEnd ℂ z) := by
  obtain ⟨w,hw,hw'⟩ := selected_branch u hm hl hp hd hP h
  rw [← hw]
  exact conjugate_transverse u K (w := w) (s := s) hw'

theorem selected_offCommon (hm : 0 < m) (hl : ∀ i, 0 < u.L i)
    (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2) (hP : u.CompleteTrace K P)
    (h : Selected u K P s z) : OffCommon (energy u) (moving u K) (z,starRingEnd ℂ z) :=
  transverse_offCommon (selected_transverse u hm hl hp hd hP h)

theorem selected_bound (hm : 0 < m) (hl : ∀ i, 0 < u.L i)
    (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2) (hP : u.CompleteTrace K P) :
    {s | ∃ z, Selected u K P s z}.encard ≤ (6*m*(K+5*m) : ℕ) := by
  apply le_trans (Set.encard_mono ?_) (simple_energies_bound u K hm fun i => (hl i).ne')
  rintro s ⟨z,h⟩
  obtain ⟨w,_,hw⟩ := selected_branch u hm hl hp hd hP h
  exact ⟨w,hw⟩

private theorem displacement_diff (hm : 0 < m) (hl : ∀ i, 0 < u.L i)
    (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2) (hP : u.CompleteTrace K P)
    (h : OnePair u s z) : DifferentiableAt ℝ (displacement u K P) s := by
  obtain ⟨w,_,hw,he,_,heq⟩ := onePair_local u hm hl hp hd h hP
  have hsm : ContDiffAt ℂ ⊤ (u.measure K) (w s) :=
    ((smooth_val u.U).contDiffAt.div ((smooth_val u.E).contDiffAt.pow 2)
      (pow_ne_zero _ he)).mul (contDiffAt_id.pow _)
  have hm' := ((hsm.restrict_scalars ℝ).differentiableAt (by simp)).comp s hw
  exact ((Complex.reCLM.differentiableAt.comp s hm').const_mul (-2)).congr_of_eventuallyEq heq

/-- A simple zero of the actual normalized spectrum profile gives a
selected energy, even without assuming that the phase derivative is nonzero. -/
theorem profile_selected (a : Spectrum m K) (hm : 0 < m) (hP : a.u.CompleteTrace K P)
    (i : Fin (m-1)) (θ : ℝ) (h : OnePair a.u (phaseEnergy a.e i θ) z)
    (h₀ : a.profile P i θ = 0) (hn : deriv (a.profile P i) θ ≠ 0) :
    Selected a.u K P (phaseEnergy a.e i θ) z := by
  have ht := (phaseEnergy_hasStrictDerivAt a.e i θ).hasDerivAt
  have hd := (displacement_diff a.u hm a.Lpos a.ppos a.pinj hP h).hasDerivAt
  have hprof := ((hd.comp θ ht).div_const (a.weight i)).deriv
  change deriv (a.profile P i) θ = _ at hprof
  change displacement a.u K P (phaseEnergy a.e i θ) / a.weight i = 0 at h₀
  refine ⟨h, (div_eq_zero_iff.mp h₀).resolve_right (a.weight_pos i).ne', ?_⟩
  intro hbad
  rw [hbad,zero_mul,zero_div] at hprof
  exact hn hprof

/-- Count the simple profile zeros in all the phase windows together. -/
theorem profile_bound (a : Spectrum m K) (hm : 0 < m) (hk : 3 ≤ K)
    (hP : a.u.CompleteTrace K P) :
    {q : Fin (m-1) × ℝ | q.2 ∈ window K ∧ (∃ z, OnePair a.u (phaseEnergy a.e q.1 q.2) z) ∧
      a.profile P q.1 q.2 = 0 ∧ deriv (a.profile P q.1) q.2 ≠ 0}.encard ≤ (6*m*(K+5*m) : ℕ) := by
  let f (q : Fin (m-1) × ℝ) := phaseEnergy a.e q.1 q.2
  apply le_trans (Set.encard_le_encard_of_injOn (f := f) ?_ ?_)
    (selected_bound a.u hm a.Lpos a.ppos a.pinj hP)
  · rintro q ⟨_,⟨z,hz⟩,h₀,h'⟩
    exact ⟨z,profile_selected a hm hP q.1 q.2 hz h₀ h'⟩
  · intro x hx y hy he
    obtain ⟨h₁,h₂⟩ := phaseEnergy_inj hk a.small hx.1 hy.1 he
    exact Prod.ext h₁ h₂

theorem selected_projective (hm : 0 < m) (hl : ∀ i, 0 < u.L i)
    (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2) (hP : u.CompleteTrace K P)
    (h : Selected u K P s z) : Projective.OffCommon (energy u) (moving u K) (3*m) (K+5*m)
      (Projective.affine (z,starRingEnd ℂ z)) := by
  have hl' (i : Fin m) := (hl i).ne'
  exact (Projective.offCommon_iff_affine (energy_degree u hm hl') (moving_degree u K hm hl') _).mpr
    (selected_offCommon u hm hl hp hd hP h)

/-- Zeros in all phase windows, counted with the window index. -/
def windowZeros (a : Spectrum m K) (P : Polynomial ℝ) : Set (Fin (m-1) × ℝ) :=
  {q | q.2 ∈ window K ∧ a.profile P q.1 q.2 = 0}

/-- All K−1 zeros in each window are simple and exhaust that window. -/
def ExactWindows (a : Spectrum m K) (P : Polynomial ℝ) : Prop :=
  ∀ i, ∃ ξ : Fin (K-1) → ℝ, Function.Injective ξ ∧
    (∀ j, ξ j ∈ Set.Ioo (phaseLeft K) (phaseRight K) ∧
      a.profile P i (ξ j) = 0 ∧ deriv (a.profile P i) (ξ j) ≠ 0) ∧
    (∀ θ ∈ window K, a.profile P i θ = 0 → θ ∈ Set.range ξ)

theorem window_zero_projective (a : Spectrum m K) (hm : 0 < m) (hP : a.u.CompleteTrace K P)
    (hwin : Lower.onePairWindows a) (hξ : ExactWindows a P)
    {q : Fin (m-1) × ℝ} (hq : q ∈ windowZeros a P) :
    ∃ z, Selected a.u K P (phaseEnergy a.e q.1 q.2) z ∧
      Projective.OffCommon (energy a.u) (moving a.u K) (3*m) (K+5*m)
        (Projective.affine (z,starRingEnd ℂ z)) := by
  obtain ⟨z,hz⟩ := hwin q.1 q.2 hq.1
  obtain ⟨ξ,_,hzero,hall⟩ := hξ q.1
  obtain ⟨j,hj⟩ := hall q.2 hq.1 hq.2
  have hn : deriv (a.profile P q.1) q.2 ≠ 0 := by rw [← hj]; exact (hzero j).2.2
  have hs := profile_selected a hm hP q.1 q.2 hz hq.2 hn
  exact ⟨z,hs, selected_projective a.u hm a.Lpos a.ppos a.pinj hP hs⟩

/-- Distinct profile zeros inject into distinct projective points
away from common components. -/
theorem window_bound (a : Spectrum m K) (hm : 0 < m) (hk : 3 ≤ K)
    (hP : a.u.CompleteTrace K P) (hwin : Lower.onePairWindows a) (hξ : ExactWindows a P) :
    (windowZeros a P).encard ≤ (6*m*(K+5*m) : ℕ) := by
  classical
  have hex (q : Fin (m-1) × ℝ) : ∃ z, q ∈ windowZeros a P →
      a.u.g z = (phaseEnergy a.e q.1 q.2 : ℂ) ∧
        Projective.OffCommon (energy a.u) (moving a.u K) (3*m) (K+5*m)
          (Projective.affine (z,starRingEnd ℂ z)) := by
    by_cases hq : q ∈ windowZeros a P
    · obtain ⟨z,hs,hz⟩ := window_zero_projective a hm hP hwin hξ hq
      have hr := hs.1.regular a.u hm (fun j => (a.Lpos j).ne') a.ppos a.pinj
      exact ⟨z,fun _ => ⟨hr.2.1,hz⟩⟩
    exact ⟨0,fun h => False.elim (hq h)⟩
  choose z hz using hex
  let f (q : Fin (m-1) × ℝ) := Projective.affine (z q, starRingEnd ℂ (z q))
  apply le_trans (Set.encard_le_encard_of_injOn (f := f) ?_ ?_)
    (Projective.two_equations a.u K hm (fun i => (a.Lpos i).ne'))
  · exact fun q hq => (hz q hq).2
  · intro x hx y hy he
    have hez : z x = z y := Option.some.inj (congrArg Prod.fst he)
    have he' := congrArg a.u.g hez
    rw [(hz x hx).1,(hz y hy).1] at he'
    obtain ⟨h₁,h₂⟩ := phaseEnergy_inj hk a.small hx.1 hy.1 (Complex.ofReal_injective he')
    exact Prod.ext h₁ h₂

/-- Such windows and a complete trace exist simultaneously. Hence no
fibre or analytic-branch hypothesis is required in this version. -/
theorem selected_windows (hm : 2 ≤ m) (hem : Even m) (hK : 2*m ≤ K) (ho : Odd K) :
    ∃ (a : Spectrum m K) (P : Polynomial ℝ), a.u.CompleteTrace K P ∧
      Lower.onePairWindows a ∧ ExactWindows a P ∧
      (∀ q ∈ windowZeros a P, ∃ z, Selected a.u K P (phaseEnergy a.e q.1 q.2) z ∧
        Projective.OffCommon (energy a.u) (moving a.u K) (3*m) (K+5*m)
          (Projective.affine (z,starRingEnd ℂ z))) ∧
      (windowZeros a P).encard ≤ (6*m*(K+5*m) : ℕ) := by
  have hk : 3 ≤ K := by omega
  have hm' : 0 < m := by omega
  obtain ⟨δ,hδ,hall⟩ := phase_persistence_exact hk
  obtain ⟨a,ha,hwin⟩ := Lower.spectrum_windows hm hk ho hδ
  obtain ⟨P,⟨hP,_,_⟩,_⟩ := lemma_2_2 a.u hm hem a.Lpos a.ppos a.pinj hK
  have hξ : ExactWindows a P := fun i => hall _ (ha P hP i).2
  exact ⟨a,P,hP,hwin,hξ,fun _ hq => window_zero_projective a hm' hP hwin hξ hq,
    window_bound a hm' hk hP hwin hξ⟩

end Sextic.Residue
