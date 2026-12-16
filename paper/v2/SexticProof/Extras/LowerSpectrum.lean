import Sextic.SpectrumExistence
import Extras.ResidueFibre

/-! Retain the one-pair description of every selected fiber in the spectrum construction
of Sextic.SpectrumExistence. The same approximation and orientation
bounds continue to hold. -/
noncomputable section
open Set Filter Topology
namespace Sextic.Lower
open PowerScales

variable {m K : ℕ}

def roots (a : Spectrum m K) : Prop :=
  ∃ (i : Fin (m-1)) (θ : ℝ), θ ∈ window K ∧
    (a.u.realRoots (phaseEnergy a.e i θ)).card = 3*m-3+1

/-- Each energy in a phase window omits exactly one conjugate pair. -/
def onePairWindows (a : Spectrum m K) : Prop :=
  ∀ i θ, θ ∈ window K → ∃ w, Residue.OnePair a.u (phaseEnergy a.e i θ) w

private theorem sign_combine {q a b : ℝ} (ha : 0 < q * a) (hb : 0 < -q * b) :
    0 < -a * b := by
  have h : 0 < (q ^ 2) * (-a * b) := by
    rw [show q ^ 2 * (-a * b) = (q * a) * (-q * b) by ring]
    exact mul_pos ha hb
  exact (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero (left_ne_zero_of_mul ha.ne'))).mp h

private theorem real_spectrum (hm : 2 ≤ m) (hK : 3 ≤ K) (ho : Odd K) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ),
      let d := geometric m K
      ∃ W : Polynomial ℝ, W.natDegree ≤ 6 * m ∧
        ∀ (i : Fin (m - 1)) θ, ∃ r : slots i → ℝ, Function.Injective r ∧
          (∀ j, (d.scales x).gReal (r j) = phaseEnergy (d.width x) i θ) ∧
          ∀ j, r j ≠ 0 ∧ |r j| < 1 ∧
            ∀ t ∈ uIcc (r j) (r j ^ K), 0 < -deriv (d.scales x).gReal (r j) * W.eval t := by
  classical
  let d := geometric m K
  have hW := choose_orientation hm ho (fun k => -slotSign k)
    (fun k => neg_ne_zero.mpr (slotSign_ne_zero k))
  filter_upwards [self_mem_nhdsWithin, hW, d.all_slot_roots, scale_sep hm (by omega : 1 ≤ K)]
    with x hx hW hroot hsep
  obtain ⟨W, hdeg, hw⟩ := hW
  refine ⟨W, hdeg, ?_⟩
  intro i θ
  choose u hu he hs using fun j => hroot i j θ
  let r := fun j : slots i => Q m K x j.val * u j
  have hg := funext (d.g_eq_real x)
  have hsize (j : slots i) :
      Q m K x j.val / (2 * m) ≤ |r j| ∧ |r j| ≤ 2 * m * Q m K x j.val := by
    have hp := posQ (K := K) x hx j.val
    rw [show |r j| = Q m K x j.val * |u j| by simp [r, abs_mul, abs_of_pos hp]]
    constructor
    · simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left (hu j).1.le hp.le
    · exact (mul_le_mul_of_nonneg_left (hu j).2.le hp.le).trans_eq (mul_comm _ _)
  have hm' : StrictMono (fun j => |r j|) :=
    fun j k hjk => lt_of_le_of_lt (hsize j).2 ((hsep _ _ hjk).trans_le (hsize k).1)
  refine ⟨r, fun _ _ h => hm'.injective (congrArg abs h), ?_, ?_⟩
  · exact fun j => (d.g_eq_real x (r j)).symm.trans (he j)
  · intro j
    obtain ⟨h₀, h₁, hsign⟩ := hw _ _ (hsize j).1 (hsize j).2
    have hp : 0 < slotSign j.val * deriv (d.scales x).gReal (r j) := by rw [← hg]; exact hs j
    exact ⟨h₀, h₁, fun t ht => sign_combine hp (hsign t ht)⟩

/-- One spectrum serves every window, every phase in it and every
polynomial representing the complete trace. -/
theorem spectrum_windows (hm : 2 ≤ m) (hK : 3 ≤ K) (ho : Odd K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : Spectrum m K, a.Good δ ∧ onePairWindows a := by
  let d := geometric m K
  have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ a : Spectrum m K, a.Good δ ∧ onePairWindows a := by
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds, real_spectrum hm hK ho, d.pair_approx hK hδ, d.widths_small]
        with x hx h1 hr hp he
    obtain ⟨hL, hpos, hi⟩ := d.scales_regular hx h1
    obtain ⟨W, hdeg, hreal⟩ := hr
    have hw (i : Fin (m - 1)) : 0 < d.weight K x i :=
      mul_pos (he i).1 (pow_pos (pow_pos hx _) _)
    have heval (i : Fin (m - 1)) (θ val : ℝ) (hv : d.UpperPair i K x θ val) :
        Oriented (d.scales x) W K (phaseEnergy (d.width x) i θ) ∧
          ∀ P, (d.scales x).CompleteTrace K P →
            ((d.scales x).realSum K (phaseEnergy (d.width x) i θ) -
              P.eval (phaseEnergy (d.width x) i θ)) / d.weight K x i = val := by
      obtain ⟨r, hri, hrz, hro⟩ := hreal i θ
      obtain ⟨w, him, hg, hn, htrace⟩ := hv
      obtain ⟨_, hall, hsum⟩ := (d.scales x).exhaust hL hpos hi him hg hn r (slots_card i) hri hrz
      constructor
      · intro a ha
        obtain ⟨j, rfl⟩ := hall a ha
        exact hro j
      · intro P hP
        rw [hsum K P hP, htrace, mul_div_cancel_left₀ _ (hw i).ne']
    have hgood (i : Fin (m - 1)) (θ : ℝ) (hθ : θ ∈ window K) :
        Oriented (d.scales x) W K (phaseEnergy (d.width x) i θ) := by
      obtain ⟨f, _, _, _, hf⟩ := hp i θ hθ
      exact (heval i θ _ hf.self_of_nhds).1
    have hroots (i : Fin (m - 1)) (θ : ℝ) (hθ : θ ∈ window K) :
        ((d.scales x).realRoots (phaseEnergy (d.width x) i θ)).Nodup ∧
          ∀ t, t ∈ (d.scales x).realRoots (phaseEnergy (d.width x) i θ) ↔
            (d.scales x).gReal t = phaseEnergy (d.width x) i θ := by
      obtain ⟨f, _, _, _, hf⟩ := hp i θ hθ
      obtain ⟨w, him, hg, hn, _⟩ := hf.self_of_nhds
      obtain ⟨r, hri, hrz, _⟩ := hreal i θ
      obtain ⟨heq, hall, _⟩ := (d.scales x).exhaust hL hpos hi him hg hn r (slots_card i) hri hrz
      rw [(d.scales x).realRoots_pair him.ne' heq]
      refine ⟨Finset.univ.nodup.map hri, ?_⟩
      intro t
      constructor
      · intro ht
        obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp ht
        exact hrz j
      · intro ht
        obtain ⟨j, rfl⟩ := hall t ht
        exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
    let a : Spectrum m K :=
      ⟨d.scales x, hL, hpos, hi, W, hdeg, d.width x, he, d.weight K x, hw, hgood, hroots⟩
    have hall : onePairWindows a := by
      intro i θ hθ
      obtain ⟨f, _, _, _, hf⟩ := hp i θ hθ
      obtain ⟨w, him, hg, hn, _⟩ := hf.self_of_nhds
      obtain ⟨r, hri, hrz, _⟩ := hreal i θ
      obtain ⟨heq, _, _⟩ := (d.scales x).exhaust hL hpos hi him hg hn r (slots_card i) hri hrz
      refine ⟨w, him, (a.roots i θ hθ).1, ?_⟩
      change _ = w ::ₘ (starRingEnd ℂ w) ::ₘ
        ((d.scales x).realRoots (phaseEnergy (d.width x) i θ)).map Complex.ofReal
      rw [(d.scales x).realRoots_pair him.ne' heq]
      exact heq
    refine ⟨a, ?_,hall⟩
    intro P hP i
    have hpoint (θ : ℝ) (hθ : θ ∈ window K) : ContDiffAt ℝ ⊤ (a.profile P i) θ ∧
        |a.profile P i θ - phaseProfile K θ| < δ ∧
        |deriv (a.profile P i) θ - deriv (phaseProfile K) θ| < δ := by
      obtain ⟨f, hc, hv, hd, hf⟩ := hp i θ hθ
      have heq : a.profile P i =ᶠ[𝓝 θ] f := hf.mono fun t ht => (heval i t _ ht).2 P hP
      refine ⟨hc.congr_of_eventuallyEq heq, ?_⟩
      rw [heq.self_of_nhds, heq.deriv_eq]
      exact ⟨hv, hd⟩
    exact ⟨fun θ hθ => (hpoint θ hθ).1, fun θ hθ => (hpoint θ hθ).2⟩
  exact he.exists.choose_spec

theorem onePairWindows.roots {a : Spectrum m K} (ha : onePairWindows a)
    (hm : 2 ≤ m) (hK : 3 ≤ K) : roots a := by
  let i : Fin (m-1) := ⟨0, by omega⟩
  let j : Fin (K-1) := ⟨0, by omega⟩
  let θ := phaseRoot K j
  have hθ : θ ∈ window K := Ioo_subset_Icc_self (phaseRoot_mem hK j)
  obtain ⟨w,hw⟩ := ha i θ hθ
  refine ⟨i,θ,hθ,?_⟩
  have hc := hw.card a.u (by omega) fun j => (a.Lpos j).ne'
  omega

/-- The equilibrium lower bound needs only one real fibre. -/
theorem spectrum_exists (hm : 2 ≤ m) (hK : 3 ≤ K) (ho : Odd K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : Spectrum m K, a.Good δ ∧ roots a := by
  obtain ⟨a,ha,hwin⟩ := spectrum_windows hm hK ho hδ
  exact ⟨a,ha,hwin.roots hm hK⟩

end Sextic.Lower
