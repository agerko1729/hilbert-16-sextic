module

public import Sextic.PowerScales
public import Sextic.PairBranch
public import Sextic.PhaseEnergy

@[expose] public section

/-! Specialize the complex branch to the concrete family of power scales. -/

noncomputable section
open Set Filter Topology
namespace Sextic.PowerScales

variable {m : ℕ} (d : PowerScales m) (i : Fin (m - 1))

def leftIndex : Fin m := ⟨i.val, by omega⟩
def rightIndex : Fin m := ⟨i.val + 1, by omega⟩

def mid : ℕ := d.exponent (2 * i.val + 1) + d.exponent (2 * (i.val + 1))
def gap : ℕ := d.exponent (2 * i.val + 1) - d.exponent (2 * (i.val + 1))

theorem gap_pos : 0 < d.gap i := by
  unfold gap
  exact Nat.sub_pos_of_lt (d.anti (by omega) (by omega))

theorem mid_add_gap : d.mid i + d.gap i = d.a (leftIndex i) := by
  have h := d.gap_pos i
  simp only [mid, gap, a, leftIndex] at *
  omega

theorem right_add_gap : d.l (rightIndex i) + d.gap i = d.mid i := by
  have h := d.gap_pos i
  simp only [mid, gap, l, rightIndex] at *
  omega

def width (x : ℝ) (i : Fin (m - 1)) : ℝ := x ^ d.gap i

def weight (K : ℕ) (x : ℝ) (i : Fin (m - 1)) : ℝ :=
  d.width x i * (x ^ d.mid i) ^ K

theorem mid_far (j : Fin m) : d.L j + d.gap i < d.mid i := by
  rw [← d.right_add_gap i]
  exact Nat.add_lt_add_right ((d.La _ j).trans (d.al _)) _

theorem mid_split : d.Split (i.val + 1) (d.mid i) (d.gap i) where
  small j hj := by
    rw [d.mid_add_gap]
    apply d.a_anti.antitone
    change j.val ≤ i.val
    omega
  large j hj := by
    rw [← d.right_add_gap]
    exact Nat.add_le_add_right (d.l_anti.antitone (show rightIndex i ≤ j from hj)) _
  far j := (d.mid_far i j).le

def pair := d.scaled (𝕂 := ℂ) (i.val + 1) (d.mid i) (d.gap i)

theorem pair_zero (u : ℂ) : d.pair i (0, u) = pairLimit u := by
  rw [pair, d.scaled_zero (d.mid_split i) (d.mid_far i), d.mid_add_gap,
    ← d.right_add_gap]
  simp [pairLimit, d.a_anti.injective.eq_iff, d.l_anti.injective.eq_iff]

theorem pair_smooth {u : ℂ} (hu : u ≠ 0) : ContDiffAt ℂ ⊤ (d.pair i) (0, u) :=
  d.scaled_smooth (d.near_den_ne (d.mid_split i) hu).self_of_nhds

/-- A simple nonreal solution of the original equation, with the exact
normalization of its omitted trace. -/
def UpperPair (K : ℕ) (x θ v : ℝ) : Prop :=
  ∃ w : ℂ, 0 < w.im ∧ (d.scales x).g w = phaseEnergy (d.width x) i θ ∧
    (∀ j, w ^ 2 + (d.scales x).p2 j ≠ 0) ∧
    -2 * (w ^ (K + 1) * deriv (d.scales x).g w).re = d.weight K x i * v

theorem upperPair_of_scaled (K : ℕ) {x θ : ℝ} (hx : 0 < x) {u : ℂ} (him : 0 < u.im)
    (hroot : d.pair i (x, u) = pairLevel θ)
    (hd : ∀ j, d.den (i.val + 1) (d.mid i) j ((x : ℂ), u) ≠ 0) :
    d.UpperPair i K x θ (-2 * (u ^ (K + 1) * vertical (d.pair i) (x, u)).re) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  let w := (x : ℂ) ^ d.mid i * u
  have hg : d.g (x : ℂ) = (d.scales x).g := funext (d.g_eq x)
  have he := d.scaled_eq (d.mid_split i) hx' hd
  change d.g (x : ℂ) w = _ + (x : ℂ) ^ d.gap i * d.pair i (x, u) at he
  rw [hg, hroot, Nat.cast_sub (show i.val + 1 ≤ m by omega)] at he
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · simpa [w, ← Complex.ofReal_pow, Complex.mul_im] using mul_pos (pow_pos hx (d.mid i)) him
  · rw [he, phaseEnergy, pairLevel, width]
    push_cast
    ring
  · intro j
    simpa only [Scales.p2, scales, Complex.ofReal_mul, Complex.ofReal_pow, pow_add] using
      d.den_actual_ne (d.mid_split i) j hx' (hd j)
  · have hder := d.scaled_deriv (d.mid_split i) hx' hd
    rw [hg] at hder
    change deriv (d.scales x).g w * (x : ℂ) ^ d.mid i =
      (x : ℂ) ^ d.gap i * vertical (d.pair i) (x, u) at hder
    have htrace : w ^ (K + 1) * deriv (d.scales x).g w =
        (d.weight K x i : ℂ) * (u ^ (K + 1) * vertical (d.pair i) (x, u)) := by
      calc
        _ = ((x : ℂ) ^ d.mid i) ^ K * u ^ (K + 1) *
            (deriv (d.scales x).g w * (x : ℂ) ^ d.mid i) := by
          rw [show w ^ (K + 1) = ((x : ℂ) ^ d.mid i) ^ (K + 1) * u ^ (K + 1) from mul_pow _ _ _,
            pow_succ]
          ring
        _ = _ := by rw [hder, weight, width]; push_cast; ring
    rw [htrace, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring

/-- A smooth local representative with pointwise value and derivative
errors. The representative computes the omitted trace on an open
neighborhood, permitting differentiation at endpoints of a window. -/
def PairApprox (K : ℕ) (δ x θ : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ContDiffAt ℝ ⊤ f θ ∧ |f θ - phaseProfile K θ| < δ ∧
    |deriv f θ - deriv (phaseProfile K) θ| < δ ∧
    ∀ᶠ t in 𝓝 θ, d.UpperPair i K x t (f t)

theorem pair_approx_near (K : ℕ) {δ θ : ℝ} (hδ : 0 < δ) (hθ : θ ∈ Ioo 0 Real.pi) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (0, θ), 0 < q.1 → d.PairApprox i K δ q.1 q.2 := by
  obtain ⟨w, hw, hf, hw₀, hf₀, he⟩ := pair_branch K hθ (d.pair_smooth i (unitPhase_ne_zero θ))
    (Eventually.of_forall (d.pair_zero i))
  let f := pairProfile K (d.pair i) w
  have hi : Tendsto (fun q : ℂ × ℝ => (q.1, w q)) (𝓝 (0, θ)) (𝓝 (0, unitPhase θ)) := by
    have h := (continuousAt_fst.prodMk hw.continuousAt).tendsto
    have h₀ : w (0, θ) = unitPhase θ := hw₀.self_of_nhds
    simpa only [h₀] using h
  have hden := hi.eventually (d.near_den_ne (d.mid_split i) (unitPhase_ne_zero θ))
  have hc : ContinuousAt (fun q : ℂ × ℝ => phaseProfile K q.2) (0, θ) :=
    (phase_hasDerivAt K θ).continuousAt.comp_of_eq continuousAt_snd rfl
  have hd : ContinuousAt (fun q : ℂ × ℝ => deriv (phaseProfile K) q.2) (0, θ) :=
    ((phase_continuous_deriv K).comp continuous_snd).continuousAt
  have hv : ∀ᶠ q in 𝓝 (0, θ), |f q - phaseProfile K q.2| < δ := by
    apply (hf.continuousAt.sub hc).abs.eventually_lt continuousAt_const
    change |f (0, θ) - phaseProfile K θ| < δ
    rw [show f (0, θ) = _ from hf₀.self_of_nhds, sub_self, abs_zero]
    exact hδ
  have hv' : ∀ᶠ q in 𝓝 (0, θ), |vertical f q - deriv (phaseProfile K) q.2| < δ := by
    apply ((vertical_contDiffAt hf).continuousAt.sub hd).abs.eventually_lt continuousAt_const
    change |vertical f (0, θ) - deriv (phaseProfile K) θ| < δ
    rw [show vertical f (0, θ) = _ from hf₀.deriv_eq, sub_self, abs_zero]
    exact hδ
  have hreal : Tendsto (fun q : ℝ × ℝ => ((q.1 : ℂ), q.2)) (𝓝 (0, θ)) (𝓝 (0, θ)) :=
    ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd).tendsto _
  filter_upwards [hreal.eventually (hf.eventually (by simp)), hreal.eventually hv,
    hreal.eventually hv', hreal.eventually (eventually_eventually_nhds.mpr (he.and hden))]
      with q hq h₁ h₂ h₃ hx
  let t : ℝ → ℂ × ℝ := fun s => ((q.1 : ℂ), s)
  have ht : ContDiff ℝ ⊤ t := contDiff_const.prodMk contDiff_id
  refine ⟨f ∘ t, hq.comp (f := t) _ ht.contDiffAt, h₁, h₂, ?_⟩
  filter_upwards [(ht.continuous.tendsto q.2).eventually h₃] with s hs
  exact d.upperPair_of_scaled i K hx hs.1.1 hs.1.2.1 hs.2

/-- A single sufficiently small positive parameter works on the entire
compact interval in every phase window. -/
theorem pair_approx {K : ℕ} (hK : 3 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ i θ, θ ∈ Icc (phaseLeft K) (phaseRight K) →
      d.PairApprox i K δ x θ := by
  apply Filter.eventually_all.mpr
  intro j
  have h : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ θ ∈ Icc (phaseLeft K) (phaseRight K),
      0 < x → d.PairApprox j K δ x θ :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun _ hθ =>
      d.pair_approx_near j K hδ (phase_interval_subset hK hθ)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hpos θ hθ
  exact hx θ hθ hpos

end Sextic.PowerScales
