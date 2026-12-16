import Extras.AvoidBasics
import Sextic.PassageOuter
import Sextic.PassageTransition

/-! # Turns outside the rectangle, inner strip -/

noncomputable section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace Sextic.Passage

open Strip

/-- A graph in rescaled increasing time gives an actual positive-time trajectory. -/
theorem strip_leg_avoid {V : Degree.Data} (hV : V.regular) {r : ℝ} (hr : 0 < r)
    {s z₀ cut : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (region (r ^ k)))
    (haway : ∀ v ∈ region (r ^ k), 1 < |f v|)
    (hp : ∀ v ∈ region (r ^ k), 0 < s * Degree.Z V (f v) (z₀ + s * r ^ (k + 2) * v))
    (hd : ∀ v, r ^ k * |v| < 1 →
      HasDerivAt f (s * r ^ (k + 2) * slope V (f v) (z₀ + s * r ^ (k + 2) * v)) v) :
    Avoid.Leg V cut ![f (-(r ^ k)⁻¹),z₀ - s*r^2] ![f (r ^ k)⁻¹,z₀ + s*r^2] := by
  have hb := pow_pos hr k
  have hl : -(r ^ k)⁻¹ < (r ^ k)⁻¹ := neg_lt_self (inv_pos.mpr hb)
  rw [region_pos hb] at hc hp haway
  have he : s * r ^ (k+2) * (r ^ k)⁻¹ = s * r ^ 2 := by rw [pow_add]; field_simp; ring
  have he' : z₀ + s * r ^ (k+2) * (-(r ^ k)⁻¹) = z₀ - s * r ^ 2 := by
    rw [mul_neg, he, sub_eq_add_neg]
  rw [← he', ← he]
  apply Avoid.Leg.graph hV hl hc
  · intro v hv
    change 0 < s * r ^ (k+2) * Degree.Z V (f v) (z₀ + s * r ^ (k+2) * v)
    rw [mul_right_comm]
    exact mul_pos (hp v hv) (pow_pos hr _)
  · intro v hv
    apply hd
    rw [mul_comm, ← lt_div_iff₀ hb, one_div, abs_lt]
    exact hv
  · exact fun v hv => Or.inl (abs_pos.mp (zero_lt_one.trans (haway v (Ioo_subset_Icc_self hv))))
  · exact fun v hv h => (haway v hv).not_le h.1

theorem states_avoid {T : Type*} [TopologicalSpace T] {a : ℝ} (ha : 1 < |a|) :
    ∀ᶠ f : T →ᵇ ℝ in 𝓝 (Family.flat T a), ∀ t, 1 < |f t| := by
  filter_upwards [Metric.ball_mem_nhds _ (sub_pos.mpr ha)] with f hf t
  have he := BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := Family.flat T a) t
  rw [Family.flat_apply, Real.dist_eq, abs_sub_comm] at he
  have hg := (abs_sub_abs_le_abs_sub a (f t)).trans_lt (he.trans_lt hf)
  linarith

theorem outer_transition_avoid (A : Degree.Data) (K : ℕ) (a : ℝ) (hR : 0 < A.R)
    (hK : 1 < A.K) (hk : (K : ℝ) = A.K) (hE : ∀ t, A.E.eval t ≠ 0)
    (ha : 1 < |a|) (hq : Degree.gPrime A a ≠ 0) :
    ∃ F : Transition,
      Transition.Jet F a
        (-Real.pi / (2 * K) * direction (Degree.gPrime A a) * A.S.eval a / Degree.gPrime A a) ∧
      ∀ᶠ p in 𝓝 (Transition.base a), 0 < p.1.1 →
        Avoid.Leg (perturbed A p.1.1 p.1.2) (-2*A.R)
          ![p.2,-2*A.R - Outer.orient A a * p.1.1 ^ 2]
          ![F p,-2*A.R + Outer.orient A a * p.1.1 ^ 2] := by
  obtain ⟨δ,hδ,hd,P,hP⟩ := Outer.exists_crossing A hR hK (hE a) hq
  have hlift : Liftable (fun _ t => Degree.gPrime A t) a :=
    (Family.Acts.state.poly A.U).div ((Family.Acts.state.poly A.E).pow 2) (pow_ne_zero _ (hE a))
  obtain ⟨Q⟩ := exists_outer (K := K) (S := A.S) hlift hq
  refine ⟨endpoint hδ P, endpoint_jet hδ P Q
    (Outer.limiting P hk hR Q _ (clipped_eq hδ ⟨le_rfl,hδ.le⟩)) ?_, ?_⟩
  · have h := Q.zero_variation.self_of_nhds.2.2
    unfold outerField at h
    rw [MeasureTheory.integral_const_mul, integral_weight] at h
    convert h using 1
    ring
  · have hn := (P.state_zero ▸ P.state_smooth.continuousAt.tendsto).eventually (states_avoid ha)
    have ht := continuous_reorder.tendsto (Transition.base a)
    have hs : ∀ᶠ p in 𝓝 (Transition.base a), p.1.1 < δ :=
      (continuous_fst.fst.tendsto (Transition.base a)).eventually (eventually_lt_nhds hδ)
    filter_upwards [ht.eventually (Outer.finite P hP), ht.eventually hn, hs] with p hp hne hδ' hr
    let r := clipped hδ p.1.1
    have he : (r : ℝ) = p.1.1 := clipped_eq hδ ⟨hr.le,hδ'.le⟩
    have hr' : 0 < (r : ℝ) := he.symm ▸ hr
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hp r hr' he
    let f := fun v => P.state (reorder p) (r,v)
    have hc : Continuous f := (P.state _).continuous.comp (continuous_const.prodMk continuous_id)
    have hV : (perturbed A r p.1.2).regular := ⟨pow_pos hr' _,hK,hR,hE⟩
    have h := strip_leg_avoid (k := 6) (s := Outer.orient A a) (cut := -2*A.R) (z₀ := -2*A.R)
      hV hr' hc.continuousOn (fun v _ => hne (r,v)) h₃ h₄
    change f _ = p.2 at h₁
    change f _ = endpoint hδ P p at h₂
    rwa [h₁,h₂,he] at h

end Sextic.Passage
