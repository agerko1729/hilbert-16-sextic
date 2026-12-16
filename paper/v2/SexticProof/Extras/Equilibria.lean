import Sextic.Whole
import Extras.Lower
import Extras.Avoid
import Extras.Enclosure

/-!
# Simultaneous approximation with a controlled set of equilibria

This strengthens the parameter selection in Sextic.Whole. Two further
eventual conditions keep the selected circuits outside the inner box
and guarantee many distinct equilibria there.
-/
noncomputable section
open Set Filter Topology
namespace Sextic

private theorem radius_bounds {m K : ℕ} (a : Spectrum m K) :
    ∃ M > 0, ∃ N > 0,
      (∀ t : ℝ, |t| ≤ 1 → ∀ s ∈ Ioc 0 (m:ℝ), 2*|s-a.u.gReal t| < M) ∧
      (∀ t : ℝ, |t| ≤ 1 → |deriv a.u.gReal t| < N/2) := by
  have hg := (Scales.gReal_smooth a.ppos).continuous
  have hd : Continuous (deriv a.u.gReal) := by
    rw [show deriv a.u.gReal = _ from funext fun t => (a.u.gReal_hasDerivAt a.ppos t).deriv]
    exact a.u.U.continuous.div (a.u.E.continuous.pow 2)
      (fun t => pow_ne_zero _ (a.u.E_pos a.ppos t).ne')
  have hn : (Icc (-1:ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn hn hg.abs.continuousOn
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn hn hd.abs.continuousOn
  refine ⟨2*(m+|a.u.gReal x|)+1,by positivity,2*|deriv a.u.gReal y|+1,by positivity,?_,?_⟩
  · intro t ht s hs
    have hh : |a.u.gReal t| ≤ |a.u.gReal x| := hx (abs_le.mp ht)
    have hu := abs_sub s (a.u.gReal t)
    rw [abs_of_pos hs.1] at hu
    linarith [hs.2]
  · intro t ht
    have hh : |deriv a.u.gReal t| ≤ |deriv a.u.gReal y| := hy (abs_le.mp ht)
    linarith

theorem Enclosure.approximation (n : ℕ)
    {b : ℕ} (hb : 2 ≤ b) (he : Even b) {η : ℝ} (hη : 0 < η) :
    ∃ W : WholeApproximation b η, Enclosure.ready n W := by
  let m := b ^ 2
  let K := orderAt b
  have hm : 2 ≤ m := by unfold m; nlinarith
  have hm' : 0 < m := by omega
  have hem : Even m := he.pow_of_ne_zero (by decide)
  have hK : 3 ≤ K := orderAt_valid hb
  have ho : Odd K := (he.pow_of_ne_zero (n := 4) (by decide)).add_one
  have hbound : K ≤ m ^ 2 + 1 := by
    unfold K orderAt m
    rw [← pow_mul]
  let δ := η / 3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨a,ha,hroots⟩ := Lower.spectrum_exists hm hK ho hδ
  have hL (j : Fin m) := (a.Lpos j).ne'
  obtain ⟨P, hP, ht⟩ := a.u.exists_trace hm hbound hL a.ppos a.pinj
  obtain ⟨v⟩ := Turning.far_exists hm' hem a.Lpos
  have hc := Turning.leading_pos a.u hem a.Lpos
  have hj := eventually_all.mpr fun i =>
    a.corrected_smooth_close v P i hm' hc (ha P ht i).1 hδ
  obtain ⟨M,hM,N,hN,hgate,hder⟩ := radius_bounds a
  obtain ⟨h,hsize,hR,hg,he'⟩ := ((radius_large hc hm' (M+N)).and
    ((radius_large hc hm' m).and ((Turning.far_geometry a hm' hem v).and hj))).exists
  let R := Turning.radius a.u h
  let A := a.data v P h
  let ret := Degree.canonical A
  let y := phaseOrdinate R a.e
  let B := fun i => a.corrected v P i h
  let c := fun i => (-(Real.pi / (K : ℝ)) * a.weight i)⁻¹
  have hcn (i : Fin (m - 1)) : c i ≠ 0 := by
    exact inv_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero Real.pi_ne_zero (by positivity)))
      (a.weight_pos i).ne')
  have hy (i : Fin (m - 1)) (θ : ℝ) (_ : θ ∈ window K) : ContDiffAt ℝ ⊤ (y i) θ :=
    phaseOrdinate_contDiffAt (a.small i) hR θ
  have hB (i : Fin (m - 1)) := (he' i).1
  have hlocal (i : Fin (m - 1)) (θ : ℝ) (hw : θ ∈ window K) :
      LocalReturn A ret (y i θ) ((c i)⁻¹ * B i θ) := by
    have henergy := phaseEnergy_bounds (a.small i) θ
    rw [show (c i)⁻¹ = -(Real.pi / (K : ℝ)) * a.weight i from inv_inv _]
    exact circuit_return a v P hR hK ho i θ hw (hg _ ⟨henergy.1.le, henergy.2.le⟩)
  have hr : A.regular := a.u.fieldData_regular a.ppos a.W P
    ((Nat.cast_nonneg m).trans_lt hR) (by norm_num) _ _ _ _ (by omega)
  have hdeg : A.bounded m := a.u.fieldData_bounded hm' hL a.Wdeg hP _ _ _ _ _ _ _
  obtain ⟨l,r,hlr,⟨i,θ,hθ,hl⟩,⟨j,φ,hφ,heq⟩,hwin,hhull⟩ := Gap.hull a v hm hK hR hg
  have hsides (x : ℝ) (hx : x ∈ Icc l r) :
      ∀ᶠ p in 𝓝 (Transition.base x), 0 < p.1.1 → 0 < p.1.2 →
        Gap.Half (Degree.ordinaryField A p.1) (-2*A.R) A.R p.2 ∧
        Gap.Half (-Degree.ordinaryField A p.1) (-2*A.R) A.R p.2 := by
    obtain ⟨s,hs,rfl,hclear⟩ := hhull x hx
    have hgeo := hg s ⟨hs.1.le,hs.2⟩
    obtain ⟨⟨f₁,h₁⟩,⟨f₂,h₂⟩⟩ := Gap.outer_legs a v P hR hK hs.1 hgeo hclear
    have hgt (t : ℝ) (ht : |t| ≤ 1) : |Gap.gate a.u.gReal R t s 1| < M := by
      have he := abs_le.mp ht
      have hlow := hgeo.inside t ⟨hgeo.left.trans_le he.1,he.2.trans_lt hgeo.right⟩
      exact (Gap.gate_bound ((Nat.cast_nonneg m).trans_lt hR) hlow).trans_lt (hgate t ht s hs)
    have hd (t : ℝ) (ht : |t| ≤ 1) : |Degree.gPrime A t| < N/2 := by
      rw [← a.data_prime v P h]
      exact hder t ht
    exact Gap.halves hr (a.data_zero v P h) hR hs.1 hM hN hsize hd
      (hgt (-1) (by norm_num)) (hgt 1 (by norm_num)) h₁ h₂
  have hleft := hlocal i θ hθ
  have hright := hlocal j φ hφ
  change y i θ = l at hl
  change y j φ = r at heq
  rw [hl] at hleft
  rw [heq] at hright
  have hall := Gap.extend hr (a.data_zero v P h) hlr hleft hright hsides b
  have hR' : 1 < R := lt_trans (by exact_mod_cast (show 1 < m by omega)) hR
  have hlo := Lower.points hroots v P h hR' hK b n
  have hav := Avoid.selected a v P hm hK ho hR hg hM hN hsize hgate hder b
  obtain ⟨ε,hε,w,hw,⟨hwhole,hlo,hav⟩,hf⟩ :=
    finite_jet_approx_with hK hcn hy hB hlocal hδ (hall.and (hlo.and hav))
  have herror (i : Fin (m-1)) :
      C1CloseOn (window K) (phaseProfile K)
        (scaledJump (fill ret) (y i) (c i) w ε) η :=
    ((((ha P ht i).2.add_errors (he' i).2).add_errors (hf i).2)).mono Subset.rfl
      (by unfold δ; linarith)
  let H : RationalApproximation b η :=
    ⟨Passage.perturbed A w ε, hdeg, Degree.perturbed_regular hr hw ε, rfl, hε, hR,
      a.e, a.small, fun i => c i / ε, fun i => div_ne_zero (hcn i) hε.ne',
      sliceRet (fill ret) w ε, fun i θ ht => ((hf i).1 θ ht).1,
      fun i θ ht => ((hf i).1 θ ht).2, herror⟩
  let W : WholeApproximation b η := ⟨H,l,r,hwin,hwhole hw hε⟩
  refine ⟨W,a.data_zero v P h,hav hw hε,?_⟩
  filter_upwards [hlo hw] with κ hk
  obtain ⟨Z,hZ,he⟩ := hk
  exact ⟨Z,hZ,fun i => ⟨⟨(he i).1.le,(he i).2.1.le⟩,(he i).2.2⟩⟩

/-- Proposition 8.2, with all of the geometric conclusions of
Theorem 1.1 for the very same field and family of cycles. -/
theorem proposition_8_2 {n : ℕ} (hn : 58 ≤ n) :
    let b := sizeAt n
    ∃ V : Hilbert16.Field, Hilbert16.DegreeLE V n ∧ (V 1).totalDegree = n ∧
      {x : Hilbert16.Plane | Hilbert16.velocity V x = 0}.encard ≤ (↑(n*(27*b-1)) : ℕ∞) ∧
      ∃ q : Fin (3*b^2-3) → Hilbert16.Plane, Function.Injective q ∧
        (∀ i, Hilbert16.velocity V (q i) = 0) ∧ NestAround V (countAt n) (range q) := by
  obtain ⟨hb,heb⟩ := size_valid n hn
  obtain ⟨η,hη,hpersist⟩ := phase_persistence (orderAt_valid hb)
  obtain ⟨W,hW⟩ := Enclosure.approximation n hb heb hη
  obtain ⟨κ,_,h⟩ := Enclosure.choose_field W hb (size_bounds n).1 hW hpersist
  exact ⟨Degree.exactPhysical W.H.data (sizeAt n) n κ,h⟩

end Sextic
