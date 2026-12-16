module

public import Sextic.DegreeFiniteTime

@[expose] public section

/-!
# Transfer from the rational equation to the polynomial estimate

Compactness preserves both strict inequalities in the C¹ bound. The same
positive parameter works simultaneously for every branch.
-/

noncomputable section
open Set Filter Topology Hilbert16
namespace Sextic.RationalApproximation

variable {b : ℕ} {η : ℝ} (H : RationalApproximation b η)

def mapAt (κ : ℝ) : ℝ → ℝ :=
  Degree.returnMap (Degree.approxField H.data b κ) (-2*H.data.R)

private def Works (V : ℝ → Field) (i : Fin (b^2-1)) (κ θ : ℝ) : Prop :=
  let y := phaseOrdinate H.data.R H.e i
  let P := Degree.returnMap (V κ) (-2*H.data.R)
  let f := displacement P y (H.factor i)
  0 < deriv P (y θ) ∧
  (∀ᶠ r in 𝓝 (y θ), ∃ T z, Hit (V κ) (-2*H.data.R) r (P r) T z) ∧
  |f θ - phaseProfile (orderAt b) θ| < η ∧
  |deriv f θ - deriv (phaseProfile (orderAt b)) θ| < η

private theorem works_near {V : ℝ → Field} (hV : V 0 = Degree.approxField H.data b 0)
    (hflow : ∀ q, ∃ F, Continuation.Runs V F q 0)
    (i : Fin (b^2-1)) {θ : ℝ} (hθ : θ ∈ window (orderAt b)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,θ), H.Works V i p.1 p.2 := by
  let y := phaseOrdinate H.data.R H.e i
  let P := fun κ => Degree.returnMap (V κ) (-2*H.data.R)
  let v := fun p : ℝ × ℝ => P p.1 p.2
  have hy := phaseOrdinate_contDiffAt (H.e_small i) H.R_large θ
  have he : P 0 =ᶠ[𝓝 (y θ)] H.ret := by
    filter_upwards [H.travel i θ hθ] with r hr
    obtain ⟨_,_,h⟩ := hr
    obtain ⟨_,_,h'⟩ := h.cleared H.regular b
    rw [← hV] at h'
    exact Degree.returnMap_eq h'.toHit
  obtain ⟨_,_,h⟩ := (H.travel i θ hθ).self_of_nhds
  obtain ⟨_,_,h'⟩ := h.cleared H.regular b
  rw [← hV] at h'
  obtain ⟨hv,hnear⟩ := h'.stable hflow
  change ContDiffAt ℝ ⊤ v (0,y θ) at hv
  let M := fun p : ℝ × ℝ => (p.1,y p.2)
  have hM : ContDiffAt ℝ ⊤ M (0,θ) :=
    contDiffAt_fst.prodMk (hy.comp (f := Prod.snd) (0,θ) contDiffAt_snd)
  have hd : 0 < vertical v (0,y θ) := by
    change 0 < deriv (P 0) (y θ)
    rw [he.deriv_eq]
    exact H.positive i θ hθ
  have hd' := (vertical_contDiffAt hv).continuousAt.eventually (lt_mem_nhds hd)
  let f := fun p : ℝ × ℝ => displacement (P p.1) y (H.factor i) p.2
  have hvM : ContDiffAt ℝ ⊤ (v ∘ M) (0,θ) := by
    change ContDiffAt ℝ ⊤ v (M (0,θ)) at hv
    exact hv.comp (0,θ) hM
  have hf : ContDiffAt ℝ ⊤ f (0,θ) := contDiffAt_const.mul (hvM.sub hM.snd)
  have he' : (fun t => f (0,t)) =ᶠ[𝓝 θ] displacement H.ret y (H.factor i) := by
    filter_upwards [hy.continuousAt.eventually he] with t ht
    change H.factor i * (P 0 (y t) - y t) = _
    rw [ht]
    rfl
  let g := phaseProfile (orderAt b)
  have he₀ : |f (0,θ) - g θ| < η := by
    rw [show f (0,θ) = _ from he'.self_of_nhds]
    exact (H.error i θ hθ).1
  have he₁ : |vertical f (0,θ) - deriv g θ| < η := by
    rw [show vertical f (0,θ) = _ from he'.deriv_eq]
    exact (H.error i θ hθ).2
  have hv₀ : ContinuousAt (fun p : ℝ × ℝ => |f p - g p.2|) (0,θ) :=
    (hf.continuousAt.sub ((phase_hasDerivAt _ θ).continuousAt.comp_of_eq
      continuousAt_snd rfl)).abs
  have hv₁ : ContinuousAt (fun p : ℝ × ℝ => |vertical f p - deriv g p.2|) (0,θ) :=
    ((vertical_contDiffAt hf).continuousAt.sub
      ((phase_continuous_deriv _).continuousAt.comp continuousAt_snd)).abs
  filter_upwards [hM.continuousAt.eventually hd', hM.continuousAt.eventually hnear.eventually_nhds,
    hv₀.eventually (gt_mem_nhds he₀), hv₁.eventually (gt_mem_nhds he₁)] with p hd'' hn he'' hd'''
  refine ⟨hd'', ?_, he'', hd'''⟩
  have ht : Tendsto (fun r => (p.1,r)) (𝓝 (y p.2)) (𝓝 (M p)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  filter_upwards [ht.eventually hn] with r hr
  obtain ⟨t,z,hz⟩ := hr
  exact ⟨t,z,hz.toHit⟩

private theorem works_all {V : ℝ → Field} (hV : V 0 = Degree.approxField H.data b 0)
    (hflow : ∀ q, ∃ F, Continuation.Runs V F q 0) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ i θ, θ ∈ window (orderAt b) → H.Works V i κ θ := by
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  apply eventually_all.mpr
  intro i
  exact isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ =>
    H.works_near hV hflow i hθ

/-- Transfer the error bounds to a polynomial family with the same
unperturbed field and locally analytic flow. -/
theorem family_bands (hb : 2 ≤ b) {V : ℝ → Field}
    (hV : V 0 = Degree.approxField H.data b 0)
    (hflow : ∀ q, ∃ F, Continuation.Runs V F q 0) :
    ∃ κ > 0, ∃ B : ReturnBands (V κ) (b ^ 2) (orderAt b), B.close η := by
  obtain ⟨κ, he, hκ⟩ := ((H.works_all hV hflow).and self_mem_nhdsWithin).exists
  let B : ReturnBands (V κ) (b ^ 2) (orderAt b) :=
    ⟨-2 * H.data.R, Degree.returnMap (V κ) (-2 * H.data.R), phaseOrdinate H.data.R H.e,
      H.factor, H.factor_ne,
      fun i θ _ => (phaseOrdinate_contDiffAt (H.e_small i) H.R_large θ).differentiableAt (by simp),
      fun _ _ _ _ hx hy heq => phaseOrdinate_inj (orderAt_valid hb) H.e_small H.R_large hx hy heq,
      fun i θ hθ => (he i θ hθ).1, fun i θ hθ => (he i θ hθ).2.1⟩
  exact ⟨κ, hκ, B, fun i θ hθ => (he i θ hθ).2.2⟩

include H in
theorem toApproximation : Nonempty (Approximation b η) := by
  obtain ⟨κ,he,hκ⟩ := ((H.works_all rfl (Degree.approx_local H.data b)).and self_mem_nhdsWithin).exists
  exact ⟨⟨H.data,H.bounded,H.regular,H.order,H.eps_pos,H.R_large,κ,hκ,H.e,H.e_small,
    H.factor,H.factor_ne,H.mapAt κ,fun i θ hθ => (he i θ hθ).1,
    fun i θ hθ => (he i θ hθ).2.1,fun i θ hθ => (he i θ hθ).2.2⟩⟩

include H in
theorem lift {δ : ℝ} (hδ : 0 < δ) : Nonempty (Approximation b (η+δ)) := by
  obtain ⟨a⟩ := H.toApproximation
  exact ⟨{a with error := fun i => (a.error i).mono Subset.rfl (by linarith)}⟩

end Sextic.RationalApproximation
