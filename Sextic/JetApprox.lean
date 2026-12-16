module

public import Sextic.DegreeFill
public import Sextic.Corrected

@[expose] public section

/-!
# One perturbation and one width on every return window

At width zero the divided displacement is continuous, together with
its phase derivative, at zero perturbation. With perturbation fixed,
the corresponding estimates are then preserved at a positive width.
-/

noncomputable section
open Set Filter Topology
namespace Sextic
open Transition

def sliceRet (F : Transition) (w ε u : ℝ) := F ((w, ε), u)

def scaledJump (F : Transition) (y : ℝ → ℝ) (c w ε : ℝ) : ℝ → ℝ :=
  displacement (sliceRet F w ε) y (c / ε)

private def scaledRet (F : Transition) (y : ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  c * zeroWidth F (p.1, y p.2)

variable {F : Transition} {y B : ℝ → ℝ} {θ c δ : ℝ} {K : ℕ}

private theorem scaledRet_smooth (hy : ContDiffAt ℝ ⊤ y θ)
    (hf : Regular F (y θ)) : ContDiffAt ℝ ⊤ (scaledRet F y c) (0, θ) := by
  have hm : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => (p.1, y p.2)) (0, θ) :=
    contDiffAt_fst.prodMk (hy.comp (f := Prod.snd) (0, θ) contDiffAt_snd)
  exact contDiffAt_const.mul
    (hf.2.comp (f := fun p : ℝ × ℝ => (p.1, y p.2)) (0, θ) hm)

private theorem scaledRet_horizontal {b : ℝ} (hy : ContDiffAt ℝ ⊤ y θ)
    (hf : Jet F (y θ) b) : horizontal (scaledRet F y c) (0, θ) = c * b := by
  have hd := (scaledRet_smooth (c := c) hy hf.1).differentiableAt (by simp)
  have hv := hf.1.2.differentiableAt (by simp)
  rw [horizontal_eq hd, ← hf.2.2, horizontal_eq hv]
  have ha : DifferentiableAt ℝ (fun t => zeroWidth F (t, y θ)) 0 :=
    hv.comp (f := fun t : ℝ => (t, y θ)) 0 (differentiableAt_id.prodMk (differentiableAt_const _))
  exact (ha.hasDerivAt.const_mul c).deriv

private theorem window_unique (hK : 3 ≤ K) : UniqueDiffOn ℝ (window K) := by
  have hp := phaseRoot_mem hK ⟨0, by omega⟩
  exact uniqueDiffOn_Icc (hp.1.trans hp.2)

/-- The variation identity can be differentiated even at endpoints of
the closed phase interval by uniqueness of one-sided derivatives. -/
theorem perturbation_close (hK : 3 ≤ K) (hc : c ≠ 0)
    (hy : ∀ θ ∈ window K, ContDiffAt ℝ ⊤ y θ)
    (hB : ∀ θ ∈ window K, ContDiffAt ℝ ⊤ B θ)
    (hF : ∀ θ ∈ window K, Jet F (y θ) (c⁻¹ * B θ)) (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), C1CloseOn (window K) B (scaledJump F y c 0 ε) δ := by
  let U := firstQuotient (scaledRet F y c)
  have hsm (θ : ℝ) (ht : θ ∈ window K) := scaledRet_smooth (c := c) (hy θ ht) (hF θ ht).1
  have hval : ∀ θ ∈ window K, U (0, θ) = B θ := by
    intro θ ht
    rw [show U (0, θ) = horizontal (scaledRet F y c) (0, θ) from ite_eq_left rfl,
      scaledRet_horizontal (hy θ ht) (hF θ ht), ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hder (θ : ℝ) (ht : θ ∈ window K) :
      deriv (fun t => U (0, t)) θ = deriv B θ := by
    have he : (fun t => U (0, t)) = fun t => horizontal (scaledRet F y c) (0, t) :=
      funext fun _ => ite_eq_left rfl
    have hh : DifferentiableAt ℝ (fun t => U (0, t)) θ := by
      rw [he]
      exact ((horizontal_smooth (hsm θ ht)).differentiableAt (by simp)).comp θ
        ((differentiableAt_const 0).prodMk differentiableAt_id)
    have hu := (window_unique hK) θ ht
    rw [← hh.hasDerivAt.hasDerivWithinAt.derivWithin hu,
      ← (((hB θ ht).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt.congr_of_mem hval ht).derivWithin hu]
  have hnear := slice_close (U := U) (I := window K) isCompact_Icc
    (fun θ ht => ⟨quotientAt_zero (hsm θ ht), quotient_deriv_at_zero (hsm θ ht)⟩) hδ
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hnear hε θ ht
  change 0 < ε at hε
  have he : scaledJump F y c 0 ε =ᶠ[𝓝 θ] fun t => U (ε, t) := by
    filter_upwards [(hy θ ht).continuousAt.eventually (hF θ ht).2.1] with t ht'
    change c / ε * (F ((0, ε), y t) - y t) = _
    simp only [U, firstQuotient, ite_eq_right (ne_of_gt hε), scaledRet, zeroWidth]
    change F ((0, 0), y t) = y t at ht'
    rw [ht']
    ring
  rw [he.self_of_nhds, he.deriv_eq, ← hval θ ht, ← hder θ ht]
  exact hnear θ ht

variable {A : Degree.Data} {ret : Transition} {ε : ℝ}

private def ready (A : Degree.Data) (F : Transition) (p : Params) : Prop :=
  stable F p ∧ 0 < vertical F p ∧
    (0 < p.1.1 → ∃ T z, Degree.RationalHit (Passage.perturbed A p.1.1 p.1.2)
      (-2 * A.R) p.2 (F p) T z)

private theorem ready_near (hy : ∀ θ ∈ window K, ContinuousAt y θ)
    (hr : ∀ θ ∈ window K, LocalReturn A ret (y θ) (B θ)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ θ ∈ window K, ∀ᶠ p in 𝓝 ((0, ε), y θ), ready A (fill ret) p := by
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro θ ht
  obtain ⟨hj, hh⟩ := (hr θ ht).fill
  have hs := hj.1.1
  have hp : 0 < vertical (fill ret) (base (y θ)) := hj.deriv.symm ▸ zero_lt_one
  have he : ∀ᶠ p in 𝓝 (base (y θ)), ready A (fill ret) p :=
    hs.and ((hs.self_of_nhds.2.2.eventually (lt_mem_nhds hp)).and hh)
  have hc : ContinuousAt (fun p : ℝ × ℝ => (((0 : ℝ), p.1), y p.2)) (0, θ) :=
    (continuousAt_const.prodMk continuousAt_fst).prodMk ((hy θ ht).comp_of_eq continuousAt_snd rfl)
  exact hc.eventually he.eventually_nhds

private theorem width_close (hy : ∀ θ ∈ window K, ContDiffAt ℝ ⊤ y θ)
    (hf : ∀ θ ∈ window K, ∀ᶠ p in 𝓝 ((0, ε), y θ), stable F p) (hδ : 0 < δ) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), C1CloseOn (window K) (scaledJump F y c 0 ε) (scaledJump F y c w ε) δ := by
  let U := fun p : ℝ × ℝ => scaledJump F y c p.1 ε p.2
  have h : ∀ θ ∈ window K, ContinuousAt U (0, θ) ∧ ContinuousAt (vertical U) (0, θ) := by
    intro θ ht
    let M := fun p : ℝ × ℝ => ((p.1, ε), y p.2)
    have hc : ContinuousAt M (0, θ) :=
      (continuousAt_fst.prodMk continuousAt_const).prodMk
        ((hy θ ht).continuousAt.comp_of_eq continuousAt_snd rfl)
    have hh : stable F (M (0, θ)) := (hf θ ht).self_of_nhds
    refine ⟨continuousAt_const.mul ((hh.1.comp hc).sub hc.snd), ?_⟩
    have eq' : vertical U =ᶠ[𝓝 (0, θ)]
        fun p => c / ε * (vertical F (M p) * deriv y p.2 - deriv y p.2) := by
      have hh' := (continuous_snd.tendsto ((0 : ℝ), θ)).eventually ((hy θ ht).eventually (by simp))
      filter_upwards [hc.eventually (hf θ ht), hh'] with p hF hY
      have hd := (hY.differentiableAt (by simp)).hasDerivAt
      have hv : DifferentiableAt ℝ (sliceRet F p.1 ε) (y p.2) := hF.2.1
      exact (((hv.hasDerivAt.comp p.2 hd).sub hd).const_mul (c / ε)).deriv
    have hd' : ContinuousAt (deriv y) θ :=
      (((hy θ ht).fderiv_right (m := ⊤) le_top).clm_apply contDiffAt_const).continuousAt
    have hd : ContinuousAt (fun p : ℝ × ℝ => deriv y p.2) (0, θ) :=
      hd'.comp_of_eq continuousAt_snd rfl
    exact (continuousAt_const.mul (((hh.2.2.comp hc).mul hd).sub hd)).congr_of_eventuallyEq eq'
  exact (slice_close (I := window K) isCompact_Icc h hδ).filter_mono nhdsWithin_le_nhds

private theorem width_ready (hy : ∀ θ ∈ window K, ContinuousAt y θ)
    (hf : ∀ θ ∈ window K, ∀ᶠ p in 𝓝 ((0, ε), y θ), ready A F p) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ θ ∈ window K,
      0 < deriv (sliceRet F w ε) (y θ) ∧
        ∀ᶠ r in 𝓝 (y θ), ∃ T z, Degree.RationalHit (Passage.perturbed A w ε)
          (-2 * A.R) r (sliceRet F w ε r) T z := by
  have hnear : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ θ ∈ window K, ∀ᶠ p in 𝓝 ((w, ε), y θ), ready A F p := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro θ ht
    have hc : ContinuousAt (fun p : ℝ × ℝ => ((p.1, ε), y p.2)) (0, θ) :=
      (continuousAt_fst.prodMk continuousAt_const).prodMk ((hy θ ht).comp_of_eq continuousAt_snd rfl)
    exact hc.eventually (hf θ ht).eventually_nhds
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw' θ ht
  have hi : Tendsto (fun r => ((w, ε), r)) (𝓝 (y θ)) (𝓝 ((w, ε), y θ)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  exact ⟨(hw θ ht).self_of_nhds.2.1, (hi.eventually (hw θ ht)).mono fun _ hr => hr.2.2 hw'⟩

/-- Choose a single perturbation, then a single width. Both choices work
on the entire compact interval for every member of the finite family. -/
theorem finite_jet_approx_with {ι : Type*} [Finite ι] {y B : ι → ℝ → ℝ} {c : ι → ℝ}
    (hK : 3 ≤ K) (hc : ∀ i, c i ≠ 0)
    (hy : ∀ i θ, θ ∈ window K → ContDiffAt ℝ ⊤ (y i) θ)
    (hB : ∀ i θ, θ ∈ window K → ContDiffAt ℝ ⊤ (B i) θ)
    (hr : ∀ i θ, θ ∈ window K → LocalReturn A ret (y i θ) ((c i)⁻¹ * B i θ))
    (hδ : 0 < δ) {Q : ℝ × ℝ → Prop} (hq : ∀ᶠ p in 𝓝 (0,0), Q p) :
    ∃ ε > 0, ∃ w > 0, Q (w,ε) ∧ ∀ i,
      (∀ θ ∈ window K, 0 < deriv (sliceRet (fill ret) w ε) (y i θ) ∧
        ∀ᶠ r in 𝓝 (y i θ), ∃ T z, Degree.RationalHit (Passage.perturbed A w ε)
          (-2 * A.R) r (sliceRet (fill ret) w ε r) T z) ∧
      C1CloseOn (window K) (B i) (scaledJump (fill ret) (y i) (c i) w ε) δ := by
  have hy' (i : ι) (θ : ℝ) (ht : θ ∈ window K) := (hy i θ ht).continuousAt
  have h₁ := eventually_all.mpr fun i => perturbation_close hK (hc i) (hy i) (hB i)
    (fun θ ht => (hr i θ ht).fill.1) (half_pos hδ)
  have h₂ := eventually_all.mpr fun i => ready_near (hy' i) (hr i)
  have hεq : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝 ((0:ℝ),ε), Q p :=
    ((continuousAt_const.prodMk continuousAt_id).eventually hq.eventually_nhds).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨ε, hε₁, hε₂, heq, hε⟩ := (h₁.and (h₂.and (hεq.and self_mem_nhdsWithin))).exists
  have h₃ := eventually_all.mpr fun i => width_close (c := c i) (hy i)
    (fun θ ht => (hε₂ i θ ht).mono (fun _ h => h.1)) (half_pos hδ)
  have h₄ := eventually_all.mpr fun i => width_ready (hy' i) (hε₂ i)
  have hwq : ∀ᶠ w in 𝓝[>] (0:ℝ), Q (w,ε) :=
    ((continuousAt_id.prodMk continuousAt_const).eventually heq).filter_mono nhdsWithin_le_nhds
  obtain ⟨w, hw₁, hw₂, hQ, hw⟩ := (h₃.and (h₄.and (hwq.and self_mem_nhdsWithin))).exists
  refine ⟨ε, hε, w, hw, hQ, fun i => ⟨hw₂ i, ?_⟩⟩
  exact ((hε₁ i).add_errors (hw₁ i)).mono Subset.rfl (by linarith)

theorem finite_jet_approx {ι : Type*} [Finite ι] {y B : ι → ℝ → ℝ} {c : ι → ℝ}
    (hK : 3 ≤ K) (hc : ∀ i, c i ≠ 0)
    (hy : ∀ i θ, θ ∈ window K → ContDiffAt ℝ ⊤ (y i) θ)
    (hB : ∀ i θ, θ ∈ window K → ContDiffAt ℝ ⊤ (B i) θ)
    (hr : ∀ i θ, θ ∈ window K → LocalReturn A ret (y i θ) ((c i)⁻¹ * B i θ))
    (hδ : 0 < δ) :
    ∃ ε > 0, ∃ w > 0, ∀ i,
      (∀ θ ∈ window K, 0 < deriv (sliceRet (fill ret) w ε) (y i θ) ∧
        ∀ᶠ r in 𝓝 (y i θ), ∃ T z, Degree.RationalHit (Passage.perturbed A w ε)
          (-2 * A.R) r (sliceRet (fill ret) w ε r) T z) ∧
      C1CloseOn (window K) (B i) (scaledJump (fill ret) (y i) (c i) w ε) δ := by
  obtain ⟨ε, he, w, hw, _, h⟩ :=
    finite_jet_approx_with hK hc hy hB hr hδ (Q:=fun _ => True) (.of_forall fun _ => trivial)
  exact ⟨ε, he, w, hw, h⟩

end Sextic
