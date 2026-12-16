module

public import Sextic.CircuitSpec
public import Sextic.DegreeTransfer
public import Sextic.JetApprox
public import Sextic.SpectrumExistence

@[expose] public section

/-!
# Simultaneous approximation by one polynomial field

Fix the angular frequency before choosing the spectrum. Then take one
distant turning scale, one positive perturbation, one positive width,
and finally one positive shear parameter. Each choice preserves the
required estimates on every compact window.
-/

noncomputable section
open Set Filter Topology
namespace Sextic

theorem rational_approximation_of_circuit (hcir : CircuitReturn)
    {b : ℕ} (hb : 2 ≤ b) (he : Even b) {η : ℝ} (hη : 0 < η) :
    Nonempty (RationalApproximation b η) := by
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
  obtain ⟨a, ha⟩ := spectrum_exists hm hK ho hδ
  have hL (j : Fin m) := (a.Lpos j).ne'
  obtain ⟨P, hP, ht⟩ := a.u.exists_trace hm hbound hL a.ppos a.pinj
  obtain ⟨v⟩ := Turning.far_exists hm' hem a.Lpos
  have hc := Turning.leading_pos a.u hem a.Lpos
  have hj := eventually_all.mpr fun i =>
    a.corrected_smooth_close v P i hm' hc (ha P ht i).1 hδ
  obtain ⟨h, hR, hg, he'⟩ :=
    ((radius_large hc hm' m).and ((Turning.far_geometry a hm' hem v).and hj)).exists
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
    exact hcir a v P hR hK ho i θ hw (hg _ ⟨henergy.1.le, henergy.2.le⟩)
  obtain ⟨ε, hε, w, hw, hf⟩ := finite_jet_approx hK hcn hy hB hlocal hδ
  have hr : A.regular := a.u.fieldData_regular a.ppos a.W P
    ((Nat.cast_nonneg m).trans_lt hR) (by norm_num) _ _ _ _ (by omega)
  have hdeg : A.bounded m := a.u.fieldData_bounded hm' hL a.Wdeg hP _ _ _ _ _ _ _
  refine ⟨⟨Passage.perturbed A w ε, hdeg, Degree.perturbed_regular hr hw ε, rfl, hε, hR,
    a.e, a.small, fun i => c i / ε, fun i => div_ne_zero (hcn i) hε.ne',
    sliceRet (fill ret) w ε, fun i θ ht => ((hf i).1 θ ht).1,
    fun i θ ht => ((hf i).1 θ ht).2, ?_⟩⟩
  intro i
  exact ((((ha P ht i).2.add_errors (he' i).2).add_errors (hf i).2)).mono Subset.rfl
    (by unfold δ; linarith)

theorem return_approximation_of_circuit (hcir : CircuitReturn) : ReturnApproximation := by
  intro b hb he η hη
  obtain ⟨H⟩ := rational_approximation_of_circuit hcir hb he hη
  exact H.toApproximation

theorem sextic_of_circuit (hcir : CircuitReturn) : SexticLowerBound :=
  sextic_of_approximation (return_approximation_of_circuit hcir)

end Sextic
