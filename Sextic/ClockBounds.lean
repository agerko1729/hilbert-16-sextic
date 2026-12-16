module

public import Sextic.Clock
public import Sextic.DegreeOrdinaryFlow

@[expose] public section

/-! Uniform inward and progress estimates in the central part of the oval. -/
noncomputable section
open Set Filter Topology Hilbert16
namespace Sextic.Clock
open Degree

variable {A : Data}

private lemma ordinary_cont (A : Data) (i : Fin 2) :
    Continuous (fun q : (ℝ × ℝ) × Plane => velocity (ordinaryField A q.1) q.2 i) := by
  fin_cases i <;> simp [ordinaryField, clearedField, cleared, velocity, denominator, zDen,
    zNum, lDen, lNum, jDen, jNum, bDen, bNum, D, Passage.perturbed, Passage.atWidth,
    Data.ρ, Data.μ, Data.c] <;> fun_prop

private lemma horizontal_half {x : Plane} (ha : A.regular) (hx : -A.R < x 1) :
    1/2 < 1 + x 1 / (2*A.R) := by
  have : -(1/2:ℝ) < x 1 / (2*A.R) :=
    (lt_div_iff₀ (by linarith [ha.2.2.1])).mpr (by linarith)
  linarith

private lemma slope_near {x : Plane} {N : ℝ} (ha : A.regular) (hN : 0 < N)
    (hx : -A.R < x 1) (hz : x 1 ≠ 0) (hg : |gPrime A (x 0)| < N/2) :
    ∀ᶠ q : (ℝ × ℝ) × Plane in 𝓝 ((0,0),x),
      |velocity (ordinaryField A q.1) q.2 1| < N * velocity (ordinaryField A q.1) q.2 0 := by
  have hx' := horizontal_half ha hx
  have ho : Ordinary A x := ⟨hz, by linarith [ha.2.2.1]⟩
  have hs := zeroSpeed_positive ha ho
  have hv : |velocity (ordinaryField A (0,0)) x 1| < N * velocity (ordinaryField A (0,0)) x 0 := by
    rw [zeroVelocity ha]
    change |zeroSpeed A x * -gPrime A (x 0)| < N * (zeroSpeed A x * (1 + x 1/(2*A.R)))
    rw [abs_mul, abs_of_pos hs, abs_neg, mul_left_comm]
    apply mul_lt_mul_of_pos_left _ hs
    nlinarith
  exact (ordinary_cont A 1).abs.continuousAt.eventually_lt
    (continuousAt_const.mul (ordinary_cont A 0).continuousAt) hv

private def drift (A : Data) (x : Plane) := 1 + x 1/(2*A.R) - A.ε * B A (x 0) (x 1)

private lemma drift_near {x : Plane} (ha : A.regular) (hx : -A.R < x 1) :
    ∀ᶠ q : (ℝ × ℝ) × Plane in 𝓝 ((0,0),x), 0 < drift (Passage.perturbed A q.1.1 q.1.2) q.2 := by
  let f := fun q : (ℝ × ℝ) × Plane => drift (Passage.perturbed A q.1.1 q.1.2) q.2
  have hK : 0 < A.K := by linarith [ha.2.1]
  have hR := ha.2.2.1
  have hz : 0 < x 1 + 2*A.R := by linarith
  have hc : ContinuousAt f ((0,0),x) := by
    change ContinuousAt (fun q : (ℝ × ℝ) × Plane => 1 + q.2 1/(2*A.R) -
      q.1.2 * (q.1.1^8 * A.S.eval (q.2 0)/(2*A.K*((q.2 1+2*A.R)^2+(q.1.1^8)^2)))) ((0,0),x)
    fun_prop (disch := dsimp; positivity)
  have hp : 0 < f ((0,0),x) := by
    simp only [f,drift,Passage.perturbed,Passage.atWidth,zero_mul,sub_zero]
    linarith [horizontal_half ha hx]
  exact hc.eventually (lt_mem_nhds hp)

private lemma cleared_pos {x : Plane} (ha : A.regular) (he : 0 ≤ A.ε) (hp : 0 < drift A x) :
    0 < velocity (clearedField A) x 0 - L A (x 0) (x 1) * velocity (clearedField A) x 1 := by
  have hr : 0 < rational A x 0 - L A (x 0) (x 1) * rational A x 1 := by
    have hh := mul_nonneg he (J_nonneg A (x 0) (x 1))
    unfold drift at hp
    change 0 < 1 + x 1 /(2*A.R) + Z A _ _ * L A _ _ + A.ε * J A _ _ - A.ε * B A _ _ -
      L A _ _ * Z A _ _
    linarith
  rw [cleared_velocity ha, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_left_comm, ← mul_sub]
  exact mul_pos (denominator_pos ha x) hr

theorem estimates (ha : A.regular) {M N : ℝ} (hM : 0 < M) (hN : 0 < N) (hR : M + N < A.R)
    (hg : ∀ t, |t| ≤ 1 → |gPrime A t| < N/2) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), 0 < p.1 → 0 < p.2 →
      ∀ x : Plane, |x 0| ≤ 1 → |x 1| ≤ M + N →
        0 < velocity (ordinaryField A p) x 0 - L (Passage.perturbed A p.1 p.2) (x 0) (x 1)
            * velocity (ordinaryField A p) x 1 ∧
        (M ≤ |x 1| → |velocity (ordinaryField A p) x 1| < N * velocity (ordinaryField A p) x 0) := by
  let S : Set Plane := Icc ![-1,-(M+N)] ![1,M+N]
  have hS : IsCompact S := isCompact_Icc
  have hs : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), ∀ x ∈ S,
      0 < drift (Passage.perturbed A p.1 p.2) x ∧
      (M ≤ |x 1| → |velocity (ordinaryField A p) x 1| < N * velocity (ordinaryField A p) x 0) := by
    apply hS.eventually_forall_of_forall_eventually
    intro x hx
    have ht : |x 0| ≤ 1 := abs_le.mpr ⟨hx.1 0, hx.2 0⟩
    have hz : -A.R < x 1 := (neg_lt_neg hR).trans_le (hx.1 1)
    by_cases he : x 1 = 0
    · have hv : Continuous (fun q : (ℝ × ℝ) × Plane => |q.2 1|) := by fun_prop
      have hv' : |x 1| < M := by simpa [he] using hM
      filter_upwards [drift_near ha hz, (hv.tendsto ((0,0),x)).eventually (gt_mem_nhds hv')]
        with q h₁ h₂
      exact ⟨h₁, fun h => (not_le_of_gt h₂ h).elim⟩
    · filter_upwards [drift_near ha hz, slope_near ha hN hz he (hg _ ht)] with q h₁ h₂
      exact ⟨h₁, fun _ => h₂⟩
  filter_upwards [hs] with p hs hr he x ht hz
  have hx : x ∈ S := by
    constructor <;> intro i <;> fin_cases i
    · exact (abs_le.mp ht).1
    · exact (abs_le.mp hz).1
    · exact (abs_le.mp ht).2
    · exact (abs_le.mp hz).2
  exact ⟨cleared_pos (perturbed_regular ha hr p.2) he.le (hs x hx).1, (hs x hx).2⟩

end Sextic.Clock
