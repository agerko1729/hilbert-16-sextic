import Sextic.Exact
import Sextic.Circuit
import Extras.LowerRectangle

/-! On the two horizontal sides the zero-width cleared field is
nonsingular. On each vertical side the chosen sign polynomial
reinforces the reference vertical velocity at every width. -/
noncomputable section
open Set Filter Topology Hilbert16
namespace Sextic.Lower
open Degree

lemma pair_cont {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t => (![f t,g t] : Plane)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact hf
  · exact hg

private lemma ordinary_cont (A : Data) (i : Fin 2) :
    Continuous (fun q : (ℝ × ℝ) × Plane => velocity (ordinaryField A q.1) q.2 i) := by
  fin_cases i <;> simp [ordinaryField, clearedField, cleared, velocity, denominator, zDen,
    zNum, lDen, lNum, jDen, jNum, bDen, bNum, D, Passage.perturbed, Passage.atWidth,
    Data.ρ, Data.μ, Data.c] <;> fun_prop

theorem exact_cont (a : Data) (b n : ℕ) (i : Fin 2) :
    Continuous (fun p : ℝ × Plane => velocity (exactPullback a b n p.1) p.2 i) := by
  have hc (j : Fin 2) : Continuous (fun p : ℝ × Plane => velocity (approxField a b p.1) p.2 j) :=
    (continuous_apply j).comp (approx_smooth a b).continuous
  fin_cases i
  · exact hc 0
  · have h : (fun p : ℝ × Plane => velocity (exactPullback a b n p.1) p.2 1) =
        fun p => velocity (approxField a b p.1) p.2 1 + p.1 * p.2 0 ^ n := by
      ext p
      simp [velocity,exactPullback,addVertical]
    change Continuous (fun p : ℝ × Plane => velocity (exactPullback a b n p.1) p.2 1)
    rw [h]
    exact (hc 1).add (continuous_fst.mul (((continuous_apply 0).comp continuous_snd).pow n))

set_option maxHeartbeats 1000000 in
private lemma persists {α : Type*} [TopologicalSpace α] {v : α → Field} {k : α}
    {i : Fin 2} {σ : ℝ} (hc : Continuous (fun p : α × Plane => velocity (v p.1) p.2 i))
    {g : ℝ → Plane} (hg : Continuous g) {l r : ℝ} (h : ∀ x ∈ Icc l r, 0 < σ * velocity (v k) (g x) i) :
    ∀ᶠ p in 𝓝 k, ∀ x ∈ Icc l r, 0 < σ * velocity (v p) (g x) i := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hx
  have hp : Continuous (fun p : α × ℝ => σ * velocity (v p.1) (g p.2) i) :=
    continuous_const.mul (hc.comp (f := fun p : α × ℝ => (p.1,g p.2)) (continuous_fst.prodMk (hg.comp continuous_snd)))
  exact (hp.tendsto (k,x)).eventually (lt_mem_nhds (h x hx))

private lemma reference {A : Data} (hA : A.regular) (hR : 1 < A.R)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (x : ℝ) :
    0 < s * velocity (ordinaryField A (0,0)) ![x,-2*A.R+s] 0 := by
  let v : Plane := ![x,-2*A.R+s]
  have hv : Ordinary A v := by
    change -2*A.R+s ≠ 0 ∧ -2*A.R+s ≠ -2*A.R
    rcases hs with rfl|rfl <;> constructor <;> linarith
  have hp := zeroSpeed_positive hA hv
  rw [zeroVelocity hA]
  change 0 < s * (zeroSpeed A v * (1 + (-2*A.R+s)/(2*A.R)))
  have hden : 0 < 2*A.R := by linarith
  rw [show 1 + (-2*A.R+s)/(2*A.R) = s/(2*A.R) by field_simp]
  rw [mul_left_comm,←mul_div_assoc,← pow_two]
  exact mul_pos hp (div_pos (sq_pos_of_ne_zero (by rcases hs with rfl|rfl <;> norm_num)) hden)

theorem horizontal {A : Data} (hA : A.regular) (hR : 1 < A.R) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (b n : ℕ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), ∀ᶠ κ : ℝ in 𝓝 0, ∀ x ∈ Icc (-1:ℝ) 1,
      0 < s * velocity (exactPullback (Passage.perturbed A p.1 p.2) b n κ) ![x,-2*A.R+s] 0 := by
  have hg : Continuous (fun x : ℝ => (![x,-2*A.R+s] : Plane)) := pair_cont continuous_id continuous_const
  filter_upwards [persists (ordinary_cont A 0) hg (l := -1) (r := 1)
    (fun x _ => reference hA hR s hs x)] with p hp
  apply persists (exact_cont _ b n 0) hg
  rw [exactPullback_zero,velocity_approx_zero]
  exact hp

theorem side {A : Data} (hA : A.regular) {x : ℝ} (h : 0 < -gPrime A x * A.W.eval x) (b n : ℕ) :
    ∀ᶠ κ : ℝ in 𝓝 0, ∀ y ∈ Icc (-2*A.R-1) (-2*A.R+1),
      0 < -gPrime A x * velocity (exactPullback A b n κ) ![x,y] 1 := by
  apply persists (exact_cont _ b n 1) (pair_cont continuous_const continuous_id)
  intro y _
  rw [exactPullback_zero,velocity_approx_zero,cleared_velocity hA]
  change 0 < -gPrime A x * (MvPolynomial.eval ![x,y] (denominator A) * Z A x y)
  rw [mul_left_comm]
  apply mul_pos (denominator_pos hA _)
  have hd := hA.1
  unfold Z
  rw [←mul_div_assoc]
  apply div_pos _ (by positivity)
  rw [show -gPrime A x * (-y^2*gPrime A x + A.d^2*A.W.eval x) =
    (y*gPrime A x)^2 + A.d^2 * (-gPrime A x * A.W.eval x) by ring]
  positivity

end Sextic.Lower
