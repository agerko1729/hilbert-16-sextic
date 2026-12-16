module

public import Sextic.Asymptotics
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

/-!
# The rounding loss in the count

The leading term exceeds the count by at most 13 (n/29)⁵ for n ≥ 58.
On the subsequence n = 58k + 29 the loss is at least (n/29)⁵, so the
order of this estimate cannot be lowered for this choice of b.
-/

noncomputable section
open Filter Asymptotics
namespace Sextic

private lemma countAt_real {n : ℕ} (hn : 58 ≤ n) :
    (countAt n : ℝ) = (sizeAt n : ℝ)^6 - (sizeAt n : ℝ)^4 := by
  have hb := (size_valid n hn).1
  have hs : 1 ≤ sizeAt n ^ 2 := by nlinarith
  simp only [countAt, count, Nat.cast_mul, Nat.cast_sub hs, Nat.cast_pow, Nat.cast_one]
  ring

private lemma sixth_difference {x b : ℝ} (hb : 0 ≤ b) (hbx : b ≤ x) :
    (x-b)*x^5 ≤ x^6-b^6 ∧ x^6-b^6 ≤ 6*(x-b)*x^5 := by
  have hx : 0 ≤ x := hb.trans hbx
  have hd : 0 ≤ x-b := sub_nonneg.mpr hbx
  constructor
  · apply sub_nonneg.mp
    rw [show x^6-b^6-(x-b)*x^5 = (x-b)*b*(x^4 + b*x^3 + b^2*x^2 + b^3*x + b^4) by ring]
    positivity
  · apply sub_nonneg.mp
    rw [show 6*(x-b)*x^5-(x^6-b^6) =
      (x-b)^2*(5*x^4 + 4*b*x^3 + 3*b^2*x^2 + 2*b^3*x + b^4) by ring]
    positivity

theorem countAt_error {n : ℕ} (hn : 58 ≤ n) :
    0 ≤ ((n:ℝ)/29)^6 - countAt n ∧
      ((n:ℝ)/29)^6 - countAt n ≤ 13*((n:ℝ)/29)^5 := by
  let b : ℝ := sizeAt n
  let x : ℝ := n/29
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hx : 1 ≤ x := by
    have h : (58:ℝ) ≤ n := by exact_mod_cast hn
    dsimp [x]
    linarith
  have hl : 29*(sizeAt n:ℝ) ≤ n := by exact_mod_cast (size_bounds n).1
  have hu : (n:ℝ) < 29*(sizeAt n:ℝ)+58 := by exact_mod_cast (size_bounds n).2
  have hbx : b ≤ x := by dsimp [b,x]; linarith
  have hdiff : x-b ≤ 2 := by dsimp [b,x]; linarith
  rw [countAt_real hn]
  change 0 ≤ x^6 - (b^6-b^4) ∧ x^6 - (b^6-b^4) ≤ 13*x^5
  have h₄ : b^4 ≤ x^5 :=
    (pow_le_pow_left₀ hb hbx 4).trans (pow_le_pow_right₀ hx (by norm_num))
  have h₆ := pow_le_pow_left₀ hb hbx 6
  have hd := (sixth_difference hb hbx).2
  have hprod := mul_le_mul_of_nonneg_right hdiff (show 0 ≤ x^5 by positivity)
  constructor <;> linarith [pow_nonneg hb 4]

theorem countAt_bigO :
    IsBigO atTop (fun n : ℕ => (countAt n : ℝ) - (n:ℝ)^6 / 29^6)
      (fun n => (n:ℝ)^5) := by
  apply IsBigO.of_bound (13/29^5)
  filter_upwards [eventually_ge_atTop 58] with n hn
  obtain ⟨h₀,h₁⟩ := countAt_error hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, ← div_pow,
    abs_of_nonneg h₀, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^5)]
  exact h₁.trans_eq (by ring)

theorem countAt_not_littleO :
    ¬ IsLittleO atTop (fun n : ℕ => (countAt n : ℝ) - (n:ℝ)^6 / 29^6)
      (fun n => (n:ℝ)^5) := by
  intro h
  obtain ⟨k,hk⟩ := eventually_atTop.1 (h.bound (by positivity : (0:ℝ) < 1/(2*29^5)))
  let n := 58*(k+1)+29
  have hn : 58 ≤ n := by dsimp [n]; omega
  have he := hk n (by dsimp [n]; omega)
  obtain ⟨h₀,_⟩ := countAt_error hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, ← div_pow,
    abs_of_nonneg h₀, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^5), countAt_real hn] at he
  have hh : n = 29*sizeAt n+29 := by unfold sizeAt; dsimp [n]; omega
  have hh' : (n:ℝ) = 29*(sizeAt n:ℝ)+29 := by exact_mod_cast hh
  have hd : (n:ℝ)/29 - (sizeAt n:ℝ) = 1 := by linarith
  have hl := (sixth_difference (Nat.cast_nonneg (α := ℝ) (sizeAt n))
    (show (sizeAt n:ℝ) ≤ (n:ℝ)/29 by linarith)).1
  rw [hd,one_mul] at hl
  have hp : 0 < (n:ℝ)^5 := by positivity
  have hb : 0 ≤ (sizeAt n:ℝ)^4 := by positivity
  linarith

end Sextic
