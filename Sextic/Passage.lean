module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The power coordinate of the central passage

The first integral in equation (7) of `shared_trace` uses a real power
of a positive number, even on the negative branch. The entrance label is
signed, and the endpoint at zero is an ordinary odd integer power.
-/

noncomputable section

open Set

namespace Sextic.Passage

def coeff (K : ℕ) : ℝ := 2 * K / ((K : ℝ) - 1)

theorem two_lt_coeff {K : ℕ} (hK : 1 < K) : 2 < coeff K := by
  have h : (1 : ℝ) < K := by exact_mod_cast hK
  unfold coeff
  rw [lt_div_iff₀ (sub_pos.mpr h)]
  linarith

def base (t u : ℝ) : ℝ := u + (1 - u) * t ^ 2

def den (c t u : ℝ) : ℝ := c * u + (c - 2) * (1 - u) * t ^ 2

def speed (c ρ t u : ℝ) : ℝ :=
  t * (1 - t ^ 2) / (den c t u + ρ * (1 - u))

def xi (c t u : ℝ) : ℝ := t * base t u ^ (-1 / c : ℝ)

def xiT (c t u : ℝ) : ℝ :=
  base t u ^ (-1 / c : ℝ) * den c t u / (c * base t u)

def xiU (c t u : ℝ) : ℝ :=
  -base t u ^ (-1 / c : ℝ) * t * (1 - t ^ 2) / (c * base t u)

theorem base_pos {t u : ℝ} (ht : t ≠ 0) (hu : u ∈ Icc 0 1) : 0 < base t u := by
  rcases hu with ⟨hu, hu'⟩
  unfold base
  rcases hu.eq_or_lt with rfl | hu
  · simpa using sq_pos_of_ne_zero ht
  · exact add_pos_of_pos_of_nonneg hu (mul_nonneg (sub_nonneg.mpr hu') (sq_nonneg _))

theorem den_pos {c t u : ℝ} (hc : 2 < c) (ht : t ≠ 0) (hu : u ∈ Icc 0 1) :
    0 < den c t u := by
  have hid : den c t u = (c - 2) * base t u + 2 * u := by unfold den base; ring
  rw [hid]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hc) (base_pos ht hu))
    (mul_nonneg (by norm_num) hu.1)

theorem xiT_pos {c t u : ℝ} (hc : 2 < c) (ht : t ≠ 0) (hu : u ∈ Icc 0 1) :
    0 < xiT c t u :=
  div_pos (mul_pos (Real.rpow_pos_of_pos (base_pos ht hu) _) (den_pos hc ht hu))
    (mul_pos (by linarith) (base_pos ht hu))

/-- Chain rule in any trajectory parameter, including `z` or `u`. -/
theorem xi_chain {c x t' u' : ℝ} {t u : ℝ → ℝ}
    (hc : c ≠ 0) (hb : 0 < base (t x) (u x))
    (ht : HasDerivAt t t' x) (hu : HasDerivAt u u' x) :
    HasDerivAt (fun y => xi c (t y) (u y))
      (xiT c (t x) (u x) * t' + xiU c (t x) (u x) * u') x := by
  have h := hu.add ((hu.const_sub 1).mul (ht.pow 2))
  have hr := ht.mul (h.rpow_const (p := -1 / c) (Or.inl hb.ne'))
  convert! hr using 1
  unfold xiT xiU
  change _ = t' * base (t x) (u x) ^ (-1 / c : ℝ) +
    t x * (_ * (-1 / c) * base (t x) (u x) ^ (-1 / c - 1 : ℝ))
  rw [Real.rpow_sub hb, Real.rpow_one]
  field_simp [hc, hb.ne']
  unfold den base
  simp only [Pi.pow_apply]
  ring

theorem hasDerivAt_xi_t {c t u : ℝ} (hc : c ≠ 0) (hb : 0 < base t u) :
    HasDerivAt (fun s => xi c s u) (xiT c t u) t := by
  simpa using xi_chain hc hb (hasDerivAt_id' t) (hasDerivAt_const t u)

theorem hasDerivAt_xi_u {c t u : ℝ} (hc : c ≠ 0) (hb : 0 < base t u) :
    HasDerivAt (xi c t) (xiU c t u) u := by
  simpa using xi_chain hc hb (hasDerivAt_const u t) (hasDerivAt_id' u)

/-- Equation (7). -/
theorem transport {c t u : ℝ} (hc : 2 < c) (ht : t ≠ 0) (hu : u ∈ Icc 0 1) :
    xiU c t u + xiT c t u * speed c 0 t u = 0 := by
  have hc' : c ≠ 0 := by linarith
  simp only [xiU, xiT, speed, zero_mul, add_zero]
  field_simp [hc', (den_pos hc ht hu).ne', (base_pos ht hu).ne']
  ring

/-- A continuous solution on the closed interval preserves its entrance label. -/
theorem first_integral {c : ℝ} {t : ℝ → ℝ} (hc : 2 < c)
    (ht : ∀ u ∈ Icc (0 : ℝ) 1, t u ≠ 0) (hcont : ContinuousOn t (Icc 0 1))
    (hode : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt t (speed c 0 (t u) u) u)
    {u : ℝ} (hu : u ∈ Icc 0 1) : xi c (t u) u = xi c (t 1) 1 := by
  have hcon : ContinuousOn (fun v => xi c (t v) v) (Icc 0 1) := by
    unfold xi base
    exact hcont.mul ((continuousOn_id.add ((continuousOn_const.sub continuousOn_id).mul
      (hcont.pow 2))).rpow_const (fun x hx => Or.inl (base_pos (ht x hx) hx).ne'))
  have hzero : ∀ v ∈ interior (Icc (0 : ℝ) 1),
      HasDerivAt (fun w => xi c (t w) w) 0 v := by
    rw [interior_Icc]
    intro v hv
    have hv' := Ioo_subset_Icc_self hv
    have h := xi_chain (by linarith : c ≠ 0) (base_pos (ht v hv') hv')
      (hode v hv) (hasDerivAt_id' v)
    rw [mul_one, add_comm, transport hc (ht v hv') hv'] at h
    exact h
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hcon
    (fun v hv => (hzero v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hzero v hv).deriv.ge)
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) hcon
    (fun v hv => (hzero v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hzero v hv).deriv.le)
  exact le_antisymm (hm hu ⟨zero_le_one, le_rfl⟩ hu.2) (ha hu ⟨zero_le_one, le_rfl⟩ hu.2)

@[simp] theorem xi_one (c t : ℝ) : xi c t 1 = t := by simp [xi, base]

@[simp] theorem xi_neg (c t u : ℝ) : xi c (-t) u = -xi c t u := by simp [xi, base]

lemma endpoint_factor {K : ℕ} (hK : 1 < K) (ho : Odd K) (a : ℝ) :
    base (a ^ K) 0 ^ (-1 / coeff K : ℝ) = (a ^ (K - 1))⁻¹ := by
  obtain ⟨m, hm⟩ := ho
  have hK' : (1 : ℝ) < K := by exact_mod_cast hK
  have heq : (K : ℝ) = 2 * m + 1 := by exact_mod_cast hm
  have he : (K : ℝ) * (-1 / coeff K) = -(m : ℝ) := by
    unfold coeff
    field_simp
    rw [heq]
    ring
  have hp : base (a ^ K) 0 = (a ^ 2) ^ K := by
    simp only [base, zero_add, sub_zero, one_mul, ← pow_mul, Nat.mul_comm]
  rw [hp, ← Real.rpow_natCast_mul (sq_nonneg a), he, Real.rpow_neg (sq_nonneg a),
    Real.rpow_natCast, ← pow_mul, show K - 1 = 2 * m by omega]

theorem xi_at_power {K : ℕ} (hK : 1 < K) (ho : Odd K) (a : ℝ) :
    xi (coeff K) (a ^ K) 0 = a := by
  by_cases ha : a = 0
  · simp [ha, xi, zero_pow (by omega : K ≠ 0)]
  rw [xi, endpoint_factor hK ho]
  have hp : a ^ K = a * a ^ (K - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ K)]
  rw [hp, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]

theorem xiT_at_power {K : ℕ} (hK : 1 < K) (ho : Odd K) {a : ℝ} (ha : a ≠ 0) :
    xiT (coeff K) (a ^ K) 0 = 1 / ((K : ℝ) * a ^ (K - 1)) := by
  have h : (1 : ℝ) < K := by exact_mod_cast hK
  rw [xiT, endpoint_factor hK ho]
  simp only [den, base, mul_zero, sub_zero, zero_add, mul_one, one_mul, coeff]
  field_simp [ha, (sub_pos.mpr h).ne', (lt_trans zero_lt_one h).ne']
  ring

@[simp] theorem xi_zero (c u : ℝ) : xi c 0 u = 0 := by simp [xi]

theorem xi_pos {c u t : ℝ} (hu : u ∈ Icc 0 1) (ht : 0 < t) : 0 < xi c t u :=
  mul_pos ht (Real.rpow_pos_of_pos (base_pos ht.ne' hu) _)

theorem xi_strictMono {c u : ℝ} (hc : 2 < c) (hu : u ∈ Icc 0 1) :
    StrictMono (fun t => xi c t u) := by
  have hc' : c ≠ 0 := by linarith
  have hpos : StrictMonoOn (fun t => xi c t u) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
    · intro t ht
      exact (hasDerivAt_xi_t hc' (base_pos (ne_of_gt ht) hu)).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      intro t ht
      rw [(hasDerivAt_xi_t hc' (base_pos (ne_of_gt ht) hu)).deriv]
      exact xiT_pos hc (ne_of_gt ht) hu
  have hneg : ∀ t : ℝ, t < 0 → xi c t u < 0 := by
    intro t ht
    simpa using xi_pos (c := c) hu (neg_pos.mpr ht)
  intro x y hxy
  change xi c x u < xi c y u
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · simpa using hpos (neg_pos.mpr hy) (neg_pos.mpr hx) (neg_lt_neg hxy)
    · simpa using hneg x hx
    · exact (hneg x hx).trans (xi_pos hu hy)
  · simpa using (xi_pos (c := c) hu hxy)
  · exact hpos hx (hx.trans hxy) hxy

private theorem xi_compare {c t u v : ℝ} (hc : 2 < c) (ht : 0 < t)
    (hu : u ∈ Icc 0 1) (h : base t u ≤ base t v) : xi c t v ≤ xi c t u :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (base_pos ht.ne' hu) h
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))) ht.le

private theorem exists_preimage_pos {K : ℕ} (hK : 1 < K) (ho : Odd K)
    {a u : ℝ} (ha : 0 < a) (hu : u ∈ Icc 0 1) :
    ∃ t ∈ uIcc a (a ^ K), xi (coeff K) t u = a := by
  have hc := two_lt_coeff hK
  have hp : 0 < a ^ K := pow_pos ha _
  have hcon : ContinuousOn (fun t => xi (coeff K) t u) (uIcc a (a ^ K)) := by
    intro t ht
    have h : 0 < t := lt_of_lt_of_le (lt_min ha hp) ht.1
    exact (hasDerivAt_xi_t (by linarith) (base_pos h.ne' hu)).continuousAt.continuousWithinAt
  apply intermediate_value_uIcc hcon
  change a ∈ uIcc (xi (coeff K) a u) (xi (coeff K) (a ^ K) u)
  rcases le_total a 1 with ha' | ha'
  · have hp' : a ^ K ≤ 1 := pow_le_one₀ ha.le ha'
    have h₁ : base a u ≤ base a 1 := by
      unfold base
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ 1 - a ^ 2 by nlinarith)]
    have h₂ : base (a ^ K) 0 ≤ base (a ^ K) u := by
      unfold base
      nlinarith [mul_nonneg hu.1 (show 0 ≤ 1 - (a ^ K) ^ 2 by nlinarith)]
    apply mem_uIcc_of_ge
    · simpa only [xi_at_power hK ho] using xi_compare hc hp ⟨le_rfl, zero_le_one⟩ h₂
    · simpa only [xi_one] using xi_compare hc ha hu h₁
  · have hp' : 1 ≤ a ^ K := one_le_pow₀ ha'
    have h₁ : base a 1 ≤ base a u := by
      unfold base
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ a ^ 2 - 1 by nlinarith)]
    have h₂ : base (a ^ K) u ≤ base (a ^ K) 0 := by
      unfold base
      nlinarith [mul_nonneg hu.1 (show 0 ≤ (a ^ K) ^ 2 - 1 by nlinarith)]
    apply mem_uIcc_of_le
    · simpa only [xi_one] using xi_compare hc ha ⟨zero_le_one, le_rfl⟩ h₁
    · simpa only [xi_at_power hK ho] using xi_compare hc hp hu h₂

theorem exists_preimage {K : ℕ} (hK : 1 < K) (ho : Odd K)
    (a : ℝ) {u : ℝ} (hu : u ∈ Icc 0 1) :
    ∃ t ∈ uIcc a (a ^ K), xi (coeff K) t u = a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · obtain ⟨t, ht, he⟩ := exists_preimage_pos hK ho (neg_pos.mpr ha) hu
    refine ⟨-t, ?_, by rw [xi_neg, he, neg_neg]⟩
    rw [ho.neg_pow, mem_uIcc] at ht
    rcases ht with h | h
    · exact mem_uIcc_of_ge (by linarith [h.2]) (by linarith [h.1])
    · exact mem_uIcc_of_le (by linarith [h.2]) (by linarith [h.1])
  · exact ⟨0, left_mem_uIcc, xi_zero _ _⟩
  · exact exists_preimage_pos hK ho ha hu

/-- Inverse in the first coordinate. Its behavior outside the strip is unspecified. -/
def path (K : ℕ) (a u : ℝ) : ℝ := Function.invFun (fun t => xi (coeff K) t u) a

theorem path_eq_of_xi {K : ℕ} (hK : 1 < K) {a t u : ℝ} (hu : u ∈ Icc 0 1)
    (he : xi (coeff K) t u = a) : path K a u = t := by
  subst a
  exact Function.leftInverse_invFun (xi_strictMono (two_lt_coeff hK) hu).injective t

theorem xi_path {K : ℕ} (hK : 1 < K) (ho : Odd K) (a : ℝ) {u : ℝ} (hu : u ∈ Icc 0 1) :
    xi (coeff K) (path K a u) u = a := by
  obtain ⟨t, _, he⟩ := exists_preimage hK ho a hu
  rw [path_eq_of_xi hK hu he, he]

theorem path_ne_zero {K : ℕ} (hK : 1 < K) (ho : Odd K) {a u : ℝ}
    (ha : a ≠ 0) (hu : u ∈ Icc 0 1) : path K a u ≠ 0 := by
  intro h
  exact ha (by rw [← xi_path hK ho a hu, h, xi_zero])

theorem path_mem {K : ℕ} (hK : 1 < K) (ho : Odd K) (a : ℝ) {u : ℝ} (hu : u ∈ Icc 0 1) :
    path K a u ∈ uIcc a (a ^ K) := by
  obtain ⟨t, ht, he⟩ := exists_preimage hK ho a hu
  rwa [path_eq_of_xi hK hu he]

theorem path_one {K : ℕ} (hK : 1 < K) (a : ℝ) : path K a 1 = a :=
  path_eq_of_xi hK ⟨zero_le_one, le_rfl⟩ (xi_one _ _)

theorem path_zero {K : ℕ} (hK : 1 < K) (ho : Odd K) (a : ℝ) : path K a 0 = a ^ K :=
  path_eq_of_xi hK ⟨le_rfl, zero_le_one⟩ (xi_at_power hK ho a)

/-- Every nonvanishing solution of the limiting ODE is the same inverse path. -/
theorem solution_eq_path {K : ℕ} (hK : 1 < K) {t : ℝ → ℝ}
    (ht : ∀ u ∈ Icc (0 : ℝ) 1, t u ≠ 0) (hcont : ContinuousOn t (Icc 0 1))
    (hode : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt t (speed (coeff K) 0 (t u) u) u)
    {u : ℝ} (hu : u ∈ Icc 0 1) : t u = path K (t 1) u := by
  have he := first_integral (two_lt_coeff hK) ht hcont hode hu
  rw [xi_one] at he
  exact (path_eq_of_xi hK hu he).symm

end Sextic.Passage
