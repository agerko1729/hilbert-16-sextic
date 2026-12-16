module

public import Sextic.Scales
public import Sextic.LocalBranch
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-!
# Power scales and the desingularized rational family

We use twice the exponents of the paper so that a geometric mean is
again an integral power. The parameter in the power scales may then
also be complex. All indices start at zero.
-/

noncomputable section
open Set Filter Topology

namespace Sextic

structure PowerScales (m : ℕ) where
  exponent : ℕ → ℕ
  pos : ∀ j, 0 < exponent j
  anti : ∀ {j k}, j < k → k < 3 * m → exponent k < exponent j

namespace PowerScales

def geometric (m K : ℕ) : PowerScales m where
  exponent j := (K + 2) ^ (3 * m - (j + 1))
  pos _ := pow_pos (by omega) _
  anti hjk hk := pow_lt_pow_right₀ (by omega) (by omega)

theorem geometric_gap {m K j k : ℕ} (hjk : j < k) (hk : k < 3 * m) :
    K * (geometric m K).exponent k < (geometric m K).exponent j := by
  change K * (K + 2) ^ (3 * m - (k + 1)) < (K + 2) ^ (3 * m - (j + 1))
  calc
    _ < (K + 2) * (K + 2) ^ (3 * m - (k + 1)) :=
      mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
    _ = (K + 2) ^ (3 * m - (k + 1) + 1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by omega) (by omega)

variable {m : ℕ} (d : PowerScales m)

def l (j : Fin m) := 2 * d.exponent (2 * j.val)
def a (j : Fin m) := 2 * d.exponent (2 * j.val + 1)
def L (j : Fin m) := 2 * d.exponent (2 * m + j.val)

def scales (x : ℝ) : Scales m :=
  ⟨fun j => x ^ d.l j, fun j => x ^ d.a j, fun j => x ^ d.L j⟩

theorem al (j : Fin m) : d.a j < d.l j :=
  Nat.mul_lt_mul_of_pos_left (d.anti (by omega) (by omega)) (by omega)

theorem la {j k : Fin m} (h : j < k) : d.l k < d.a j :=
  Nat.mul_lt_mul_of_pos_left (d.anti (by omega) (by omega)) (by omega)

theorem La (j k : Fin m) : d.L k < d.a j :=
  Nat.mul_lt_mul_of_pos_left (d.anti (by omega) (by omega)) (by omega)

theorem L_anti : StrictAnti d.L := fun _ _ h =>
  Nat.mul_lt_mul_of_pos_left (d.anti (by omega) (by omega)) (by omega)

theorem l_anti : StrictAnti d.l := fun _ _ h => (d.la h).trans (d.al _)
theorem a_anti : StrictAnti d.a := fun _ _ h => (d.al _).trans (d.la h)

variable {𝕂 : Type*} [RCLike 𝕂]

def g (x z : 𝕂) : 𝕂 :=
  (∑ j, (x ^ (d.l j + d.a j) + x ^ d.a j * z) / (z ^ 2 + x ^ (d.l j + d.a j))) +
    (∏ j, (1 - z / x ^ d.L j)) - 1

theorem g_eq (x : ℝ) (z : ℂ) : d.g (x : ℂ) z = (d.scales x).g z := by
  simp [g, Scales.g, Scales.p2, scales, pow_add]

theorem g_eq_real (x z : ℝ) : d.g x z = (d.scales x).gReal z := by
  simp [g, Scales.gReal, Scales.p2, scales, pow_add]

/-- Exponent bounds permitting cancellation of the small scale `x^e`
at the observation scale `x^q`. The first `k` terms have vanishing
constant part. All remaining terms have constant part one. -/
structure PoleSplit (k q e : ℕ) : Prop where
  small : ∀ j : Fin m, j.val < k → q + e ≤ d.a j
  large : ∀ j : Fin m, k ≤ j.val → d.l j + e ≤ q

structure Split (k q e : ℕ) : Prop extends d.PoleSplit k q e where
  far : ∀ j : Fin m, d.L j + e ≤ q

def poleTerm (k q e : ℕ) (j : Fin m) (p : 𝕂 × 𝕂) : 𝕂 :=
  if j.val < k then
    p.1 ^ (d.a j - (q + e)) * (p.1 ^ (d.l j - q) + p.2) /
      (p.2 ^ 2 + p.1 ^ (d.l j + d.a j - 2 * q))
  else
    p.1 ^ (q - (d.l j + e)) * (p.2 - p.1 ^ (q - d.a j) * p.2 ^ 2) /
      (1 + p.1 ^ (2 * q - (d.l j + d.a j)) * p.2 ^ 2)

def farTerm (q e : ℕ) (j : Fin m) (p : 𝕂 × 𝕂) : 𝕂 :=
  p.1 ^ (q - (d.L j + e)) * p.2 *
    ∏ h ∈ Finset.univ.filter (fun h => h < j), (1 - p.1 ^ (q - d.L h) * p.2)

def scaled (k q e : ℕ) (p : 𝕂 × 𝕂) : 𝕂 :=
  (∑ j, d.poleTerm k q e j p) - ∑ j, d.farTerm q e j p

def den (k q : ℕ) (j : Fin m) (p : 𝕂 × 𝕂) : 𝕂 :=
  if j.val < k then p.2 ^ 2 + p.1 ^ (d.l j + d.a j - 2 * q)
  else 1 + p.1 ^ (2 * q - (d.l j + d.a j)) * p.2 ^ 2

theorem den_continuous (k q : ℕ) (j : Fin m) : Continuous (d.den (𝕂 := 𝕂) k q j) := by
  unfold den
  split_ifs <;> fun_prop

theorem den_zero {k q e : ℕ} (h : d.PoleSplit k q e) (j : Fin m) (u : 𝕂) :
    d.den k q j (0, u) = if j.val < k then u ^ 2 else 1 := by
  have hal := d.al j
  unfold den
  split_ifs with hj
  · have := h.small j hj
    simp [show d.l j + d.a j - 2 * q ≠ 0 by omega]
  · have := h.large j (by omega)
    simp [show 2 * q - (d.l j + d.a j) ≠ 0 by omega]

theorem near_den_ne {k q e : ℕ} (h : d.Split k q e) {u : 𝕂} (hu : u ≠ 0) :
    ∀ᶠ p in 𝓝 (0, u), ∀ j, d.den k q j p ≠ 0 := by
  apply Filter.eventually_all.mpr
  intro j
  apply (d.den_continuous k q j).continuousAt.eventually_ne
  rw [d.den_zero h.toPoleSplit]
  split_ifs <;> simp [hu]

theorem scaled_smooth {k q e : ℕ} {p : 𝕂 × 𝕂} (hd : ∀ j, d.den k q j p ≠ 0) :
    ContDiffAt 𝕂 ⊤ (d.scaled k q e) p := by
  have hx : ContDiffAt 𝕂 ⊤ (Prod.fst : 𝕂 × 𝕂 → 𝕂) p := contDiffAt_fst
  have hu : ContDiffAt 𝕂 ⊤ (Prod.snd : 𝕂 × 𝕂 → 𝕂) p := contDiffAt_snd
  apply ContDiffAt.sub
  · apply ContDiffAt.sum
    intro j _
    have hj := hd j
    unfold poleTerm den at *
    split_ifs at hj ⊢
    · exact ((hx.pow _).mul ((hx.pow _).add hu)).div ((hu.pow 2).add (hx.pow _)) hj
    · exact ((hx.pow _).mul (hu.sub ((hx.pow _).mul (hu.pow 2)))).div
        (contDiffAt_const.add ((hx.pow _).mul (hu.pow 2))) hj
  · apply ContDiffAt.sum
    intro j _
    exact ((hx.pow _).mul hu).mul
      (contDiffAt_prod (fun _ _ => contDiffAt_const.sub ((hx.pow _).mul hu)))

theorem den_mul {k q e : ℕ} (h : d.PoleSplit k q e) (j : Fin m) {x : 𝕂} (hx : x ≠ 0) (u : 𝕂) :
    d.den k q j (x, u) * (if j.val < k then (x ^ q) ^ 2 else x ^ (d.l j + d.a j)) =
      (x ^ q * u) ^ 2 + x ^ (d.l j + d.a j) := by
  have hal := d.al j
  unfold den
  split_ifs with hj
  · have := h.small j hj
    rw [pow_sub₀ x hx (by omega : 2 * q ≤ d.l j + d.a j), mul_comm 2 q, pow_mul]
    field_simp
  · have := h.large j (by omega)
    rw [pow_sub₀ x hx (by omega : d.l j + d.a j ≤ 2 * q), mul_comm 2 q, pow_mul]
    field_simp
    ring

theorem den_actual_ne {k q e : ℕ} (h : d.Split k q e) (j : Fin m) {x u : 𝕂}
    (hx : x ≠ 0) (hd : d.den k q j (x, u) ≠ 0) :
    (x ^ q * u) ^ 2 + x ^ (d.l j + d.a j) ≠ 0 := by
  rw [← d.den_mul h.toPoleSplit j hx u]
  exact mul_ne_zero hd (by split_ifs <;> simp [hx])

theorem poleTerm_mul {k q e : ℕ} (h : d.PoleSplit k q e) (j : Fin m) {x u : 𝕂}
    (hx : x ≠ 0) (hd : d.den k q j (x, u) ≠ 0) :
    x ^ e * d.poleTerm k q e j (x, u) =
      (x ^ (d.l j + d.a j) + x ^ d.a j * (x ^ q * u)) /
        ((x ^ q * u) ^ 2 + x ^ (d.l j + d.a j)) - if j.val < k then 0 else 1 := by
  have hal := d.al j
  rw [← d.den_mul h j hx u]
  by_cases hj : j.val < k
  · have hl := h.small j hj
    have hterm : d.poleTerm k q e j (x, u) =
        x ^ (d.a j - (q + e)) * (x ^ (d.l j - q) + u) / d.den k q j (x, u) := by
      simp only [poleTerm, den, ite_eq_left hj]
    rw [ite_eq_left hj, ite_eq_left hj, sub_zero, hterm, pow_sub₀ x hx hl,
      pow_sub₀ x hx (by omega : q ≤ d.l j), pow_add, pow_add]
    simp only [← div_eq_mul_inv]
    field_simp [hx, hd]
  · have hl := h.large j (by omega)
    have hterm : d.poleTerm k q e j (x, u) =
        x ^ (q - (d.l j + e)) * (u - x ^ (q - d.a j) * u ^ 2) / d.den k q j (x, u) := by
      simp only [poleTerm, den, ite_eq_right hj]
    have hm := d.den_mul h j hx u
    rw [ite_eq_right hj, pow_add] at hm
    rw [ite_eq_right hj, ite_eq_right hj, hterm, pow_sub₀ x hx hl,
      pow_sub₀ x hx (by omega : d.a j ≤ q), pow_add, pow_add]
    simp only [← div_eq_mul_inv]
    field_simp [hx, hd]
    linear_combination hm

theorem farTerm_mul {k q e : ℕ} (h : d.Split k q e) (j : Fin m) {x : 𝕂}
    (hx : x ≠ 0) (u : 𝕂) :
    x ^ e * d.farTerm q e j (x, u) = (x ^ q * u / x ^ d.L j) *
      ∏ t ∈ Finset.univ.filter (fun t => t < j), (1 - x ^ q * u / x ^ d.L t) := by
  unfold farTerm
  rw [← mul_assoc]
  apply congrArg₂ (· * ·)
  · rw [pow_sub₀ x hx (h.far j), pow_add]
    field_simp
  · apply Finset.prod_congr rfl
    intro t _
    have ht := h.far t
    rw [pow_sub₀ x hx (by omega : d.L t ≤ q), div_eq_mul_inv]
    ring

private theorem tail_sum (m k : ℕ) :
    (∑ j : Fin m, if j.val < k then (0 : 𝕂) else 1) = (m - k : ℕ) := by
  by_cases h : k < m
  · let a : Fin m := ⟨k, h⟩
    have hs : Finset.univ.filter (fun j : Fin m => ¬ j.val < k) = Finset.Ici a := by
      ext j
      simp [a, Fin.le_def]
    rw [Finset.sum_ite]
    simp only [hs, Finset.sum_const_zero, zero_add, Finset.sum_const, Fin.card_Ici, nsmul_eq_mul,
      mul_one, a]
  · have hs : ∀ j : Fin m, j.val < k := fun j => by omega
    simp [hs, Nat.sub_eq_zero_of_le (le_of_not_gt h)]

/-- Equality with the original rational function away from its poles. -/
theorem scaled_eq {k q e : ℕ} (h : d.Split k q e) {x u : 𝕂} (hx : x ≠ 0)
    (hd : ∀ j, d.den k q j (x, u) ≠ 0) :
    d.g x (x ^ q * u) = (m - k : ℕ) + x ^ e * d.scaled k q e (x, u) := by
  unfold g scaled
  rw [Finset.prod_one_sub_ordered, mul_sub, Finset.mul_sum, Finset.mul_sum]
  simp_rw [d.poleTerm_mul h.toPoleSplit _ hx (hd _), d.farTerm_mul h _ hx u]
  rw [Finset.sum_sub_distrib, tail_sum]
  ring

theorem g_contDiffAt {x z : 𝕂} (hd : ∀ j, z ^ 2 + x ^ (d.l j + d.a j) ≠ 0) :
    ContDiffAt 𝕂 ⊤ (d.g x) z := by
  apply ContDiffAt.sub _ contDiffAt_const
  apply ContDiffAt.add
  · apply ContDiffAt.sum
    intro j _
    exact (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).div
      ((contDiffAt_id.pow 2).add contDiffAt_const) (hd j)
  · apply contDiffAt_prod
    intro j _
    exact contDiffAt_const.sub (contDiffAt_id.div_const _)

theorem scaled_deriv {k q e : ℕ} (h : d.Split k q e) {x u : 𝕂} (hx : x ≠ 0)
    (hd : ∀ j, d.den k q j (x, u) ≠ 0) :
    deriv (d.g x) (x ^ q * u) * x ^ q = x ^ e * vertical (d.scaled k q e) (x, u) := by
  have hg := (d.g_contDiffAt (fun j => d.den_actual_ne h j hx (hd j))).differentiableAt (by simp)
  have hs : DifferentiableAt 𝕂 (fun t => d.scaled k q e (x, t)) u :=
    ((d.scaled_smooth hd).differentiableAt (by simp)).comp u
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have he : (fun t => d.g x (x ^ q * t)) =ᶠ[𝓝 u]
      (fun t => (m - k : ℕ) + x ^ e * d.scaled k q e (x, t)) := by
    have hnear : ∀ᶠ t in 𝓝 u, ∀ j, d.den k q j (x, t) ≠ 0 :=
      Filter.eventually_all.mpr fun j =>
        ((d.den_continuous k q j).comp (continuous_const.prodMk continuous_id)).continuousAt.eventually_ne (hd j)
    exact hnear.mono fun _ ht => d.scaled_eq h hx ht
  have ha := hg.hasDerivAt.comp u ((hasDerivAt_id' u).const_mul (x ^ q))
  have hb := (hs.hasDerivAt.const_mul (x ^ e)).const_add ((m - k : ℕ) : 𝕂)
  simpa only [mul_one, vertical] using ha.unique (hb.congr_of_eventuallyEq he)

theorem poleTerm_zero {k q e : ℕ} (h : d.PoleSplit k q e) (j : Fin m) (u : 𝕂) :
    d.poleTerm k q e j (0, u) =
      (if d.a j = q + e then u⁻¹ else 0) + (if d.l j + e = q then u else 0) := by
  have hal := d.al j
  by_cases hj : j.val < k
  · have hl := h.small j hj
    rw [poleTerm, ite_eq_left hj, ite_eq_right (by omega : d.l j + e ≠ q), add_zero]
    simp only [zero_pow (by omega : d.l j - q ≠ 0),
      zero_pow (by omega : d.l j + d.a j - 2 * q ≠ 0), zero_add, add_zero]
    by_cases he : d.a j = q + e
    · simp only [he, ite_true, tsub_self, pow_zero, one_mul]
      by_cases hu : u = 0
      · simp [hu]
      · field_simp
    · simp [he, show d.a j - (q + e) ≠ 0 by omega]
  · have hl := h.large j (by omega)
    rw [poleTerm, ite_eq_right hj, ite_eq_right (by omega : d.a j ≠ q + e), zero_add]
    simp only [zero_pow (by omega : q - d.a j ≠ 0),
      zero_pow (by omega : 2 * q - (d.l j + d.a j) ≠ 0),
      zero_mul, sub_zero, add_zero, div_one]
    by_cases he : d.l j + e = q
    · simp [he]
    · simp [he, show q - (d.l j + e) ≠ 0 by omega]

theorem scaled_zero {k q e : ℕ} (h : d.Split k q e) (hf : ∀ j, d.L j + e < q) (u : 𝕂) :
    d.scaled k q e (0, u) =
      (∑ j, if d.a j = q + e then u⁻¹ else 0) + (∑ j, if d.l j + e = q then u else 0) := by
  have hz (j : Fin m) : d.farTerm q e j (0, u) = 0 := by
    have := hf j
    simp [farTerm, show q - (d.L j + e) ≠ 0 by omega]
  simp_rw [scaled, hz, d.poleTerm_zero h.toPoleSplit, Finset.sum_add_distrib, Finset.sum_const_zero,
    sub_zero]

end PowerScales
end Sextic
