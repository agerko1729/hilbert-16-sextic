import Extras.BalanceDegree

/-!
# Balancing the two degree restrictions

The bound concerns the phase count, hence does not preclude other cycles.
The integer form of the arithmetic-geometric mean inequality and the
combination of the two restrictions are adapted from `Iteration.Budget`.
-/

noncomputable section
namespace Sextic.Balance

open Polynomial Sextic.Degree

/-- Product over the negative-sign scales, consisting of the m scales ℓ
and the m/2 even-indexed scales L, in any order. -/
def pairedProduct (m : ℕ) (lo hi : Fin (m + m/2) → ℝ) : Polynomial ℝ :=
  ∏ i, (X^2 - C ((lo i)^2)) * (X^2 - C ((hi i)^2))

theorem pairedProduct_degree {m : ℕ} (hm : Even m) (lo hi : Fin (m + m/2) → ℝ) :
    (pairedProduct m lo hi).natDegree = 6*m := by
  have h2 (c : ℝ) : (X^2 - C c).natDegree = 2 := natDegree_X_pow_sub_C
  have hn (c : ℝ) : X^2 - C c ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [h2]; decide)
  have h4 (x y : ℝ) : ((X^2 - C x) * (X^2 - C y)).natDegree = 4 := by
    rw [natDegree_mul (hn _) (hn _), h2, h2]
  unfold pairedProduct
  rw [natDegree_prod _ _ (fun _ _ => mul_ne_zero (hn _) (hn _))]
  simp only [h4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id]
  obtain ⟨k, hk⟩ := hm
  omega

/-- AM–GM for three entries m, m and d, with both sides multiplied by 8. -/
theorem product_bound (m d : ℕ) :
    216*m^2*d ≤ (4*m+2*d)^3 := by
  have hx : 0 ≤ ((m:ℤ)-d)^2*(8*m+d) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have h : 216*(m:ℤ)^2*d ≤ (4*m+2*d)^3 := by nlinarith only [hx]
  exact_mod_cast h

private theorem strict_product {m d b n : ℕ} (h₁ : 11*b ≤ n)
    (h₂ : 4*m+2*d+3 ≤ b*n) : 66^3 * (m^2*d) < n^6 := by
  have h : 11*(4*m+2*d+3) ≤ n^2 := by
    calc
      _ ≤ 11*(b*n) := Nat.mul_le_mul_left 11 h₂
      _ = 11*b*n := by ring
      _ ≤ n^2 := by simpa only [pow_two] using Nat.mul_le_mul_right n h₁
  calc
    _ = 11^3*(216*m^2*d) := by ring
    _ ≤ 11^3*(4*m+2*d)^3 := Nat.mul_le_mul_left _ (product_bound m d)
    _ = (11*(4*m+2*d))^3 := by rw [mul_pow]
    _ < (n^2)^3 := by gcongr; omega
    _ = n^6 := by ring

private theorem phase_bound {m K D : ℕ} (hm : 0 < m) (hD : D = 1+K/m) :
    (m-1)*(K-1) ≤ m^2*D := by
  have hk : K-1 ≤ m*D := by
    rw [hD, mul_add, mul_one]
    have := Nat.mod_add_div K m
    have := Nat.mod_lt K hm
    omega
  calc
    _ ≤ m*(m*D) := Nat.mul_le_mul (Nat.sub_le ..) hk
    _ = _ := by ring

/-- The two restrictions use only the lifted horizontal component. -/
theorem field_restrictions {m K b n : ℕ} (u : Scales m) {W P : Polynomial ℝ}
    {R T α β d ε κ : ℝ} (hm : 0 < m) (hK : 1 < K) (hp : ∀ i, 0 < u.p2 i)
    (hb : 0 < b) (hR : 0 < R) (hT : T ≠ 0) (hd : 0 < d) (he : ε ≠ 0) (hk : κ ≠ 0)
    (hP : 0 < P.natDegree)
    (hn : (physicalField (u.fieldData W P R T α β d ε K) b κ 0).totalDegree ≤ n) :
    11*b ≤ n ∧ 4*m+2*W.natDegree+2*P.natDegree+3 ≤ b*n := by
  let a := u.fieldData W P R T α β d ε K
  have ha : a.regular := u.fieldData_regular hp W P hR hd T α β ε hK
  have hs : a.S.eval 0 = 0 := by
    change (Scales.correction m P R T α β).eval 0 = 0
    simp [Scales.eval_correction]
  refine ⟨vertical_lower ha hs hb hk hn, ?_⟩
  have h := (graph_bound hb (physicalField (u.fieldData W P R T α β d ε K) b κ 0)).trans
    (Nat.mul_le_mul_left b hn)
  rw [restricted_degree u W P α β κ b hm hK hR hT hd he hP] at h
  omega

/-- The bounds with the exact degree supplied by the complete trace theorem. -/
theorem bound_of_degree {m K b n : ℕ} (u : Scales m) {W P : Polynomial ℝ}
    {R T α β d ε κ : ℝ} (hm : 0 < m) (hK : 1 < K) (hp : ∀ i, 0 < u.p2 i)
    (hb : 0 < b) (hR : 0 < R) (hT : T ≠ 0) (hd : 0 < d) (he : ε ≠ 0) (hk : κ ≠ 0)
    (hP : P.natDegree = 1+K/m)
    (hn : (physicalField (u.fieldData W P R T α β d ε K) b κ 0).totalDegree ≤ n) :
    66^3 * ((m-1)*(K-1)) < n^6 ∧
      (6*m ≤ W.natDegree → (16*66^3) * ((m-1)*(K-1)) < n^6) := by
  have hD : 0 < P.natDegree := by rw [hP]; positivity
  obtain ⟨h₁,h₂⟩ := field_restrictions u hm hK hp hb hR hT hd he hk hD hn
  have hc := phase_bound hm hP
  constructor
  · exact (Nat.mul_le_mul_left _ hc).trans_lt (strict_product h₁ (by omega))
  intro hw
  calc
    _ ≤ (16*66^3) * (m^2*P.natDegree) := Nat.mul_le_mul_left _ hc
    _ = 66^3 * ((4*m)^2*P.natDegree) := by ring
    _ < n^6 := strict_product h₁ (by omega)

end Sextic.Balance
