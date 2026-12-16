import Sextic.DegreeData
import Mathlib.Tactic

/-!
# Two restrictions of the lifted horizontal component

Adapted from the companion project *Degree limits for the inverse-branch
construction*, modules `Iteration.Axes`, `Iteration.Vertical` and
`Iteration.Horizontal`. Here we also compute the transferred coefficient and
retain the degree contribution of the orientation polynomial.
-/

noncomputable section
namespace Sextic.Balance
open Polynomial Sextic.Degree

/-- Restrict a bivariate polynomial to a coordinate axis. -/
def axis (i : Fin 2) : Poly →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = i then X else 0)

@[simp] lemma axis_C (i : Fin 2) (r : ℝ) : axis i (MvPolynomial.C r) = C r := by simp [axis]
@[simp] lemma axis_X (i j : Fin 2) : axis i (MvPolynomial.X j) = if j = i then X else 0 := by
  simp [axis]

lemma axis_zero (p : Poly) :
    axis 0 p = ∑ i ∈ p.support, C (p.coeff i) * X^(i 0) * 0^(i 1) := by
  unfold axis
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two, mul_assoc]

lemma axis_one (p : Poly) :
    axis 1 p = ∑ i ∈ p.support, C (p.coeff i) * 0^(i 0) * X^(i 1) := by
  unfold axis
  rw [MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two,mul_assoc]

lemma axis_degree (p : Poly) : (axis 0 p).natDegree ≤ p.totalDegree := by
  rw [axis_zero]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  by_cases hn : i 1 = 0
  · rw [hn,pow_zero,mul_one]
    apply (natDegree_C_mul_le ..).trans
    rw [natDegree_X_pow]
    exact (MvPolynomial.monomial_le_degreeOf _ hi).trans (MvPolynomial.degreeOf_le_totalDegree p 0)
  rw [zero_pow hn,mul_zero,natDegree_zero]
  exact Nat.zero_le _

lemma baseb {b r k j : ℕ} (hb : 0 < b) (hr : r < b) :
    k*b = r + b*j ↔ r = 0 ∧ j = k := by
  constructor
  · intro h
    have ht := congrArg (fun u => u % b) h
    dsimp only at ht
    rw [Nat.mul_mod_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr] at ht
    subst r
    exact ⟨rfl,by nlinarith⟩
  rintro ⟨rfl,rfl⟩
  rw [zero_add,mul_comm]

lemma axis_term {b : ℕ} (hb : 0 < b) (v κ : ℝ) (a j k : ℕ) :
    (C v * X^(a % b) * 0^(a/b) * ((0-X^b)*C κ⁻¹)^j).coeff (k*b) =
      (-κ⁻¹)^k * (C v * 0^a * X^j).coeff k := by
  by_cases ha : a/b = 0
  swap
  · have ha' : a ≠ 0 := by intro h; simp [h] at ha
    simp [zero_pow ha,zero_pow ha']
  have hab : a < b := by
    have hx : a / b < 1 := by omega
    simpa using (Nat.div_lt_iff_lt_mul hb).mp hx
  rw [ha,pow_zero,mul_one,Nat.mod_eq_of_lt hab]
  have he : ((0-X^b)*C κ⁻¹)^j = C ((-κ⁻¹)^j) * X^(b*j) := by
    rw [zero_sub,neg_mul, ← mul_neg, ← map_neg,mul_pow,← pow_mul,← map_pow]
    ring
  rw [he,mul_mul_mul_comm, ← map_mul, ← pow_add, coeff_C_mul_X_pow]
  by_cases h : a = 0
  · subst a
    simp only [pow_zero,mul_one,coeff_C_mul_X_pow,baseb hb hab,eq_self,true_and]
    by_cases h : j = k <;> simp [h,eq_comm,mul_comm]
  · simp only [zero_pow h,mul_zero,zero_mul,coeff_zero]
    rw [if_neg ((baseb hb hab).not.mpr (by tauto))]

theorem axis_transfer {b : ℕ} (hb : 0 < b) (p : Poly) (κ : ℝ) (k : ℕ) :
    (axis 0 (compress b κ p)).coeff (k*b) = (-κ⁻¹)^k * (axis 1 p).coeff k := by
  rw [axis_one,compress,map_sum,finset_sum_coeff,finset_sum_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Sextic.Degree.vertical,map_mul,map_pow,map_sub,axis_X,axis_C,ite_true,eq_self,
    show (1:Fin 2) ≠ 0 by decide, ite_false]
  exact axis_term hb _ _ _ _ _

lemma axis_horizontal (p : Polynomial ℝ) : axis 1 (horizontal p) = C (p.eval 0) := by
  simp [horizontal, Polynomial.eval_eq_sum, Polynomial.sum]

set_option maxHeartbeats 2000000 in
/-- Pure vertical coefficient of the cleared horizontal velocity. -/
theorem vertical_coeff {a : Data} (hS : a.S.eval 0 = 0) :
    (axis 1 (cleared a).1).coeff 11 = a.c * (a.E.eval 0)^2 / (2*a.R) := by
  simp only [cleared, D, denominator, zDen, lDen, jDen, bDen, zNum, lNum, jNum, bNum,
    map_mul, map_add, map_sub, map_pow, axis_C, axis_X, axis_horizontal, hS,
    show (0:Fin 2) ≠ 1 by decide, ite_false, eq_self, ite_true,
    map_zero, zero_pow (by decide : 2≠0), mul_zero, zero_mul, add_zero, sub_zero, map_one]
  compute_degree!
  ring

/-- In physical coordinates, the vertical coefficient contributes to `x^(11*b)`. -/
theorem physical_coeff {a : Data} {b : ℕ} (hb : 0 < b) (κ : ℝ) (hS : a.S.eval 0 = 0) :
    (axis 0 (physicalField a b κ 0)).coeff (11*b) =
      (-κ⁻¹)^11 * (a.c * (a.E.eval 0)^2 / (2*a.R)) := by
  change (axis 0 (compress b κ (cleared a).1)).coeff (11*b) = _
  rw [axis_transfer hb, vertical_coeff hS]

theorem vertical_lower {a : Data} {b n : ℕ} {κ : ℝ} (ha : a.regular)
    (hS : a.S.eval 0 = 0) (hb : 0 < b) (hk : κ ≠ 0)
    (hn : (physicalField a b κ 0).totalDegree ≤ n) : 11*b ≤ n := by
  have hc : 0 < a.c := lt_trans (by norm_num) (two_lt_c ha)
  have hR := ha.2.2.1
  have hE := ha.2.2.2 0
  have hz : (axis 0 (physicalField a b κ 0)).coeff (11*b) ≠ 0 := by
    rw [physical_coeff hb κ hS]
    exact mul_ne_zero (pow_ne_zero 11 (neg_ne_zero.mpr (inv_ne_zero hk))) (by positivity)
  exact (le_natDegree_of_ne_zero hz).trans ((axis_degree _).trans hn)

/-- Restrict to the graph of a univariate polynomial. -/
def restrictQ (q : Polynomial ℝ) : Poly →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom C ![X, q]

@[simp] private lemma restrictQ_C (q : Polynomial ℝ) (r : ℝ) :
    restrictQ q (MvPolynomial.C r) = C r := by simp [restrictQ]

@[simp] private lemma restrictQ_X₀ (q : Polynomial ℝ) :
    restrictQ q (MvPolynomial.X 0) = X := by simp [restrictQ]

@[simp] private lemma restrictQ_X₁ (q : Polynomial ℝ) :
    restrictQ q (MvPolynomial.X 1) = q := by simp [restrictQ]

@[simp] private lemma restrictQ_horizontal (q p : Polynomial ℝ) :
    restrictQ q (horizontal p) = p := by
  simp only [horizontal, map_sum, map_mul, map_pow, restrictQ_C, restrictQ_X₀]
  exact p.as_sum_support_C_mul_X_pow.symm

private lemma restrictQ_sum (q : Polynomial ℝ) (p : Poly) :
    restrictQ q p = ∑ i ∈ p.support, C (p.coeff i) * X^(i 0) * q^(i 1) := by
  unfold restrictQ
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two, mul_assoc]

theorem graph_bound {b : ℕ} (hb : 0 < b) (p : Poly) :
    (restrictQ (X^b) p).natDegree ≤ b * p.totalDegree := by
  rw [restrictQ_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have h := MvPolynomial.le_totalDegree hi
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  rw [← pow_mul, mul_assoc, ← pow_add]
  apply (natDegree_C_mul_X_pow_le ..).trans
  calc
    i 0 + b * i 1 ≤ b * (i 0 + i 1) := by
      rw [mul_add]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hb) _
    _ ≤ b * p.totalDegree := Nat.mul_le_mul_left b h

theorem graph_compress (b : ℕ) (κ : ℝ) (p : Poly) :
    restrictQ (X^b) (compress b κ p) = restrictQ 0 p := by
  rw [restrictQ_sum 0, compress, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [vertical, map_mul, map_pow, map_sub, restrictQ_C, restrictQ_X₀, restrictQ_X₁,
    sub_self, zero_mul, ← pow_mul, mul_assoc (C (p.coeff i)), ← pow_add, Nat.mod_add_div]

private def travel (a : Data) : Polynomial ℝ :=
  C ((a.c-2)*a.ρ^2) * X^2 + C (a.ρ^3)

private def pulse (a : Data) : Polynomial ℝ :=
  C (a.μ^2) * a.W^2 + C (a.μ^4)

private def restTerm (a : Data) : Polynomial ℝ :=
  C ((2*a.R)^2+a.d^2) * (pulse a + C (a.ε*a.μ) * a.W^2 * X^2)

private def turnTerm (a : Data) : Polynomial ℝ :=
  C (a.ε * (a.d / (2*a.K))) * a.S * pulse a

private lemma graph_field (a : Data) (b : ℕ) (κ : ℝ) :
    restrictQ (X^b) (physicalField a b κ 0) =
      C (a.d^2 * a.ρ^2) * a.E^2 * travel a * (restTerm a - turnTerm a) := by
  change restrictQ (X^b) (compress b κ (cleared a).1) = _
  rw [graph_compress]
  simp only [cleared, denominator, D, zDen, lNum, lDen, jNum, jDen, bNum, bDen,
    map_mul, map_add, map_sub, map_pow, map_one, restrictQ_C, restrictQ_X₀, restrictQ_X₁,
    restrictQ_horizontal, mul_zero, zero_mul, zero_add, add_zero, one_mul, zero_pow two_ne_zero,
    travel, pulse, restTerm, turnTerm]
  ring

private lemma graph_degree (a : Data) (b : ℕ) (κ : ℝ) (hd : 0 < a.d) (hK : 1 < a.K)
    (he : a.ε ≠ 0) (hE : a.E ≠ 0) (hS : 2 < a.S.natDegree) :
    (restrictQ (X^b) (physicalField a b κ 0)).natDegree =
      2*a.E.natDegree + 2 + a.S.natDegree + 2*a.W.natDegree := by
  have hρ : 0 < a.ρ := pow_pos hd _
  have hμ : 0 < a.μ := pow_pos hd _
  have hc : 2 < a.c := (lt_div_iff₀ (sub_pos.mpr hK)).mpr (by linarith)
  have ht : (travel a).natDegree = 2 := by
    rw [travel, natDegree_add_C, natDegree_C_mul_X_pow _ _ (mul_pos (sub_pos.mpr hc)
      (pow_pos hρ _)).ne']
  have hp : (pulse a).natDegree = 2*a.W.natDegree := by
    rw [pulse, natDegree_add_C, natDegree_C_mul (by positivity), natDegree_pow]
  have hp0 : pulse a ≠ 0 := by
    have hpos : 0 < (pulse a).eval 0 := by
      simp only [pulse, eval_add, eval_mul, eval_pow, eval_C]
      positivity
    intro h
    simp [h] at hpos
  have hturn : (turnTerm a).natDegree = a.S.natDegree + 2*a.W.natDegree := by
    rw [turnTerm, mul_assoc, natDegree_C_mul (by positivity),
      natDegree_mul (ne_zero_of_natDegree_gt hS) hp0, hp]
  have hrest : (restTerm a).natDegree ≤ 2 + 2*a.W.natDegree := by
    unfold restTerm
    apply (natDegree_C_mul_le ..).trans
    apply (natDegree_add_le ..).trans
    apply max_le
    · omega
    rw [mul_assoc]
    apply (natDegree_C_mul_le ..).trans
    apply natDegree_mul_le.trans
    rw [natDegree_pow, natDegree_X_pow]
    omega
  have hsub : (restTerm a - turnTerm a).natDegree = a.S.natDegree + 2*a.W.natDegree := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by omega), hturn]
  have ht0 : travel a ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hsub0 : restTerm a - turnTerm a ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  rw [graph_field, mul_assoc, mul_assoc, natDegree_C_mul (by positivity),
    natDegree_mul (pow_ne_zero _ hE) (mul_ne_zero ht0 hsub0),
    natDegree_pow, natDegree_mul ht0 hsub0, ht, hsub]
  omega

theorem correction_exact {m : ℕ} (hm : 0 < m) {R T : ℝ} (hR : 0 < R) (hT : T ≠ 0)
    (α β : ℝ) (P : Polynomial ℝ) (hP : 0 < P.natDegree) :
    (Sextic.Scales.correction m P R T α β).natDegree = 2*P.natDegree+1 := by
  have hq : (Sextic.Scales.energyPoly m R T α β).natDegree = 2 := by
    rw [Sextic.Scales.energyPoly, mul_assoc, natDegree_C_mul (by positivity),
      natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C]
  have hcomp : (P.comp (Sextic.Scales.energyPoly m R T α β)).natDegree = P.natDegree*2 := by
    rw [natDegree_comp, hq]
  rw [Sextic.Scales.correction, mul_assoc, natDegree_C_mul (inv_ne_zero hT),
    natDegree_mul X_ne_zero (ne_zero_of_natDegree_gt (n := 0) (by omega)), natDegree_X, hcomp]
  omega

/-- Exact degree along the graph, also valid for constant or zero `W`. -/
theorem restricted_degree {m K : ℕ} (u : Scales m) (W P : Polynomial ℝ)
    {R T d ε : ℝ} (α β κ : ℝ) (b : ℕ) (hm : 0 < m) (hK : 1 < K) (hR : 0 < R)
    (hT : T ≠ 0) (hd : 0 < d) (he : ε ≠ 0) (hP : 0 < P.natDegree) :
    (restrictQ (X^b) (physicalField (u.fieldData W P R T α β d ε K) b κ 0)).natDegree =
      4*m + 2 + 2*W.natDegree + 2*P.natDegree + 1 := by
  let a := u.fieldData W P R T α β d ε K
  have hE : a.E.natDegree = 2*m := u.E_degree
  have hS : a.S.natDegree = 2*P.natDegree+1 := correction_exact hm hR hT α β P hP
  have hW : a.W = W := rfl
  change (restrictQ (X^b) (physicalField a b κ 0)).natDegree = _
  rw [graph_degree a b κ hd (Nat.one_lt_cast.mpr hK) he
    (ne_zero_of_natDegree_gt (n := 0) (by omega)) (by omega), hE, hS, hW]
  omega

end Sextic.Balance
