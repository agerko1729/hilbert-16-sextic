import Sextic.DegreeData

/-!
# Newton's recurrence and the far factor of the pencil

Adapted from the companion Iteration development, modules Trace and TraceDegree.
These identities involve the original field data and count roots with multiplicity.
-/

noncomputable section

namespace Sextic.TraceExtra

open Polynomial Sextic Sextic.Trace

private def H (r : Multiset ℂ) (i : ℕ) : ℂ :=
  if i ≤ r.card then (factors r).coeff (r.card-i) else 0

private def T (r : Multiset ℂ) (k i : ℕ) : ℂ :=
  if i < r.card then (momentPoly r k).coeff (r.card-1-i) else 0

private theorem T_zero (r : Multiset ℂ) (i : ℕ) :
    T r 0 i = (r.card-i : ℕ) * H r i := by
  by_cases h : i < r.card
  · unfold T H
    rw [if_pos h, if_pos h.le, momentPoly_zero, coeff_derivative,
      show r.card-1-i+1 = r.card-i by omega, mul_comm]
    rw [← Nat.cast_succ, show (r.card-1-i).succ = r.card-i by omega]
  · simp [T, h, show r.card-i = 0 by omega]

private theorem T_succ (r : Multiset ℂ) (k i : ℕ) :
    T r (k+1) i = T r k (i+1) - moment r k * H r (i+1) := by
  by_cases h : i < r.card
  · rw [T, if_pos h, momentPoly_succ, coeff_sub, coeff_C_mul, H, if_pos (by omega),
      show r.card-(i+1) = r.card-1-i by omega]
    by_cases hj : i+1 < r.card
    · rw [T, if_pos hj, show r.card-1-i = (r.card-1-(i+1))+1 by omega, coeff_X_mul]
    · rw [T, if_neg hj, show r.card-1-i = 0 by omega, coeff_X_mul_zero]
  · simp [T, H, h, show ¬i+1 < r.card by omega, show ¬i+1 ≤ r.card by omega]

private theorem T_formula (r : Multiset ℂ) (k i : ℕ) :
    T r k i = (r.card-(i+k) : ℕ) * H r (i+k) -
      ∑ j ∈ Finset.range k, moment r j * H r (i+k-j) := by
  induction k generalizing i with
  | zero => simpa using T_zero r i
  | succ k ih =>
    rw [T_succ, ih, Finset.sum_range_succ, show i+1+k = i+(k+1) by omega,
      show i+(k+1)-k = i+1 by omega, sub_sub]

private theorem newton (r : Multiset ℂ) (hr : 0 < r.card) (k : ℕ) :
    moment r k = (r.card-k : ℕ) * H r k -
      ∑ j ∈ Finset.range k, moment r j * H r (k-j) := by
  simpa [T, hr, momentPoly_coeff] using T_formula r k 0

theorem val_injective {P Q : Polynomial ℝ} (h : ∀ s, val P s = val Q s) : P = Q := by
  apply Polynomial.funext
  intro x
  apply Complex.ofReal_injective
  simpa only [Scales.val_ofReal] using h (x : ℂ)

/-- The reversed coefficients of a polynomial, divided by a common scale. -/
def revCoeff (B : Polynomial ℝ) (d : ℕ) (c : ℝ) (i : ℕ) : ℝ :=
  if i ≤ d then B.coeff (d-i) * c⁻¹ else 0

private theorem H_pencil {N E : Polynomial ℝ} (hd : E.natDegree < N.natDegree)
    (s : ℂ) (i : ℕ) :
    H (pencil N E s).roots i =
      (revCoeff N N.natDegree N.leadingCoeff i : ℂ) -
        s * (revCoeff E N.natDegree N.leadingCoeff i : ℂ) := by
  have hcard := (splits_iff_card_roots.mp (IsAlgClosed.splits (pencil N E s))).trans
    (pencil_degree hd s)
  have hn : N ≠ 0 := by intro h; simp [h] at hd
  have hl : (N.leadingCoeff : ℂ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hn
  simp only [H, hcard, revCoeff]
  by_cases hi : i ≤ N.natDegree
  · have hf := eq_prod_roots_of_splits_id (IsAlgClosed.splits (pencil N E s))
    have hfc := congrArg (fun p : Polynomial ℂ => p.coeff (N.natDegree-i)) hf
    dsimp only [] at hfc
    rw [coeff_C_mul, pencil_lead hd, pencil_coeff] at hfc
    simp only [if_pos hi, Complex.ofReal_mul, Complex.ofReal_inv, factors]
    rw [← mul_assoc, ← sub_mul, hfc, mul_right_comm, mul_inv_cancel₀ hl, one_mul]
  · simp [hi]

/-- Newton's recurrence over the real polynomial ring in the energy. -/
theorem pencil_newton {N E : Polynomial ℝ} (hd : E.natDegree < N.natDegree)
    (M : ℕ → Polynomial ℝ) (hM : ∀ k s, val (M k) s = moment (pencil N E s).roots k)
    (k : ℕ) :
    let A := revCoeff N N.natDegree N.leadingCoeff
    let B := revCoeff E N.natDegree N.leadingCoeff
    M k = C ((N.natDegree-k : ℕ) : ℝ) * (C (A k) - X * C (B k)) -
      ∑ j ∈ Finset.range k, M j * (C (A (k-j)) - X * C (B (k-j))) := by
  dsimp only
  apply val_injective
  intro s
  have hcard := (splits_iff_card_roots.mp (IsAlgClosed.splits (pencil N E s))).trans
    (pencil_degree hd s)
  have hn := newton (pencil N E s).roots (by omega) k
  simp only [H_pencil hd, hcard] at hn
  simp only [val] at hM ⊢
  simpa only [eval₂_mul, eval₂_sub, eval₂_C, eval₂_X, eval₂_finset_sum, hM,
    Complex.ofRealHom_eq_coe, Complex.ofReal_natCast] using hn

section Top

variable {d m : ℕ} {A B : ℕ → ℝ} {M : ℕ → Polynomial ℝ}
  (hM : ∀ k, M k = C ((d-k : ℕ) : ℝ) * (C (A k) - X * C (B k)) -
    ∑ j ∈ Finset.range k, M j * (C (A (k-j)) - X * C (B (k-j))))
  (hw : ∀ k, m*(M k).natDegree ≤ k)

include hw in
theorem vanishes {k p : ℕ} (h : k < m*p) : (M k).coeff p = 0 :=
  coeff_eq_zero_of_natDegree_lt (Nat.lt_of_mul_lt_mul_left ((hw k).trans_lt h))

include hM in
theorem coeff_succ (k p : ℕ) :
    (M k).coeff (p+1) = -(if p = 0 then (d-k : ℕ) * B k else 0) -
      (∑ j ∈ Finset.range k, (M j).coeff (p+1) * A (k-j)) +
      ∑ j ∈ Finset.range k, (M j).coeff p * B (k-j) := by
  have mulLin (Q : Polynomial ℝ) (a b : ℝ) :
      (Q * (C a - X * C b)).coeff (p+1) = Q.coeff (p+1)*a - Q.coeff p*b := by
    rw [mul_sub, coeff_sub, coeff_mul_C, ← mul_assoc, coeff_mul_C, coeff_mul_X]
  rw [hM k, coeff_sub, finset_sum_coeff]
  simp only [mulLin, Finset.sum_sub_distrib, coeff_C, Nat.succ_ne_zero, if_false,
    zero_mul, zero_sub]
  split_ifs <;> ring

end Top

variable {m : ℕ} (u : Scales m)

private theorem pole_monic (i : Fin m) : (u.poleFactor i).Monic :=
  monic_X_pow_add_C _ (by decide)

theorem E_monic : u.E.Monic :=
  monic_prod_of_monic _ _ (fun i _ => pole_monic u i)

def far : Polynomial ℝ := ∏ i, (X-C (u.L i))

theorem far_monic : (far u).Monic := monic_prod_X_sub_C _ _

theorem far_degree : (far u).natDegree = m := by simp [far]

def scale : ℝ := ∏ i, -(u.L i)⁻¹

private theorem far_scaled (hL : ∀ i, u.L i ≠ 0) :
    ∏ i, u.farFactor i = C (scale u) * far u := by
  unfold scale far
  rw [map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Scales.farFactor, map_neg, mul_sub, neg_mul, neg_mul, ← map_mul,
    inv_mul_cancel₀ (hL i), map_one]
  ring

def near : Polynomial ℝ := (∑ i, u.poleNum i * u.rest i) - u.E

theorem near_degree (hm : 0 < m) : (near u).natDegree ≤ 2*m := by
  unfold near
  apply (natDegree_sub_le _ _).trans
  refine max_le ?_ u.E_degree.le
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have h : (u.rest i).natDegree = (m-1)*2 := by
    unfold Scales.rest
    rw [natDegree_prod _ _ (fun j _ => (pole_monic u j).ne_zero)]
    simp
  have h' := u.degree_poleNum i
  apply natDegree_mul_le.trans
  omega

theorem N_split (hL : ∀ i, u.L i ≠ 0) :
    u.N = near u + C (scale u) * (far u * u.E) := by
  unfold Scales.N near
  rw [far_scaled u hL]
  ring

private theorem farE_degree : (far u * u.E).natDegree = 3*m := by
  rw [natDegree_mul (far_monic u).ne_zero (E_monic u).ne_zero, far_degree, u.E_degree]
  omega

theorem N_lead (hm : 0 < m) (hL : ∀ i, u.L i ≠ 0) :
    u.N.leadingCoeff = ∏ i, -(u.L i)⁻¹ := by
  have h := near_degree u hm
  rw [← coeff_natDegree, u.N_degree hm hL, N_split u hL, coeff_add,
    coeff_eq_zero_of_natDegree_lt (by omega), coeff_C_mul, ← farE_degree u,
    ((far_monic u).mul (E_monic u)).coeff_natDegree, mul_one, zero_add]
  rfl

theorem U_split (hm : 0 < m) (hL : ∀ i, u.L i ≠ 0) :
    u.U = (near u).derivative * u.E - near u * u.E.derivative +
      C u.N.leadingCoeff * (far u).derivative * u.E^2 := by
  rw [N_lead u hm hL, Scales.U, N_split u hL, derivative_add, derivative_mul,
    derivative_mul, derivative_C]
  unfold scale
  ring

theorem lead_ne (hm : 0 < m) (hL : ∀ i, u.L i ≠ 0) : u.N.leadingCoeff ≠ 0 :=
  leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt
    (show 0 < u.N.natDegree by rw [u.N_degree hm hL]; omega))

theorem completeTrace_unique {k : ℕ} {P Q : Polynomial ℝ}
    (hP : u.CompleteTrace k P) (hQ : u.CompleteTrace k Q) : P = Q :=
  val_injective fun s => (hP s).trans (hQ s).symm

end Sextic.TraceExtra
