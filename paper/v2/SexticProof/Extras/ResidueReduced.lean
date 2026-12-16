import Extras.ResidueDegree
import Mathlib.FieldTheory.Separable

/-! The reduced numerator and denominator of the auxiliary rational
function f(t) = g'(t)t^(K+1). -/

noncomputable section
namespace Sextic.Residue
open Polynomial

variable {m : ℕ} (u : Scales m)

private lemma derivative_top (p : Polynomial ℝ) {d : ℕ} (h : p.natDegree = d)
    (hd : 0 < d) : p.derivative.coeff (d-1) = p.leadingCoeff * d := by
  rw [coeff_derivative, Nat.sub_add_cancel hd, Nat.cast_sub hd, Nat.cast_one,
    sub_add_cancel, ← h, coeff_natDegree]

theorem U_exact (hm : 0 < m) (hl : ∀ i, u.L i ≠ 0) : u.U.natDegree = 5*m-1 := by
  have hN := u.N_degree hm hl
  have hE := u.E_degree
  have hn := natDegree_derivative_le u.N
  have he := natDegree_derivative_le u.E
  rw [hN] at hn
  rw [hE] at he
  have h₁ := coeff_mul_add_eq_of_natDegree_le hn hE.le
  have h₂ := coeff_mul_add_eq_of_natDegree_le hN.le he
  rw [show 3*m-1+2*m = 5*m-1 by omega, derivative_top u.N hN (by omega)] at h₁
  rw [show 3*m+(2*m-1) = 5*m-1 by omega, derivative_top u.E hE (by omega)] at h₂
  have hp : u.U.coeff (5*m-1) = u.N.leadingCoeff * u.E.leadingCoeff * m := by
    rw [Scales.U, coeff_sub, h₁, h₂, show u.N.coeff (3*m) = u.N.leadingCoeff by
      rw [← hN, coeff_natDegree], show u.E.coeff (2*m) = u.E.leadingCoeff by
      rw [← hE, coeff_natDegree]]
    push_cast
    ring
  have hnn : u.N ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hen : u.E ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  refine le_antisymm (u.U_degree hm hl) (le_natDegree_of_ne_zero ?_)
  rw [hp]
  exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hnn)
    (leadingCoeff_ne_zero.mpr hen)) (Nat.cast_ne_zero.mpr hm.ne')

theorem denominator_separable (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2) :
    u.E.Separable := by
  apply separable_prod'
  · exact fun i _ j _ h => u.coprime_poleFactor (hd.ne h)
  · intro i _
    simpa [Scales.poleFactor] using
      separable_X_pow_sub_C (n := 2) (-(u.p2 i)) (by norm_num) (neg_ne_zero.mpr (hp i).ne')

private lemma X_coprime (hp : ∀ i, 0 < u.p2 i) : IsCoprime X u.E := by
  apply IsCoprime.prod_right
  intro i _
  let A := C (u.p2 i)⁻¹
  have h : A * C (u.p2 i) = 1 := by rw [show A = _ from rfl, ← map_mul, inv_mul_cancel₀ (hp i).ne', map_one]
  refine ⟨-A*X, A, ?_⟩
  unfold Scales.poleFactor
  linear_combination h

/-- These are reduced polynomials over ℝ, hence also after extension to ℂ. -/
theorem measure_reduced (K : ℕ) (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2) :
    IsCoprime (u.U * X^(K+1)) (u.E^2) := by
  have hsep : IsCoprime u.E u.E.derivative := denominator_separable u hp hd
  obtain ⟨a,b,h⟩ := (u.coprime hp hd).mul_left hsep.symm
  have hU : IsCoprime u.U u.E := by
    refine ⟨-a,b+a*u.N.derivative,?_⟩
    unfold Scales.U
    linear_combination h
  exact (hU.mul_left (X_coprime u hp).pow_left).pow_right

/-- The numerator has degree K+5m, the denominator 4m. Their difference
is K+m, the pole order at infinity. -/
theorem measure_degrees (K : ℕ) (hm : 0 < m) (hl : ∀ i, u.L i ≠ 0) :
    (u.U * X^(K+1)).natDegree = K+5*m ∧ (u.E^2).natDegree = 4*m := by
  have hu := U_exact u hm hl
  have hn : u.U ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  rw [natDegree_mul hn (pow_ne_zero _ X_ne_zero), hu, natDegree_X_pow, natDegree_pow, u.E_degree]
  omega

end Sextic.Residue
