import Sextic.Degree
import Sextic.Asymptotics

/-!
# Numerical and growth comparisons in Section 8
-/
noncomputable section
namespace Sextic
open Degree MvPolynomial

/-- The degree cost of the shear for arbitrary horizontal and vertical
degrees, independent of how the field was constructed. -/
theorem Balance.lift_cost (p : Poly) (b : ℕ) (hb : 0 < b) (κ : ℝ) :
    (compress b κ p).totalDegree ≤ b-1 + p.degreeOf 0 / b + b*p.degreeOf 1 := by
  apply totalDegree_finsetSum_le
  intro i hi
  have hl : i 0 / b ≤ p.degreeOf 0 / b := Nat.div_le_div_right (monomial_le_degreeOf 0 hi)
  have hr : i 0 % b < b := Nat.mod_lt _ hb
  have hv : (Degree.vertical b κ ^ (i 1)).totalDegree ≤ b*p.degreeOf 1 :=
    (totalDegree_pow ..).trans ((Nat.mul_le_mul (monomial_le_degreeOf 1 hi)
      (vertical_degree hb κ)).trans_eq (Nat.mul_comm ..))
  have he (a c : Poly) := totalDegree_mul a c
  refine (he _ _).trans ((add_le_add (he _ _) hv).trans ?_)
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (he _ _) _) _) ?_
  rw [totalDegree_C,totalDegree_X_pow,totalDegree_X_pow]
  omega

theorem Balance.coefficient_ratio :
    (129.31:ℝ) < 29^6/(16*66^3) ∧ (29:ℝ)^6/(16*66^3) < 129.32 := by norm_num

theorem Residue.comparison_growth (b : ℕ) (hb : 2 ≤ b) :
    6*b^6 ≤ 6*b^2*(b^4+1+5*b^2) ∧ 6*b^2*(b^4+1+5*b^2) ≤ 18*b^6 := by
  have he : 4 ≤ b^2 := by nlinarith
  have hf : b^4+1+5*b^2 ≤ 3*b^4 := by nlinarith
  constructor
  · calc
      _ = 6*b^2*b^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · exact (Nat.mul_le_mul_left _ hf).trans_eq (by ring)

/-- The two bounds on equilibria have the same quadratic order. -/
theorem equilibrium_growth {n : ℕ} (hn : 58 ≤ n) :
    let b := sizeAt n
    2*n^2 < 58^2*(3*b^2-3) ∧ n*(27*b-1) < n^2 := by
  intro b
  have hb : 2 ≤ b := (size_valid n hn).1
  have h : 29*b ≤ n ∧ n < 29*b+58 := size_bounds n
  have hs : n < 58*b := by omega
  have h₂ : 4 ≤ b^2 := by nlinarith
  constructor
  · have hr : 2*b^2 ≤ 3*b^2-3 := by omega
    calc
      _ < 2*(58*b)^2 := by gcongr
      _ = 58^2*(2*b^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hr
  · rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

end Sextic
