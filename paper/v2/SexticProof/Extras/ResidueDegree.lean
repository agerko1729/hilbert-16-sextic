import Extras.ResidueRectangle
import Sextic.DegreeData

/-! Clearing the two rational equations gives bidegree at most
(3m,3m) and (K+5m,K+5m), respectively. -/

noncomputable section
namespace Sextic.Residue
open MvPolynomial
open Trace (val)

def place (p : Polynomial ℝ) (i : Fin 2) : Equation :=
  ∑ j ∈ p.support, C (p.coeff j : ℂ) * X i ^ j

theorem eval_place (p : Polynomial ℝ) (i : Fin 2) (z : Pair) :
    eval (xy z) (place p i) = val p (xy z i) := by
  simp [place, val, Polynomial.eval₂_eq_sum, Polynomial.sum]

lemma degree_place (p : Polynomial ℝ) (i k : Fin 2) :
    (place p i).degreeOf k ≤ if k = i then p.natDegree else 0 := by
  apply (degreeOf_sum_le ..).trans
  refine Finset.sup_le fun j hj => ?_
  apply (degreeOf_C_mul_le _ k _).trans
  apply (degreeOf_pow_le ..).trans
  rw [degreeOf_X]
  split_ifs
  · simpa only [mul_one] using Polynomial.le_natDegree_of_mem_supp j hj
  · simp

def tensor (p q : Polynomial ℝ) : Equation := place p 0 * place q 1

theorem eval_tensor (p q : Polynomial ℝ) (z : Pair) :
    eval (xy z) (tensor p q) = val p z.1 * val q z.2 := by
  rw [tensor, map_mul, eval_place, eval_place]
  rfl

theorem tensor_degree {p q : Polynomial ℝ} {d : ℕ} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) : Bidegree (tensor p q) d := by
  intro k
  apply (degreeOf_mul_le ..).trans
  apply (add_le_add (degree_place p 0 k) (degree_place q 1 k)).trans
  fin_cases k
  · simpa using hp
  · simpa using hq

variable {m : ℕ} (u : Scales m)

/-- The numerator of g(w) − g(v). -/
def energy : Equation := tensor u.N u.E - tensor u.E u.N

/-- The numerator of f(w) + f(v), where f(t) = g'(t)t^(K+1). -/
def moving (K : ℕ) : Equation :=
  let p := u.U * Polynomial.X^(K+1)
  tensor p (u.E^2) + tensor (u.E^2) p

theorem energy_degree (hm : 0 < m) (hl : ∀ i, u.L i ≠ 0) : Bidegree (energy u) (3*m) := by
  have hn := (u.N_degree hm hl).le
  have he : u.E.natDegree ≤ 3*m := by rw [u.E_degree]; omega
  exact fun i => (degreeOf_sub_le ..).trans (max_le (tensor_degree hn he i) (tensor_degree he hn i))

theorem moving_degree (K : ℕ) (hm : 0 < m) (hl : ∀ i, u.L i ≠ 0) :
    Bidegree (moving u K) (K+5*m) := by
  have hp : (u.U * Polynomial.X^(K+1)).natDegree ≤ K+5*m := by
    apply Polynomial.natDegree_mul_le.trans
    have := u.U_degree hm hl
    rw [Polynomial.natDegree_X_pow]
    omega
  have he : (u.E^2).natDegree ≤ K+5*m := by
    rw [Polynomial.natDegree_pow, u.E_degree]
    omega
  exact fun i => (degreeOf_add_le ..).trans (max_le (tensor_degree hp he i) (tensor_degree he hp i))

theorem eval_energy {w v : ℂ} (hw : val u.E w ≠ 0) (hv : val u.E v ≠ 0) :
    eval (xy (w,v)) (energy u) = (val u.E w * val u.E v) * (u.g w - u.g v) := by
  rw [energy, map_sub, eval_tensor, eval_tensor, u.g_eq_div hw, u.g_eq_div hv]
  field_simp

theorem eval_moving (K : ℕ) {w v : ℂ} (hw : val u.E w ≠ 0) (hv : val u.E v ≠ 0) :
    eval (xy (w,v)) (moving u K) =
      (val u.E w * val u.E v)^2 * (u.measure K w + u.measure K v) := by
  simp only [moving, map_add, eval_tensor, Scales.measure, val, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X]
  dsimp only [val] at hw hv
  field_simp
  ring

end Sextic.Residue
