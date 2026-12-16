import Extras.ResidueReduced
import Extras.TraceNewton
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Degrees of the two rational maps

The finite poles of g are simple, nonzero and survive as double
poles in the weighted derivative. We compute the degrees after
normalization of both fractions over the complex numbers.
-/

noncomputable section
namespace Sextic.RationalDegree
open Polynomial
variable {m : ℕ} (u : Scales m)

/-- Fraction in the complex rational function field. -/
def fraction (p q : Polynomial ℝ) : RatFunc ℂ :=
  algebraMap _ _ (p.map Complex.ofRealHom) / algebraMap _ _ (q.map Complex.ofRealHom)

/-- Degree of a rational map of the projective line. -/
def mapDegree (f : RatFunc ℂ) : ℕ := max f.num.natDegree f.denom.natDegree

theorem reduced {p q : Polynomial ℝ} (hc : IsCoprime p q) (hm : q.Monic) :
    (fraction p q).num = p.map Complex.ofRealHom ∧
    (fraction p q).denom = q.map Complex.ofRealHom := by
  let x := fraction p q
  let P := p.map Complex.ofRealHom
  let Q := q.map Complex.ofRealHom
  have hc' : IsCoprime P Q := hc.map (mapRingHom Complex.ofRealHom)
  have hQ : Q.Monic := hm.map Complex.ofRealHom
  have he : x.num * Q = P * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hQ.ne_zero).mpr rfl
  have ha : Q ∣ x.denom := hc'.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left Q x.num)
  have hb : x.denom ∣ Q := RatFunc.denom_div_dvd P Q
  have hd := eq_of_monic_of_associated x.monic_denom hQ (associated_of_dvd_dvd hb ha)
  rw [hd] at he
  exact ⟨mul_right_cancel₀ hQ.ne_zero he,hd⟩

theorem g_degree (hm : 0 < m) (hl : ∀ i, u.L i ≠ 0)
    (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2) :
    mapDegree (fraction u.N u.E) = 3*m := by
  obtain ⟨hn,he⟩ := reduced (u.coprime hp hd) (TraceExtra.E_monic u)
  rw [mapDegree,hn,he,natDegree_map,natDegree_map,u.N_degree hm hl,u.E_degree,max_eq_left (by omega)]

theorem f_degree (hm : 0 < m) (hl : ∀ i, u.L i ≠ 0)
    (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2) (K : ℕ) :
    mapDegree (fraction (u.U * X^(K+1)) (u.E^2)) = K+5*m := by
  obtain ⟨hn,he⟩ := reduced (Residue.measure_reduced u K hp hd) ((TraceExtra.E_monic u).pow 2)
  obtain ⟨hN,hE⟩ := Residue.measure_degrees u K hm hl
  rw [mapDegree,hn,he,natDegree_map,natDegree_map,hN,hE,max_eq_left (by omega)]

theorem evaluation (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2) (K : ℕ)
    {t : ℂ} (ht : Trace.val u.E t ≠ 0) :
    RatFunc.eval (RingHom.id ℂ) t (fraction u.N u.E) = u.g t ∧
    RatFunc.eval (RingHom.id ℂ) t (fraction (u.U * X^(K+1)) (u.E^2)) =
      deriv u.g t * t^(K+1) := by
  obtain ⟨h₁,h₂⟩ := reduced (u.coprime hp hd) (TraceExtra.E_monic u)
  obtain ⟨h₃,h₄⟩ := reduced (Residue.measure_reduced u K hp hd) ((TraceExtra.E_monic u).pow 2)
  rw [u.g_eq_div ht,← u.measure_eq K ht]
  simp only [RatFunc.eval,h₁,h₂,h₃,h₄,eval₂_map,RingHom.id_comp,Trace.val,Scales.measure,
    eval₂_mul,eval₂_pow,eval₂_X,true_and]
  ring

end Sextic.RationalDegree

namespace Sextic.Residue
open MvPolynomial

private def exps (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

@[simp] private theorem exps_left (i j : ℕ) : exps i j 0 = i := by simp [exps]
@[simp] private theorem exps_right (i j : ℕ) : exps i j 1 = j := by simp [exps]

private theorem tensor_bounds (p q : Polynomial ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    (tensor p q).degreeOf 0 = p.natDegree ∧ (tensor p q).degreeOf 1 = q.natDegree := by
  classical
  have ht : coeff (exps p.natDegree q.natDegree) (tensor p q) =
      (p.leadingCoeff : ℂ) * (q.leadingCoeff : ℂ) := by
    simp only [tensor,place,Finset.sum_mul,Finset.mul_sum,coeff_sum,
      C_mul_X_pow_eq_monomial,monomial_mul,coeff_monomial]
    have he (i j : ℕ) :
        Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j = exps p.natDegree q.natDegree ↔
          i = p.natDegree ∧ j = q.natDegree := by
      change exps i j = _ ↔ _
      refine ⟨fun h => ⟨?_,?_⟩, fun ⟨hi,hj⟩ => by rw [hi,hj]⟩
      · simpa only [exps_left] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      · simpa only [exps_right] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp [he,ite_and,hp,hq]
  have h : exps p.natDegree q.natDegree ∈ (tensor p q).support := by
    rw [mem_support_iff,ht]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp))
      (Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq))
  have hu (k : Fin 2) := (degreeOf_mul_le k (place p 0) (place q 1)).trans
    (add_le_add (degree_place p 0 k) (degree_place q 1 k))
  exact ⟨le_antisymm (by simpa [tensor] using hu 0) (by simpa using monomial_le_degreeOf 0 h),
    le_antisymm (by simpa [tensor] using hu 1) (by simpa using monomial_le_degreeOf 1 h)⟩

variable {m : ℕ} (u : Scales m)

theorem energy_exact (hm : 0 < m) (hl : ∀ i, u.L i ≠ 0) (i : Fin 2) :
    (energy u).degreeOf i = 3*m := by
  have hn := u.N_degree hm hl
  have he := u.E_degree
  have hp : u.N ≠ 0 := by intro h; rw [h,Polynomial.natDegree_zero] at hn; omega
  have hq := (TraceExtra.E_monic u).ne_zero
  have h₁ := tensor_bounds u.N u.E hp hq
  have h₂ := tensor_bounds u.E u.N hq hp
  apply le_antisymm (energy_degree u hm hl i)
  fin_cases i
  · have h := degreeOf_add_le 0 (energy u) (tensor u.E u.N)
    rw [show energy u + tensor u.E u.N = tensor u.N u.E from sub_add_cancel _ _,h₁.1,h₂.1] at h
    change 3*m ≤ (energy u).degreeOf 0
    omega
  · have h := degreeOf_sub_le 1 (tensor u.N u.E) (energy u)
    rw [show tensor u.N u.E - energy u = tensor u.E u.N by unfold energy; ring,h₂.2,h₁.2] at h
    change 3*m ≤ (energy u).degreeOf 1
    omega

theorem moving_exact (hm : 0 < m) (hl : ∀ i, u.L i ≠ 0) (K : ℕ) (i : Fin 2) :
    (moving u K).degreeOf i = K+5*m := by
  let p := u.U * Polynomial.X^(K+1)
  let q := u.E^2
  have h : p.natDegree = K+5*m ∧ q.natDegree = 4*m := measure_degrees u K hm hl
  have hp : p ≠ 0 := by intro hh; rw [hh,Polynomial.natDegree_zero] at h; omega
  have hq : q ≠ 0 := pow_ne_zero _ (TraceExtra.E_monic u).ne_zero
  have h₁ := tensor_bounds p q hp hq
  have h₂ := tensor_bounds q p hq hp
  apply le_antisymm (moving_degree u K hm hl i)
  fin_cases i
  · have hb := degreeOf_sub_le 0 (moving u K) (tensor q p)
    rw [show moving u K - tensor q p = tensor p q from add_sub_cancel_right _ _,h₁.1,h₂.1] at hb
    change K+5*m ≤ (moving u K).degreeOf 0
    omega
  · have hb := degreeOf_sub_le 1 (moving u K) (tensor p q)
    rw [show moving u K - tensor p q = tensor q p from add_sub_cancel_left _ _,h₂.2,h₁.2] at hb
    change K+5*m ≤ (moving u K).degreeOf 1
    omega

end Sextic.Residue
