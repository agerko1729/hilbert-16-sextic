import Sextic.Degree
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.Cofinite

/-!
# Counting distinct common zeros by interpolation

An invertible coefficient matrix spans all polynomials supported on the
index set. If at most L columns can be nonzero at the points in question
and the index set contains all monomials of total degree at most L, then
there are at most L distinct points.
-/

noncomputable section
open MvPolynomial Filter
namespace Sextic.Interpolation

abbrev PlanePoly (𝕜 : Type*) [Field 𝕜] := MvPolynomial (Fin 2) 𝕜

variable {𝕜 J : Type*} [Field 𝕜]

def matrix (ix : J → Degree.Exponent) (c : J → PlanePoly 𝕜) : Matrix J J 𝕜 :=
  fun i j => coeff (ix i) (c j)

theorem separate {L : ℕ} (x : Fin (L+1) → Fin 2 → 𝕜) (hx : Function.Injective x)
    (i : Fin (L+1)) :
    ∃ p : PlanePoly 𝕜, p.totalDegree ≤ L ∧ eval (x i) p ≠ 0 ∧ ∀ j ≠ i, eval (x j) p = 0 := by
  classical
  let q := fun j => if x i 0 ≠ x j 0 then (0:Fin 2) else 1
  have hq (j) (h : j ≠ i) : x i (q j) ≠ x j (q j) := by
    unfold q
    split_ifs with hh
    · exact hh
    intro he
    apply h
    apply hx
    funext k
    fin_cases k
    · exact (not_ne_iff.mp hh).symm
    · exact he.symm
  let f (j : Fin (L+1)) : PlanePoly 𝕜 := X (q j) - C (x j (q j))
  let s := Finset.univ.erase i
  have hd (j) : (f j).totalDegree ≤ 1 := by
    apply (totalDegree_sub _ _).trans
    simp
  have hs : s.card = L := by simp [s]
  refine ⟨∏ j ∈ s, f j, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ j ∈ s, (f j).totalDegree := totalDegree_finset_prod _ _
      _ ≤ ∑ _j ∈ s, 1 := Finset.sum_le_sum fun j _ => hd j
      _ = L := by simp [hs]
  · rw [map_prod,Finset.prod_ne_zero_iff]
    intro j hj
    simpa [f, sub_ne_zero] using hq j (Finset.mem_erase.mp hj).1
  · intro j hj
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩) (by simp [f])

variable [Fintype J] [DecidableEq J]

theorem bound (L : ℕ) (ix : J → Degree.Exponent) (c : J → PlanePoly 𝕜) (s : Finset J)
    (hs : s.card ≤ L) (hix : ∀ e : Degree.Exponent, e 0 + e 1 ≤ L → e ∈ Set.range ix)
    (hc : ∀ j e, e ∈ (c j).support → e ∈ Set.range ix)
    (hd : (matrix ix c).det ≠ 0) (x : Fin (L+1) → Fin 2 → 𝕜) (hx : Function.Injective x) :
    ¬ (∀ k j, j ∉ s → eval (x k) (c j) = 0) := by
  classical
  have decompose (p : PlanePoly 𝕜) (hp : p.totalDegree ≤ L) :
      ∃ a : J → 𝕜, p = ∑ j, C (a j) * c j := by
    obtain ⟨a,ha⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
      (fun i => coeff (ix i) p)
    refine ⟨a,?_⟩
    ext e
    rw [coeff_sum]
    simp only [coeff_C_mul]
    by_cases hi : e ∈ Set.range ix
    · obtain ⟨i,rfl⟩ := hi
      simpa only [Matrix.mulVec,dotProduct,matrix,mul_comm] using (congrFun ha i).symm
    · have h₁ : coeff e p = 0 := by
        by_contra hn
        apply hi
        apply hix
        have := (le_totalDegree (mem_support_iff.mpr hn)).trans hp
        rwa [Finsupp.sum_fintype e _ (fun _ => rfl),Fin.sum_univ_two] at this
      have h₂ (j) : coeff e (c j) = 0 := by
        by_contra hn
        exact hi (hc j e (mem_support_iff.mpr hn))
      simp only [h₁, h₂, mul_zero, Finset.sum_const_zero]
  intro hz
  let A : Matrix (↑s) (Fin (L+1)) 𝕜 := fun j i => eval (x i) (c j.val)
  have hi : Function.Injective A.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have he (j) : ∑ i, eval (x i) (c j) * v i = 0 := by
      by_cases hj : j ∈ s
      · exact congrFun hv ⟨j,hj⟩
      · simp only [hz _ j hj,zero_mul,Finset.sum_const_zero]
    have hsum (p : PlanePoly 𝕜) (hp : p.totalDegree ≤ L) :
        ∑ i, eval (x i) p * v i = 0 := by
      obtain ⟨a,rfl⟩ := decompose p hp
      simp only [map_sum,map_mul,eval_C,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,he,mul_zero,Finset.sum_const_zero]
    funext i
    obtain ⟨p,hp,h₁,h₂⟩ := separate x hx i
    have h := hsum p hp
    rw [Finset.sum_eq_single i] at h
    · exact (mul_eq_zero.mp h).resolve_left h₁
    · intro j _ hj; rw [h₂ j hj, zero_mul]
    · simp
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] at hr
  omega

theorem det_eventually (A : 𝕜 → Matrix J J 𝕜)
    (hA : ∀ i j, ∃ p : Polynomial 𝕜, ∀ t, p.eval t = A t i j) {a : 𝕜}
    (ha : (A a).det ≠ 0) : ∀ᶠ t in cofinite, (A t).det ≠ 0 := by
  classical
  choose p hp using hA
  let M : Matrix J J (Polynomial 𝕜) := p
  have he (t : 𝕜) : M.det.eval t = (A t).det := by
    change Polynomial.evalRingHom t M.det = _
    rw [RingHom.map_det]
    exact congrArg Matrix.det (funext fun i => funext fun j => hp i j t)
  have hn : M.det ≠ 0 := by
    intro h
    rw [← he a, h, Polynomial.eval_zero] at ha
    exact ha rfl
  rw [Filter.eventually_cofinite]
  simpa only [not_not,← he, Polynomial.IsRoot] using Polynomial.finite_setOf_isRoot hn

theorem encard_bound {α : Type*} (Z : Set α) (L : ℕ)
    (h : ∀ x : Fin (L+1) → α, Function.Injective x → ¬ ∀ i, x i ∈ Z) :
    Z.encard ≤ (L : ℕ∞) := by
  classical
  by_contra! he
  have hl : (↑(L+1) : ℕ∞) ≤ Z.encard := by
    rw [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (by simp)]
    exact he
  obtain ⟨t,ht,ht'⟩ := Set.exists_subset_encard_eq hl
  letI := (Set.finite_of_encard_eq_coe ht').fintype
  have hc : Fintype.card t = L+1 := by
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at ht'
    exact_mod_cast ht'
  let e := Fintype.equivFinOfCardEq hc
  exact h (Subtype.val ∘ e.symm) (Subtype.val_injective.comp e.symm.injective)
    (fun i => ht (e.symm i).property)

end Sextic.Interpolation
