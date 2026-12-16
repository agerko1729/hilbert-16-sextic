import Extras.ResidueRectangle
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! Dividing out the common polynomial factors in the affine plane.
Coordinate degrees add under multiplication of nonzero polynomials. -/

noncomputable section
namespace Sextic.Residue
open MvPolynomial

private theorem degree_mul_zero {F G : Equation} (hf : F ≠ 0) (hg : G ≠ 0) :
    (F*G).degreeOf 0 = F.degreeOf 0 + G.degreeOf 0 := by
  let T := finSuccEquiv ℂ 1
  have h (Q : Equation) : (T Q).natDegree = Q.degreeOf 0 := natDegree_finSuccEquiv Q
  have hf' : T F ≠ 0 := (map_ne_zero_iff T T.injective).mpr hf
  have hg' : T G ≠ 0 := (map_ne_zero_iff T T.injective).mpr hg
  rw [← h, ← h, ← h, map_mul, Polynomial.natDegree_mul hf' hg']

theorem degree_mul (i : Fin 2) {F G : Equation} (hf : F ≠ 0) (hg : G ≠ 0) :
    (F*G).degreeOf i = F.degreeOf i + G.degreeOf i := by
  let e := Equiv.swap i 0
  let T := renameEquiv ℂ e
  have h (Q : Equation) : (T Q).degreeOf 0 = Q.degreeOf i := by
    simpa only [e, T, renameEquiv_apply, Equiv.swap_apply_left] using
      degreeOf_rename_of_injective (p := Q) e.injective i
  have hf' : T F ≠ 0 := (map_ne_zero_iff T T.injective).mpr hf
  have hg' : T G ≠ 0 := (map_ne_zero_iff T T.injective).mpr hg
  rw [← h, ← h, ← h, map_mul, degree_mul_zero hf' hg']

/-- Common zeros away from every common polynomial factor. -/
def OffCommon (F G : Equation) (p : Pair) : Prop :=
  system F G p = 0 ∧ ∀ H : Equation, H ∣ F → H ∣ G → eval (xy p) H ≠ 0

theorem remove_common {F G : Equation} {d e : ℕ} (hf : Bidegree F d) (hg : Bidegree G e) :
    ∃ A B : Equation, A ≠ 0 ∧ B ≠ 0 ∧ IsRelPrime A B ∧ Bidegree A d ∧ Bidegree B e ∧
      ∀ p, OffCommon F G p → system A B p = 0 := by
  by_cases hne : ∃ p, OffCommon F G p
  swap
  · have hone (k : ℕ) : Bidegree 1 k := by
      intro i
      rw [← map_one (C : ℂ →+* Equation), degreeOf_C]
      exact Nat.zero_le _
    exact ⟨1,1,one_ne_zero,one_ne_zero,isRelPrime_one_left,hone _,hone _,
      fun p hp => False.elim (hne ⟨p,hp⟩)⟩
  obtain ⟨p,hz,hn⟩ := hne
  have hf' : F ≠ 0 := fun h => hn G (by rw [h]; exact dvd_zero _) dvd_rfl (congrArg Prod.snd hz)
  have hg' : G ≠ 0 := fun h => hn F dvd_rfl (by rw [h]; exact dvd_zero _) (congrArg Prod.fst hz)
  letI : GCDMonoid Equation := UniqueFactorizationMonoid.toGCDMonoid Equation
  let H := gcd F G
  obtain ⟨A,hA⟩ := gcd_dvd_left F G
  obtain ⟨B,hB⟩ := gcd_dvd_right F G
  change F = H*A at hA
  change G = H*B at hB
  have ha : A ≠ 0 := fun h => hf' (by rw [hA, h, mul_zero])
  have hb : B ≠ 0 := fun h => hg' (by rw [hB, h, mul_zero])
  have hh : H ≠ 0 := fun h => hf' (by rw [hA, h, zero_mul])
  refine ⟨A,B,ha,hb,?_,?_,?_,?_⟩
  · intro Q h₁ h₂
    have qf : H*Q ∣ F := by rw [hA]; exact mul_dvd_mul dvd_rfl h₁
    have qg : H*Q ∣ G := by rw [hB]; exact mul_dvd_mul dvd_rfl h₂
    have hq : H*Q ∣ H*1 := by rw [mul_one]; exact dvd_gcd qf qg
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hh).mp hq)
  · intro i
    have := hf i
    rw [hA, degree_mul i hh ha] at this
    omega
  · intro i
    have := hg i
    rw [hB, degree_mul i hh hb] at this
    omega
  · intro q hq
    have hn' := hq.2 H ⟨A,hA⟩ ⟨B,hB⟩
    have he : eval (xy q) F = 0 := congrArg Prod.fst hq.1
    have he' : eval (xy q) G = 0 := congrArg Prod.snd hq.1
    rw [hA, map_mul] at he
    rw [hB, map_mul] at he'
    exact Prod.ext ((mul_eq_zero.mp he).resolve_left hn') ((mul_eq_zero.mp he').resolve_left hn')

end Sextic.Residue
