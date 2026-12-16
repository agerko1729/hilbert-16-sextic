import Extras.ResiduePersist
import Extras.Interpolation

/-! Bidegree bound for distinct affine transverse intersections.
This deformation argument does not require the two equations to be coprime. -/

noncomputable section
namespace Sextic.Residue
open Filter Topology MvPolynomial
open Interpolation (matrix)

lemma column_deform {L : ℕ} (d e : ℕ) (F G H I : Equation) (j : Box L) (t : ℂ) :
    column d e (deform F H t) (deform G I t) j =
      deform (column d e F G j) (column d e H I j) t := by
  unfold column deform
  split_ifs <;> simp only [map_sub, map_one] <;> ring

private def mat (L d e : ℕ) (F G : Equation) (t : ℂ) :=
  matrix (ix (L := L)) (column d e (deform F 1 t) (deform G (monomial (diag e) 1) t))

private theorem mat_one (L d e : ℕ) (F G : Equation) :
    mat L d e F G 1 = 1 := by
  ext i j
  simp only [mat, matrix, deform_one, column_one, coeff_monomial, Matrix.one_apply,
    (ix_injective L).eq_iff]
  simp [eq_comm]

private theorem mat_poly (L d e : ℕ) (F G : Equation) (i j : Box L) :
    ∃ p : Polynomial ℂ, ∀ t, p.eval t = mat L d e F G t i j := by
  refine ⟨(1-Polynomial.X)*Polynomial.C (coeff (ix i) (column d e F G j)) +
    Polynomial.X * Polynomial.C (coeff (ix i) (monomial (ix j) 1)), ?_⟩
  intro t
  rw [mat, matrix, column_deform, column_one]
  simp only [deform, coeff_add, coeff_C_mul,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]

private lemma xy_inj : Function.Injective xy := by
  intro p q he
  exact Prod.ext (congrFun he 0) (congrFun he 1)

private lemma good_parameter (L d e : ℕ) (F G : Equation) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), (mat L d e F G t).det ≠ 0 := by
  have hfin : 𝓝[≠] (0:ℂ) ≤ cofinite := by
    apply le_cofinite_iff_eventually_ne.mpr
    intro x
    by_cases h : x = 0
    · subst x
      exact self_mem_nhdsWithin
    exact (eventually_ne_nhds (Ne.symm h)).filter_mono nhdsWithin_le_nhds
  have hone : (mat L d e F G 1).det ≠ 0 := by rw [mat_one, Matrix.det_one]; exact one_ne_zero
  exact (Interpolation.det_eventually _ (mat_poly L d e F G) hone).filter_mono hfin

/-- In particular this bounds the number of simple affine intersections,
without making a claim about singular points or their multiplicities. -/
theorem transverse_bound {F G : Equation} {d e : ℕ}
    (hd : 0 < d) (he : 0 < e) (hf : Bidegree F d) (hg : Bidegree G e) :
    {p | Transverse F G p}.encard ≤ (2*d*e : ℕ) := by
  let L := 2*d*e
  apply Interpolation.encard_bound
  intro p hi hp
  let I : Equation := monomial (diag e) 1
  have hz := (simultaneous 1 I hi hp).filter_mono (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨t,ht,q,hq,hsol⟩ := ((good_parameter L d e F G).and hz).exists
  let c := column (L := L) d e (deform F 1 t) (deform G I t)
  have hs : (corners L d e).card ≤ L := by
    apply corners_card
    dsimp [L]
    nlinarith [Nat.le_mul_of_pos_right d he, Nat.le_mul_of_pos_left e hd]
  have hone : Bidegree 1 d := by
    intro i
    rw [← map_one (C : ℂ →+* Equation), degreeOf_C]
    exact Nat.zero_le _
  have hb (j : Box L) : Bidegree (c j) L :=
    column_bidegree (deform_bidegree hf hone _) (deform_bidegree hg (diag_bidegree e) _) j
  apply Interpolation.bound L ix c (corners L d e) hs _ _ ht (xy ∘ q) (xy_inj.comp hq)
  · exact fun k j hj => column_vanish (hsol k) j hj
  · exact fun _ h => ix_range (by omega) (by omega)
  · exact fun j _ h => ix_range ((monomial_le_degreeOf _ h).trans (hb j 0))
      ((monomial_le_degreeOf _ h).trans (hb j 1))

end Sextic.Residue
