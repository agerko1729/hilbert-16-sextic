import Sextic.Degree
import Mathlib.Tactic

/-!
# Rectangle interpolation for the comparison of two rational functions

The interpolated equations become 1 and (wv)^e at parameter one.
Only two opposite corners of the rectangle escape these two equations.
-/

noncomputable section
namespace Sextic.Residue
open MvPolynomial
open Degree (Exponent)

abbrev Equation := MvPolynomial (Fin 2) ℂ
abbrev Pair := ℂ × ℂ
def xy (p : Pair) : Fin 2 → ℂ := ![p.1, p.2]
def system (F G : Equation) (p : Pair) : Pair :=
  (eval (xy p) F, eval (xy p) G)

def Bidegree (F : Equation) (d : ℕ) : Prop := ∀ i, F.degreeOf i ≤ d

def diag (e : ℕ) : Exponent := Finsupp.single 0 e + Finsupp.single 1 e

@[simp] lemma diag_apply (e : ℕ) (i : Fin 2) : diag e i = e := by
  fin_cases i <;> simp [diag]

def deform (F H : Equation) (t : ℂ) := C (1-t) * F + C t * H

@[simp] lemma deform_zero (F H : Equation) : deform F H 0 = F := by simp [deform]
@[simp] lemma deform_one (F H : Equation) : deform F H 1 = H := by simp [deform]

theorem deform_bidegree {F H : Equation} {d : ℕ} (hF : Bidegree F d) (hH : Bidegree H d)
    (t : ℂ) : Bidegree (deform F H t) d := fun i =>
  (degreeOf_add_le i _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans (hF i))
    ((degreeOf_C_mul_le _ _ _).trans (hH i)))

theorem diag_bidegree (e : ℕ) : Bidegree (monomial (diag e) 1) e := by
  intro i
  rw [degreeOf_monomial_eq _ _ one_ne_zero, diag_apply]

abbrev Box (L : ℕ) := Fin (L+1) × Fin (L+1)
def ix {L : ℕ} (j : Box L) : Exponent :=
  Finsupp.single 0 j.1.val + Finsupp.single 1 j.2.val

@[simp] lemma ix_zero {L : ℕ} (j : Box L) : ix j 0 = j.1.val := by simp [ix]
@[simp] lemma ix_one {L : ℕ} (j : Box L) : ix j 1 = j.2.val := by simp [ix]

lemma ix_injective (L : ℕ) : Function.Injective (ix (L := L)) := by
  intro i j h
  apply Prod.ext <;> apply Fin.ext
  · simpa using congrArg (fun x : Exponent => x 0) h
  · simpa using congrArg (fun x : Exponent => x 1) h

lemma ix_range {L : ℕ} {a : Exponent} (ha : a 0 ≤ L) (hb : a 1 ≤ L) :
    a ∈ Set.range (ix (L := L)) := by
  refine ⟨(⟨a 0, by omega⟩, ⟨a 1, by omega⟩), ?_⟩
  ext i
  fin_cases i <;> simp

def corners (L d e : ℕ) : Finset (Box L) := Finset.univ.filter
  fun j => (L < j.1.val+d ∨ L < j.2.val+d) ∧ (j.1.val < e ∨ j.2.val < e)

theorem corners_card {L d e : ℕ} (hl : d+e ≤ L+1) :
    (corners L d e).card ≤ 2*d*e := by
  have hmem (j : ↥(corners L d e)) :
      (L < j.val.1.val+d ∨ L < j.val.2.val+d) ∧
        (j.val.1.val < e ∨ j.val.2.val < e) := (Finset.mem_filter.mp j.property).2
  let f (j : ↥(corners L d e)) : Bool × Fin d × Fin e :=
    if h : L < j.val.1.val+d
    then (true, ⟨L-j.val.1.val, by have := j.val.1.isLt; omega⟩,
      ⟨j.val.2.val, by have := hmem j; omega⟩)
    else (false, ⟨L-j.val.2.val, by have := hmem j; have := j.val.2.isLt; omega⟩,
      ⟨j.val.1.val, by have := hmem j; omega⟩)
  have hi : Function.Injective f := by
    intro i j he
    dsimp only [f] at he
    split_ifs at he
    all_goals
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg (fun x => x.2.1.val) he
      have h₃ := congrArg (fun x => x.2.2.val) he
      simp only at h₁ h₂ h₃
      first | contradiction |
        apply Subtype.ext
        apply Prod.ext <;> apply Fin.ext <;> omega
  simpa [mul_assoc] using Fintype.card_le_of_injective f hi

def column {L : ℕ} (d e : ℕ) (F G : Equation) (j : Box L) : Equation :=
  if j.1.val+d ≤ L ∧ j.2.val+d ≤ L then F * monomial (ix j) 1
  else if e ≤ j.1.val ∧ e ≤ j.2.val then G * monomial (ix j-diag e) 1
  else monomial (ix j) 1

theorem column_one {L : ℕ} (d e : ℕ) (j : Box L) :
    column d e 1 (monomial (diag e) 1) j = monomial (ix j) 1 := by
  unfold column
  split_ifs with h k
  · exact one_mul _
  · have he : diag e + (ix j - diag e) = ix j := by
      ext i
      fin_cases i <;> simp <;> omega
    rw [monomial_mul, he, one_mul]
  · rfl

theorem column_bidegree {L d e : ℕ} {F G : Equation}
    (hf : Bidegree F d) (hg : Bidegree G e) (j : Box L) :
    Bidegree (column d e F G j) L := by
  intro i
  unfold column
  split_ifs with h k
  · apply (degreeOf_mul_le ..).trans
    rw [degreeOf_monomial_eq _ _ one_ne_zero]
    apply (Nat.add_le_add_right (hf i) _).trans
    fin_cases i <;> simp <;> omega
  · apply (degreeOf_mul_le ..).trans
    rw [degreeOf_monomial_eq _ _ one_ne_zero]
    apply (Nat.add_le_add_right (hg i) _).trans
    fin_cases i <;> simp <;> omega
  · rw [degreeOf_monomial_eq _ _ one_ne_zero]
    fin_cases i <;> simp <;> omega

theorem column_vanish {L d e : ℕ} {F G : Equation} {p : Pair}
    (hp : system F G p = 0) (j : Box L) (hj : j ∉ corners L d e) :
    eval (xy p) (column d e F G j) = 0 := by
  have hf : eval (xy p) F = 0 := congrArg Prod.fst hp
  have hg : eval (xy p) G = 0 := congrArg Prod.snd hp
  unfold column
  split_ifs with h k
  · rw [map_mul, hf, zero_mul]
  · rw [map_mul, hg, zero_mul]
  · simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    omega

end Sextic.Residue
