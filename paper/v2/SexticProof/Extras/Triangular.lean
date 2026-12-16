import Extras.Interpolation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.Finrank
noncomputable section
open MvPolynomial
namespace Sextic.Upper
open Degree

/-! An interpolation matrix for two plane polynomials. All but a small
set of columns vanish at their common zeros. -/

abbrev sz (j : Exponent) := j 0 + j 1

theorem sum_eq_sz (j : Exponent) : j.sum (fun _ a => a) = sz j := by
  rw [Finsupp.sum_fintype j _ (fun _ => rfl), Fin.sum_univ_two]

def Index (L : ℕ) := {j : Exponent // sz j ≤ L}
def Edge (L n d : ℕ) := {j : Index L // j.val 0 < n ∧ L < sz j.val + d}

private theorem exp_ext {i j : Exponent} (hx : i 0 = j 0) (hy : i 1 = j 1) : i = j := by
  ext k
  fin_cases k <;> assumption

instance (L : ℕ) : Fintype (Index L) := by
  let f (j : Index L) : Fin (L+1) × Fin (L+1) :=
    (⟨j.val 0, by have := j.property; unfold sz at this; omega⟩,
     ⟨j.val 1, by have := j.property; unfold sz at this; omega⟩)
  apply Fintype.ofInjective f
  intro i j he
  exact Subtype.ext (exp_ext (congrArg (fun p => p.1.val) he) (congrArg (fun p => p.2.val) he))

instance (L n d : ℕ) : Fintype (Edge L n d) := by unfold Edge; infer_instance

theorem edge_card (L n d : ℕ) : Fintype.card (Edge L n d) ≤ n*d := by
  let f (j : Edge L n d) : Fin n × Fin d :=
    (⟨j.val.val 0, j.property.1⟩, ⟨L - sz j.val.val, by
      have := j.property.2
      have := j.val.property
      omega⟩)
  have hi : Function.Injective f := by
    intro i j he
    have hx : i.val.val 0 = j.val.val 0 := congrArg (fun p => p.1.val) he
    have ha : L - sz i.val.val = L - sz j.val.val := congrArg (fun p => p.2.val) he
    have h₁ := i.val.property
    have h₂ := j.val.property
    unfold sz at ha h₁ h₂
    exact Subtype.ext (Subtype.ext (exp_ext hx (by omega)))
  simpa using Fintype.card_le_of_injective f hi

variable {L : ℕ}

def col (n d : ℕ) (f g : Poly) (j : Index L) : Poly :=
  if n ≤ j.val 0 then g * monomial (j.val - Finsupp.single 0 n) 1
  else if sz j.val + d ≤ L then f * monomial j.val 1 else monomial j.val 1

def mat (L n d : ℕ) (f g : Poly) : Matrix (Index L) (Index L) ℝ :=
  fun i j => coeff i.val (col n d f g j)

theorem col_degree {n d : ℕ} {f g : Poly} (hf : f.totalDegree ≤ d)
    (hg : g.totalDegree ≤ n) (j : Index L) : (col n d f g j).totalDegree ≤ L := by
  have hm (i : Exponent) : (monomial i (1:ℝ)).totalDegree = sz i := by
    rw [totalDegree_monomial _ one_ne_zero, sum_eq_sz]
  have hj := j.property
  unfold col
  split_ifs with h h'
  · apply (totalDegree_mul _ _).trans
    rw [hm]
    have he : sz (j.val - Finsupp.single 0 n) = j.val 0 - n + j.val 1 := by simp [sz]
    rw [he]
    unfold sz at hj
    omega
  · apply (totalDegree_mul _ _).trans
    rw [hm]; omega
  · rw [hm]; exact hj

open Classical in
private theorem entry (n d : ℕ) (f : Poly) (i j : Index L) (h : sz i.val ≤ sz j.val) :
    mat L n d f (X 0 ^ n) i j =
      if i = j then (if n ≤ j.val 0 ∨ L < sz j.val + d then 1 else coeff 0 f) else 0 := by
  have hdiag : coeff i.val (monomial j.val (1:ℝ)) = if i = j then 1 else 0 := by
    rw [coeff_monomial]
    congr 1
    exact propext ⟨fun e => Subtype.ext e.symm, fun e => by rw [e]⟩
  unfold mat col
  by_cases hn : n ≤ j.val 0
  · rw [if_pos hn, if_pos (Or.inl hn), X_pow_eq_monomial, monomial_mul, mul_one]
    rw [show Finsupp.single 0 n + (j.val - Finsupp.single 0 n) = j.val by
      apply exp_ext <;> simp [hn]]
    exact hdiag
  rw [if_neg hn]
  by_cases hd : sz j.val + d ≤ L
  · rw [if_pos hd, if_neg (not_or.mpr ⟨hn,not_lt.mpr hd⟩),coeff_mul_monomial']
    by_cases he : i=j
    · subst j; simp
    · have hle : ¬ j.val ≤ i.val := by
        intro hh
        unfold sz at h
        have hx := hh 0
        have hy := hh 1
        apply he
        exact Subtype.ext (exp_ext (by omega) (by omega))
      simp [he, hle]
  · rw [if_neg hd, if_pos (Or.inr (lt_of_not_ge hd)), hdiag]

open Classical in
theorem det_start (L n d : ℕ) (f : Poly) (hf : coeff 0 f ≠ 0) :
    (mat L n d f (X 0 ^ n)).det ≠ 0 := by
  intro hz
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have he : ∀ a : ℕ, ∀ i : Index L, sz i.val = a → v i = 0 := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro i hi
      have hm := congrFun h i
      change ∑ j, mat L n d f (X 0 ^ n) i j * v j = 0 at hm
      rw [Finset.sum_eq_single i] at hm
      · rw [entry n d f i i le_rfl, if_pos rfl] at hm
        exact (mul_eq_zero.mp hm).resolve_left (by split_ifs <;> simp [hf])
      · intro j _ hj
        rcases lt_or_ge (sz j.val) (sz i.val) with hlt|hle
        · rw [ih _ (hi ▸ hlt) j rfl,mul_zero]
        · rw [entry n d f i j hle, if_neg (Ne.symm hj), zero_mul]
      · simp
  exact hv (funext fun i => he _ i rfl)

open Classical in
theorem count_bound {n d : ℕ} {f g : Poly} (hf : f.totalDegree ≤ d)
    (hg : g.totalDegree ≤ n) (hdet : (mat (n*d) n d f g).det ≠ 0) :
    {x : Fin 2 → ℝ | eval x f = 0 ∧ eval x g = 0}.encard ≤ (↑(n*d) : ℕ∞) := by
  classical
  let L := n*d
  let s : Finset (Index L) := Finset.univ.filter (fun i => i.val 0 < n ∧ L < sz i.val + d)
  have hs : s.card ≤ L := by
    have h := edge_card L n d
    unfold Edge at h
    rwa [Fintype.card_subtype] at h
  let ix := fun j : Index L => j.val
  have hix (i : Exponent) (hi : sz i ≤ L) : i ∈ Set.range ix := ⟨⟨i,hi⟩,rfl⟩
  have hc (j : Index L) (i : Exponent) (hi : i ∈ (col n d f g j).support) :
      i ∈ Set.range ix := by
    apply hix
    rw [← sum_eq_sz]
    exact (le_totalDegree hi).trans (col_degree hf hg j)
  apply Interpolation.encard_bound
  intro x hx he
  apply Interpolation.bound L ix (col n d f g) s hs hix hc hdet x hx
  intro k j hj
  have he' := he k
  change eval (x k) f = 0 ∧ eval (x k) g = 0 at he'
  unfold col
  split_ifs with h h'
  · rw [map_mul, he'.2, zero_mul]
  · rw [map_mul, he'.1, zero_mul]
  · exact (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)).elim

end Sextic.Upper
