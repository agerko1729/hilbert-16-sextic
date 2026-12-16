import Extras.BalanceCount
import Sextic.RealSpectrum

/-!
# The sign polynomial in the inverse-branch construction

The excursion at slot `k` needs the opposite of `PowerScales.slotSign k`.
We enumerate the negative slots in the same zero-based order as the
construction, and take one pair of quadratic factors at each of them.
-/

noncomputable section
namespace Sextic.Balance
open Polynomial Finset PowerScales

variable {m : ℕ}

/-- The ℓ slots come first, followed by the even-numbered L slots
(numbering the L scales, as in the paper, from one). -/
def negativeIndex (m : ℕ) (j : Fin (m+m/2)) : Fin (3*m) :=
  ⟨if j.val < m then 2*j.val else 2*j.val+1, by
    have := j.isLt
    split_ifs <;> omega⟩

private lemma negativeIndex_inj (m : ℕ) : Function.Injective (negativeIndex m) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  dsimp [negativeIndex] at h
  split_ifs at h <;> omega

private lemma sign_pattern (i : Fin (3*m)) :
    slotSign i =
      if (i.val < 2*m ∧ i.val%2 = 0) ∨ (2*m ≤ i.val ∧ i.val%2 = 1)
      then 1 else -1 := by
  unfold slotSign
  by_cases h : i.val < 2*m
  · simp [h, not_le.mpr h]
  rw [if_neg h]
  have h' : 2*m ≤ i.val := by omega
  by_cases ho : i.val%2 = 1
  · have hx : Odd (i.val-2*m) := ⟨i.val/2-m, by omega⟩
    simp [h, h', ho, hx.neg_one_pow]
  · have hx : Even (i.val-2*m) := ⟨i.val/2-m, by omega⟩
    simp [h, h', ho, hx.neg_one_pow]

/-- Each slot requiring negative orientation occurs exactly once. -/
theorem negative_slots (i : Fin (3*m)) :
    slotSign i = 1 ↔ ∃! j : Fin (m+m/2), negativeIndex m j = i := by
  rw [sign_pattern]
  constructor
  · intro h
    split_ifs at h with hpat
    · have hil := i.isLt
      let j : Fin (m+m/2) := ⟨i.val/2, by omega⟩
      have heq : negativeIndex m j = i := by
        apply Fin.ext
        dsimp [negativeIndex, j]
        split_ifs <;> omega
      exact ⟨j,heq,fun k hk => negativeIndex_inj m (hk.trans heq.symm)⟩
    · norm_num at h
  · rintro ⟨j,rfl,_⟩
    rw [if_pos]
    dsimp [negativeIndex]
    split_ifs <;> omega

/-- The paired product of the manuscript, with endpoints indexed by all scales. -/
def negativeProduct (m : ℕ) (lo hi : Fin (3*m) → ℝ) : Polynomial ℝ :=
  pairedProduct m (lo ∘ negativeIndex m) (hi ∘ negativeIndex m)

theorem negativeProduct_degree (hm : Even m) (lo hi : Fin (3*m) → ℝ) :
    (negativeProduct m lo hi).natDegree = 6*m :=
  pairedProduct_degree hm _ _

/-- On each enlarged interval the product has the required sign. -/
theorem negativeProduct_sign (lo hi : Fin (3*m) → ℝ)
    (hlo : ∀ i, 0 ≤ lo i) (hle : ∀ i, lo i ≤ hi i)
    (hdis : ∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    (i : Fin (3*m)) {t : ℝ} (htl : lo i < |t|) (hth : |t| < hi i) :
    0 < -slotSign i * (negativeProduct m lo hi).eval t := by
  let f (k : Fin (3*m)) := (|t|^2 - (lo k)^2) * (|t|^2 - (hi k)^2)
  have hval : (negativeProduct m lo hi).eval t = ∏ j, f (negativeIndex m j) := by
    simp [negativeProduct, pairedProduct, eval_prod, f, sq_abs]
  rw [hval]
  have hn : f i < 0 :=
    mul_neg_of_pos_of_neg (by nlinarith [hlo i]) (by nlinarith [abs_nonneg t])
  have hp (k : Fin (3*m)) (hk : k ≠ i) : 0 < f k := by
    rcases hdis i k hk.symm with h | h
    · apply mul_pos_of_neg_of_neg <;> nlinarith [hle k, abs_nonneg t]
    · apply mul_pos <;> nlinarith [hle k, hlo k, hlo i]
  by_cases h : slotSign i = 1
  · obtain ⟨j,hj,hu⟩ := (negative_slots i).mp h
    rw [h, ← mul_prod_erase univ _ (mem_univ j), hj]
    exact mul_pos_of_neg_of_neg (by norm_num) (mul_neg_of_neg_of_pos hn
      (prod_pos (fun k hk => hp _ (fun heq => (mem_erase.mp hk).1 (hu k heq)))))
  have h' : slotSign i = -1 := by
    rw [sign_pattern] at h ⊢
    split_ifs at * <;> simp_all
  rw [h', neg_neg, one_mul]
  apply prod_pos
  intro j _
  refine hp _ fun hj => h ((negative_slots i).mpr ?_)
  exact ⟨j,hj,fun k hk => negativeIndex_inj m (hk.trans hj.symm)⟩

end Sextic.Balance
