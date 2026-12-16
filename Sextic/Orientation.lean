module

public import Sextic.DegreeData
public import Mathlib.Tactic

@[expose] public section

/-! Orient disjoint excursions by a single even polynomial. Only ranges
with the minority sign require roots. Each such range costs degree four. -/
noncomputable section
open Set Polynomial Finset
namespace Sextic
variable {ι : Type*} [Fintype ι]

private def pairFactor (lo hi : ℝ) : Polynomial ℝ :=
  (X^2-C (lo^2)) * (X^2-C (hi^2))

private lemma pair_degree (lo hi : ℝ) : (pairFactor lo hi).natDegree ≤ 4 := by
  apply natDegree_mul_le.trans
  simp only [natDegree_X_pow_sub_C, le_refl]

private lemma eval_pair (lo hi t : ℝ) :
    (pairFactor lo hi).eval t = (|t|^2-lo^2)*(|t|^2-hi^2) := by
  simp [pairFactor, sq_abs]

private lemma minority (σ : ι → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    ∃ ω : ℝ, (ω = 1 ∨ ω = -1) ∧
      2*(univ.filter (fun i => σ i ≠ ω)).card ≤ Fintype.card ι := by
  classical
  have h : univ.filter (fun i => σ i ≠ -1) = univ.filter (fun i => σ i = 1) := by
    ext i
    rcases hσ i with hi | hi <;> norm_num [hi]
  by_cases hp : 2*(univ.filter (fun i => σ i ≠ 1)).card ≤ Fintype.card ι
  · exact ⟨1,Or.inl rfl,hp⟩
  refine ⟨-1,Or.inr rfl,?_⟩
  rw [h]
  rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, card_univ] at hp
  omega

theorem orientation_exists (lo hi σ : ι → ℝ) (hlo : ∀ i, 0 ≤ lo i)
    (hle : ∀ i, lo i ≤ hi i)
    (hdis : ∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    ∃ W : Polynomial ℝ, W.natDegree ≤ 2*Fintype.card ι ∧
      ∀ i t, lo i < |t| → |t| < hi i → 0 < σ i * W.eval t := by
  classical
  obtain ⟨ω,hω,hc⟩ := minority σ hσ
  let S := univ.filter (fun i => σ i ≠ ω)
  let f (i : ι) := pairFactor (lo i) (hi i)
  refine ⟨C ω * ∏ i ∈ S, f i,?_,?_⟩
  · apply (natDegree_C_mul_le ..).trans
    apply (natDegree_prod_le ..).trans
    have hd : ∑ i ∈ S, (f i).natDegree ≤ ∑ _i ∈ S, 4 :=
      Finset.sum_le_sum (fun i _ => pair_degree _ _)
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hd
    change 2*S.card ≤ _ at hc
    omega
  intro i t ht ht'
  rw [eval_mul,eval_C,eval_prod,← mul_assoc]
  have hn : (f i).eval t < 0 := by
    rw [show f i = pairFactor (lo i) (hi i) from rfl, eval_pair]
    exact mul_neg_of_pos_of_neg (by nlinarith [hlo i]) (by nlinarith [abs_nonneg t])
  have hp (j : ι) (hj : j ≠ i) : 0 < (f j).eval t := by
    rw [show f j = pairFactor (lo j) (hi j) from rfl, eval_pair]
    rcases hdis i j hj.symm with h | h
    · apply mul_pos_of_neg_of_neg <;> nlinarith [hle j,abs_nonneg t]
    · apply mul_pos <;> nlinarith [hle j,hlo j]
  by_cases h : i ∈ S
  · have hneg : σ i * ω < 0 := by
      have hne := (mem_filter.mp h).2
      rcases hσ i with h₁ | h₁ <;> rcases hω with h₂ | h₂
      · exact (hne (h₁.trans h₂.symm)).elim
      · norm_num [h₁, h₂]
      · norm_num [h₁, h₂]
      · exact (hne (h₁.trans h₂.symm)).elim
    rw [← mul_prod_erase S _ h]
    exact mul_pos_of_neg_of_neg hneg (mul_neg_of_neg_of_pos hn
      (Finset.prod_pos (fun j hj => hp j (mem_erase.mp hj).1)))
  · have he : σ i = ω := by simpa [S] using h
    have hpos : 0 < σ i * ω := by rcases hω with hh | hh <;> norm_num [he,hh]
    exact mul_pos hpos (Finset.prod_pos (fun j hj => hp j (fun heq => h (heq ▸ hj))))
end Sextic
