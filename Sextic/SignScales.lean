module

public import Sextic.PowerScales
public import Sextic.Orientation

@[expose] public section

/-! Scale separation survives the large power K. -/
noncomputable section
open Set Filter Topology
namespace Sextic.PowerScales
variable {m K : ℕ}

def Q (m K : ℕ) (x : ℝ) (k : Fin (3*m)) := x ^ (2*(geometric m K).exponent k.val)

lemma posQ (x : ℝ) (hx : 0 < x) (k : Fin (3*m)) : 0 < Q m K x k :=
  pow_pos hx _

private lemma small_power {j : ℕ} (hj : 0 < j) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), x^j < c := by
  have h : ContinuousAt (fun x : ℝ => x^j) 0 := continuousAt_id.pow _
  have he : (0:ℝ)^j < c := by simpa [zero_pow hj.ne'] using hc
  exact (h.tendsto.eventually (gt_mem_nhds he)).filter_mono nhdsWithin_le_nhds

private lemma small_Q (hm : 2 ≤ m) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i, 2*(m:ℝ)*Q m K x i < 1 := by
  have h : 0 < 2*(m:ℝ) := by positivity
  refine eventually_all.mpr fun i => ?_
  have hj : 0 < 2*(geometric m K).exponent i.val := by have := (geometric m K).pos i.val; omega
  filter_upwards [small_power hj (one_div_pos.mpr h)] with x hx
  rw [mul_comm]
  exact (lt_div_iff₀ h).mp hx

private lemma wide_gap (hm : 2 ≤ m) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i j : Fin (3*m), i<j →
      4*(m:ℝ)*Q m K x i < (Q m K x j / (2*m))^K / 2 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hh : i < j
  swap
  · exact Eventually.of_forall fun _ hf => (hh hf).elim
  let k := 2*(geometric m K).exponent j.val * K
  let l := 2*(geometric m K).exponent i.val
  have h : k < l := by
    have ht := geometric_gap (K := K) hh j.isLt
    unfold k l
    nlinarith
  have hc : 0 < (2*(m:ℝ))^K := by positivity
  have he : 0 < (1:ℝ)/(8*m*(2*m)^K) := by positivity
  filter_upwards [self_mem_nhdsWithin, small_power (Nat.sub_pos_of_lt h) he] with x hx hq _
  have hr : Q m K x i = x^(l-k) * (Q m K x j)^K := by
    unfold Q
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h.le]
  have hu := (lt_div_iff₀ (show (0:ℝ) < 8*m*(2*m)^K by positivity)).mp hq
  have hv := mul_lt_mul_of_pos_right hu (pow_pos (posQ (K := K) x hx j) K)
  rw [hr,div_pow,lt_div_iff₀ (by norm_num : (0:ℝ)<2),lt_div_iff₀ hc]
  nlinarith only [hv]

private lemma raise_le {y : ℝ} (h : 0 ≤ y) (h' : y ≤ 1) (hk : 1 ≤ K) : y^K ≤ y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show K ≠ 0 by omega)
  rw [pow_succ]
  exact mul_le_of_le_one_left h (pow_le_one₀ h h')

theorem scale_sep (hm : 2 ≤ m) (hk : 1 ≤ K) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i j : Fin (3*m), i < j →
      2*(m:ℝ)*Q m K x i < Q m K x j / (2*m) := by
  have hc : 1 ≤ 2*(m:ℝ) := by exact_mod_cast (show 1 ≤ 2*m by omega)
  filter_upwards [self_mem_nhdsWithin,wide_gap (K := K) hm,small_Q (K := K) hm] with x hx hg hs i j hij
  have hp := posQ (K := K) x hx j
  have hle : Q m K x j / (2*m) ≤ 1 :=
    (div_le_self hp.le hc).trans (by nlinarith [hs j])
  have hpow := raise_le (show 0 ≤ Q m K x j / (2*m) by positivity) hle hk
  nlinarith [hg i j hij,posQ (K := K) x hx i]

lemma absolute_excursion {a t : ℝ} (hk : Odd K) (ha : |a| ≤ 1) (ht : t ∈ uIcc a (a^K)) :
    |a|^K ≤ |t| ∧ |t| ≤ |a| := by
  have hk' : 1 ≤ K := by obtain ⟨k,he⟩ := hk; omega
  have h := raise_le (abs_nonneg a) ha hk'
  rcases le_total 0 a with hh | hh
  · rw [abs_of_nonneg hh] at h ⊢
    rw [uIcc_of_ge h] at ht
    rw [abs_of_nonneg ((pow_nonneg hh _).trans ht.1)]
    exact ht
  rw [abs_of_nonpos hh,hk.neg_pow] at h ⊢
  rw [uIcc_of_le (by linarith : a ≤ a^K)] at ht
  have hp := pow_nonneg (neg_nonneg.mpr hh) K
  rw [hk.neg_pow] at hp
  rw [abs_of_nonpos (by linarith [ht.2] : t ≤ 0)]
  exact ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩

theorem choose_orientation (hm : 2 ≤ m) (hk : Odd K) (sign : Fin (3*m) → ℝ)
    (hn : ∀ i, sign i ≠ 0) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∃ W : Polynomial ℝ, W.natDegree ≤ 6*m ∧
      ∀ i a, Q m K x i / (2*m) ≤ |a| → |a| ≤ 2*m*Q m K x i → a ≠ 0 ∧ |a| < 1 ∧
        ∀ t ∈ uIcc a (a^K), 0 < sign i * W.eval t := by
  have hk' : 1 ≤ K := by obtain ⟨k,he⟩ := hk; omega
  have hc : 1 ≤ 2*(m:ℝ) := by exact_mod_cast (show 1 ≤ 2*m by omega)
  let σ : Fin (3*m) → ℝ := fun i => if 0 < sign i then 1 else -1
  have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := by
    intro i
    by_cases hi : 0 < sign i <;> simp [σ,hi]
  filter_upwards [self_mem_nhdsWithin,wide_gap (K:=K) hm,small_Q (K:=K) hm] with x hx hgap hs
  let lo := fun i => (Q m K x i / (2*m))^K / 2
  let hi := fun i => 4*(m:ℝ)*Q m K x i
  have hp (i : Fin (3*m)) := posQ (K:=K) x hx i
  have hb (i : Fin (3*m)) : 0 < Q m K x i / (2*m) := div_pos (hp i) (by linarith)
  have hl (i : Fin (3*m)) : 0 < lo i := half_pos (pow_pos (hb i) K)
  have hle (i : Fin (3*m)) : lo i ≤ hi i := by
    have h1 : Q m K x i / (2*m) ≤ Q m K x i := div_le_self (hp i).le hc
    have h2 : Q m K x i / (2*m) ≤ 1 := h1.trans (by nlinarith [hs i,hp i])
    unfold lo hi
    nlinarith [raise_le (hb i).le h2 hk',hp i]
  have hd (i j : Fin (3*m)) (hij : i ≠ j) : hi i ≤ lo j ∨ hi j ≤ lo i :=
    (lt_or_gt_of_ne hij).imp (fun h => (hgap i j h).le) (fun h => (hgap j i h).le)
  obtain ⟨W,hW,he⟩ := orientation_exists lo hi σ (fun i => (hl i).le) hle hd hσ
  rw [Fintype.card_fin] at hW
  refine ⟨W,by omega,?_⟩
  intro i a hal hah
  have ha := hah.trans_lt (hs i)
  refine ⟨abs_pos.mp ((hb i).trans_le hal),ha,?_⟩
  intro t ht
  obtain ⟨htl,hth⟩ := absolute_excursion hk ha.le ht
  have ht₁ : lo i < |t| := by
    have h := (pow_le_pow_left₀ (hb i).le hal K).trans htl
    have hl' := hl i
    unfold lo at hl' ⊢
    linarith
  have ht₂ : |t| < hi i := by unfold hi; nlinarith [hp i]
  have hv := he i t ht₁ ht₂
  by_cases hi' : 0 < sign i
  · exact mul_pos hi' (by simpa [σ,hi'] using hv)
  have hv' : W.eval t < 0 := by simpa [σ,hi'] using hv
  exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt hi') (hn i)) hv'
end Sextic.PowerScales
