import Sextic.Asymptotics

/-!
# Exact degrees at which the guaranteed count exceeds Pedregal's formula

The comparison uses twice the expressions of Theorem 1.2 in
arXiv:2103.07193v4 to avoid fractions. It concerns the explicit count
alone and assumes no upper bound for the Hilbert number.
-/

namespace Sextic

private def E (x : ℤ) := 5*x^4 - 23*x^3 + 43*x^2 - 37*x + 14
private def O (x : ℤ) := 5*x^4 - 23*x^3 + 41*x^2 - 33*x + 12

/-- Twice the expression asserted as an upper bound in the preprint. -/
def pedregalTwice (n : ℕ) : ℤ :=
  let x : ℤ := n
  if n % 2 = 0 then 5*x^4 - 23*x^3 + 43*x^2 - 37*x + 14
  else 5*x^4 - 23*x^3 + 41*x^2 - 33*x + 12

private def doubled (k : ℤ) := 32*k^4*(4*k^2-1)

private theorem bounds (n : ℕ) : O n ≤ pedregalTwice n ∧ pedregalTwice n ≤ E n := by
  have h : O n ≤ E n := by
    unfold O E
    nlinarith only [sq_nonneg ((n : ℤ)-1)]
  change O n ≤ (if n%2=0 then E n else O n) ∧ (if n%2=0 then E n else O n) ≤ E n
  split_ifs
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, h⟩

private theorem inc {x y : ℤ} (hx : 58 ≤ x) (h : x ≤ y) :
    E x ≤ E y ∧ O x ≤ O y := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ y = x + u := ⟨y-x, by omega, by omega⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v : ℤ, 0 ≤ v ∧ x = 58 + v := ⟨x-58, by omega, by omega⟩
  unfold E O
  constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

private theorem low {k : ℤ} (hk : 1 ≤ k) (h : k ≤ 664) : doubled k ≤ O (58*k) := by
  have h₁ : 0 ≤ 664-k := sub_nonneg.mpr h
  have h₂ : 0 ≤ k-1 := sub_nonneg.mpr hk
  have h₃ : 0 ≤ k := by omega
  apply sub_nonneg.mp
  rw [show O (58*k) - doubled k =
    (128*(664-k)*((k-1)*(664+k)+k) + 51947112 + 62832*k)*k^3
      + (137924*(k-1)+136010)*k + 12 by unfold O doubled; ring]
  positivity

private theorem high {k : ℤ} (hk : 667 ≤ k) : E (58*k+57) < doubled k := by
  obtain ⟨v, hv, rfl⟩ : ∃ v : ℤ, 0 ≤ v ∧ k = 667 + v := ⟨k-667, by omega, by omega⟩
  unfold E doubled
  apply sub_pos.mp
  ring_nf
  positivity

/-- The full set of strict exceedances, for both parities together. -/
theorem pedregal_thresholds (n : ℕ) (hn : 58 ≤ n) :
    pedregalTwice n < 2*(countAt n : ℤ) ↔
      (38570 ≤ n ∧ n ≤ 38574) ∨ (38628 ≤ n ∧ n ≤ 38661) ∨ 38686 ≤ n := by
  let k : ℤ := (n / 58 : ℕ)
  have hk : 1 ≤ k := by unfold k; omega
  have hl : 58*k ≤ (n : ℤ) := by unfold k; omega
  have hr : (n : ℤ) ≤ 58*k+57 := by unfold k; omega
  have hc : 2*(countAt n : ℤ) = doubled k := by
    have h : 1 ≤ (sizeAt n)^2 := by
      have := (size_valid n hn).1
      nlinarith
    unfold countAt count
    rw [Nat.cast_mul, Nat.cast_sub h]
    unfold sizeAt doubled k
    push_cast
    ring
  rw [hc]
  obtain ⟨hO, hE⟩ := bounds n
  by_cases h₁ : k ≤ 664
  · have hp := (low hk h₁).trans ((inc (by omega) hl).2.trans hO)
    omega
  by_cases h₂ : 667 ≤ k
  · have hp := (hE.trans (inc (by omega) hr).1).trans_lt (high h₂)
    omega
  have hcase : k = 665 ∨ k = 666 := by omega
  rcases hcase with h | h
  · rw [h]
    by_cases hcut : n ≤ 38574
    · have hp : E 38574 < doubled 665 := by norm_num [E, doubled]
      have := (hE.trans (inc (by omega) (show (n:ℤ) ≤ 38574 by omega)).1).trans_lt hp
      omega
    · have hp : doubled 665 ≤ O 38575 := by norm_num [O, doubled]
      have := hp.trans ((inc (by omega) (show 38575 ≤ (n:ℤ) by omega)).2.trans hO)
      omega
  · rw [h]
    by_cases hcut : n ≤ 38661
    · have hp : E 38661 < doubled 666 := by norm_num [E, doubled]
      have := (hE.trans (inc (by omega) (show (n:ℤ) ≤ 38661 by omega)).1).trans_lt hp
      omega
    · have hp : doubled 666 ≤ O 38662 := by norm_num [O, doubled]
      have := hp.trans ((inc (by omega) (show 38662 ≤ (n:ℤ) by omega)).2.trans hO)
      omega

end Sextic

#print axioms Sextic.pedregal_thresholds
