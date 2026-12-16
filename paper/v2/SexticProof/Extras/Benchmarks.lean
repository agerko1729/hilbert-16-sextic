import Sextic.Asymptotics

/-! Exact thresholds for the four monomials in Table 1. -/
namespace Sextic.Benchmarks

/-- The first strict exceedance from degree 58, and the least degree
from which every comparison is strict. -/
def Starts (wins : ℕ → Prop) (a b : ℕ) : Prop :=
  wins a ∧ (∀ n, 58 ≤ n → n < a → ¬ wins n) ∧ ¬ wins (b-1) ∧ ∀ n, b ≤ n → wins n

private def factor (p k : ℕ) := ((2*k)^2-1)*16*k^(4-p)

private theorem split_count {p : ℕ} (hp : p ≤ 4) (k : ℕ) :
    count (2*k) = factor p k * k^p := by
  unfold count factor
  rw [mul_assoc _ (k^(4-p)),← pow_add,Nat.sub_add_cancel hp]
  ring

/-- A strict comparison at a fixed offset persists in every later block. -/
private theorem propagate {p A B k l j : ℕ} (hp : p ≤ 4) (hk : 0 < k) (hkl : k ≤ l)
    (h : A*(58*k+j)^p < B*count (2*k)) : A*(58*l+j)^p < B*count (2*l) := by
  have hf : factor p k ≤ factor p l := by unfold factor; gcongr
  have hc : count (2*k) * l^p ≤ count (2*l) * k^p := by
    rw [split_count hp k,split_count hp l,mul_right_comm (factor p k)]
    gcongr
  have he : (58*l+j)*k ≤ (58*k+j)*l := by
    rw [add_mul,add_mul,mul_right_comm 58]
    gcongr
  have hl : 0 < l := hk.trans_le hkl
  apply (mul_lt_mul_right (pow_pos hk p)).mp
  calc
    A*(58*l+j)^p*k^p = A*((58*l+j)*k)^p := by rw [mul_pow,mul_assoc]
    _ ≤ A*((58*k+j)*l)^p := by gcongr
    _ = A*(58*k+j)^p*l^p := by rw [mul_pow,mul_assoc]
    _ < B*count (2*k)*l^p := mul_lt_mul_of_pos_right h (pow_pos hl p)
    _ ≤ B*count (2*l)*k^p := by rw [mul_assoc,mul_assoc]; gcongr

private theorem row (p A B a b : ℕ) (hp : p ≤ 4) (hb : 0 < b)
    (first : A*(58*a)^p < B*count (2*a))
    (before : B*count (2*(a-1)) ≤ A*(58*(a-1))^p)
    (last : B*count (2*(b-1)) ≤ A*(58*b-1)^p)
    (after : A*(58*b+57)^p < B*count (2*b)) :
    Starts (fun n => A*n^p < B*countAt n) (58*a) (58*b) := by
  dsimp only [Starts,countAt,sizeAt]
  refine ⟨?_,?_,?_,?_⟩
  · rw [show 58*a/58 = a by omega]; exact first
  · intro n hn ha hw
    let k := n/58
    have hk : 0 < k := by unfold k; omega
    have hka : k ≤ a-1 := by unfold k; omega
    have hnk : 58*k ≤ n := by unfold k; omega
    have h : A*(58*k+0)^p < B*count (2*k) := by
      rw [add_zero]
      exact lt_of_le_of_lt (by gcongr) hw
    exact before.not_lt (propagate hp hk hka h)
  · rw [show (58*b-1)/58 = b-1 by omega]; exact last.not_lt
  · intro n hn
    have hbk : b ≤ n/58 := by omega
    have hnk : n ≤ 58*(n/58)+57 := by omega
    exact lt_of_le_of_lt (by gcongr) (propagate hp hb hbk after)

/-- Clear the rational coefficients before comparing integers. -/
theorem table :
    Starts (fun n => n^2 < countAt n) 174 232 ∧
    Starts (fun n => n^4 < 12^4 * countAt n) 174 290 ∧
    Starts (fun n => 6711*n^4 < 1000000*countAt n) 2030 2146 ∧
    Starts (fun n => n^4 < countAt n) 24418 24534 := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [one_mul] using row 2 1 1 3 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [one_mul] using row 4 1 (12^4) 3 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact row 4 6711 1000000 35 37
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [one_mul] using row 4 1 1 421 423
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Sextic.Benchmarks
