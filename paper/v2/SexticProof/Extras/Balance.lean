import Extras.BalanceSigns
import Extras.Trace

/-!
# Limits of balancing the two degrees

The only degree hypothesis concerns the physical field. The univariate
trace is identified by its values, as in the definition in the article.
All degree computations for the lifted horizontal component, the trace,
the correction and the chosen sign polynomial are internal to the proof.
Oddness of K is unnecessary for this restriction.
-/

noncomputable section
namespace Sextic
open Degree Balance

variable {m K b n : ℕ} (u : Scales m)
variable {W P : Polynomial ℝ} {R T α β d ε κ : ℝ}

/-- Degree ceiling for the phase count only. The second inequality
applies whenever the chosen sign polynomial has degree at least 6m. -/
theorem proposition_8_1 (hm : 2 ≤ m) (hem : Even m) (hK : 2*m ≤ K) (hb : 0 < b)
    (hl : ∀ i, 0 < u.L i) (hp : ∀ i, 0 < u.p2 i) (hinj : Function.Injective u.p2)
    (hP : u.CompleteTrace K P) (hR : 0 < R) (hT : T ≠ 0) (hd : 0 < d)
    (he : ε ≠ 0) (hk : κ ≠ 0)
    (hn : (physicalField (u.fieldData W P R T α β d ε K) b κ 0).totalDegree ≤ n) :
    66^3 * ((m-1)*(K-1)) < n^6 ∧
      (6*m ≤ W.natDegree → (16*66^3) * ((m-1)*(K-1)) < n^6) := by
  have hD := (completeTrace_degree_pos u hm hem hl hp hinj hK hP).1
  exact bound_of_degree u (by omega) (by omega) hp hb hR hT hd he hk
    (hD.trans (Nat.add_comm ..)) hn

namespace Balance

private theorem real_quotient {C m K n : ℕ} (hC : 0 < C) (hm : 1 ≤ m) (hK : 1 ≤ K)
    (h : C * ((m-1)*(K-1)) < n^6) :
    ((m:ℝ)-1)*((K:ℝ)-1) < (n:ℝ)^6/C := by
  apply (lt_div_iff₀ (Nat.cast_pos.mpr hC)).mpr
  rw [mul_comm]
  exact_mod_cast h

/-- The bound for arbitrary real W, including W = 0. -/
theorem arbitrary_bound (hm : 2 ≤ m) (hem : Even m) (hK : 2*m ≤ K) (hb : 0 < b)
    (hl : ∀ i, 0 < u.L i) (hp : ∀ i, 0 < u.p2 i) (hinj : Function.Injective u.p2)
    (hP : u.CompleteTrace K P) (hR : 0 < R) (hT : T ≠ 0) (hd : 0 < d)
    (he : ε ≠ 0) (hk : κ ≠ 0)
    (hn : Hilbert16.DegreeLE (physicalField (u.fieldData W P R T α β d ε K) b κ) n) :
    ((m:ℝ)-1)*((K:ℝ)-1) < (n:ℝ)^6/66^3 := by
  have h := (proposition_8_1 u hm hem hK hb hl hp hinj hP hR hT hd he hk (hn 0)).1
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    real_quotient (by positivity) (by omega) (by omega) h

/-- The stronger bound for the actual product over all negative scales.
It holds for any choices of the endpoints of their enlarged intervals. -/
theorem paired_bound (hm : 2 ≤ m) (hem : Even m) (hK : 2*m ≤ K) (hb : 0 < b)
    (hl : ∀ i, 0 < u.L i) (hp : ∀ i, 0 < u.p2 i) (hinj : Function.Injective u.p2)
    (hP : u.CompleteTrace K P) (hR : 0 < R) (hT : T ≠ 0) (hd : 0 < d)
    (he : ε ≠ 0) (hk : κ ≠ 0) (lo hi : Fin (3*m) → ℝ)
    (hn : Hilbert16.DegreeLE
      (physicalField (u.fieldData (negativeProduct m lo hi) P R T α β d ε K) b κ) n) :
    ((m:ℝ)-1)*((K:ℝ)-1) < (n:ℝ)^6/(16*66^3) := by
  have h := (proposition_8_1 u hm hem hK hb hl hp hinj hP hR hT hd he hk (hn 0)).2
    (negativeProduct_degree hem lo hi).ge
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    real_quotient (by positivity) (by omega) (by omega) h

end Balance
end Sextic
