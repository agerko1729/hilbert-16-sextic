import Extras.TraceNewton
import Sextic.Turning
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Leading energy coefficient of the complete trace (Lemma 2.2)

We adapt the Newton-sum blocks from the companion Iteration module
TraceGeneral. The factorized coefficient gives a positive leading
term for even m. Cancellation of the cubic coefficient of the pole
part extends the result to all exponents k ≥ 2m.

Working modulo X^m retains precisely the coefficients at distance
less than m from the highest weight. This polynomial variable measures
reverse degree, independently of the energy variable.
-/

noncomputable section

namespace Sextic.TraceExtra

open Polynomial Sextic Sextic.Trace

private abbrev cut (m : ℕ) := AdjoinRoot.mk ((X : Polynomial ℝ)^m)

private theorem cut_eq {m : ℕ} {P Q : Polynomial ℝ} :
    cut m P = cut m Q ↔ ∀ i < m, P.coeff i = Q.coeff i := by
  simp only [cut, AdjoinRoot.mk_eq_mk, X_pow_dvd_iff, coeff_sub, sub_eq_zero]

private theorem prod_coeff (P Q : Polynomial ℝ) (i : ℕ) :
    (P*Q).coeff i = ∑ j ∈ Finset.range (i+1), P.coeff j * Q.coeff (i-j) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private def band (m : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range m, C (a j)*X^j

private theorem band_coeff {m j : ℕ} (h : j < m) (a : ℕ → ℝ) :
    (band m a).coeff j = a j := by
  simp [band, finset_sum_coeff, coeff_C_mul_X_pow, h]

private def D (d : ℕ) (P : Polynomial ℝ) := C (d : ℝ)*P-X*P.derivative

private theorem D_coeff (d : ℕ) (P : Polynomial ℝ) (j : ℕ) :
    (D d P).coeff j = ((d : ℝ)-j)*P.coeff j := by
  cases j with
  | zero => simp [D]
  | succ j =>
    simp only [D, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative, Nat.cast_succ]
    ring

private theorem D_mul (d e : ℕ) (P Q : Polynomial ℝ) :
    D (d+e) (P*Q) = D d P*Q + P*D e Q := by
  simp only [D, derivative_mul, Nat.cast_add, map_add]
  ring

private def block (m : ℕ) (M : ℕ → Polynomial ℝ) (p : ℕ) :=
  band m (fun j => (M (m*p+j)).coeff p)

private theorem block_coeff {m j : ℕ} (h : j < m) (M : ℕ → Polynomial ℝ) (p : ℕ) :
    (block m M p).coeff j = (M (m*p+j)).coeff p :=
  band_coeff h _

private theorem remove_low (a : ℕ → ℝ) (k n : ℕ) (ha : ∀ j < k, a j = 0) :
    (∑ j ∈ Finset.range (k+n), a j) = ∑ j ∈ Finset.range n, a (k+j) := by
  rw [Finset.sum_range_add, Finset.sum_eq_zero (fun j hj => ha j (Finset.mem_range.mp hj)),
    zero_add]

private theorem remove_high (a : ℕ → ℝ) {k n : ℕ} (hn : n ≤ k)
    (ha : ∀ j < k, n ≤ j → a j = 0) :
    (∑ j ∈ Finset.range k, a j) = ∑ j ∈ Finset.range n, a j := by
  symm
  exact Finset.sum_subset (Finset.range_mono hn)
    (fun j hj hj' => ha j (Finset.mem_range.mp hj) (by simpa using hj'))

section Blocks

variable {d m : ℕ} {A B : ℕ → ℝ} {M : ℕ → Polynomial ℝ}
  (hM : ∀ k, M k = C ((d-k : ℕ) : ℝ) * (C (A k) - X * C (B k)) -
    ∑ j ∈ Finset.range k, M j * (C (A (k-j)) - X * C (B (k-j))))
  (hw : ∀ k, m*(M k).natDegree ≤ k)
  {R S : Polynomial ℝ}
  (ha : ∀ i < m, A i = R.coeff i) (ha₀ : A 0 = 1)
  (hb : ∀ i < m, B (m+i) = S.coeff i) (hb₀ : ∀ i < m, B i = 0)

include hw ha ha₀ in
private theorem A_block (p : ℕ) {i : ℕ} (hi : i < m) :
    (block m M p * R).coeff i = (M (m*p+i)).coeff p +
      ∑ j ∈ Finset.range (m*p+i), (M j).coeff p * A (m*p+i-j) := by
  rw [prod_coeff, Finset.sum_range_succ, Nat.sub_self, ← ha 0 (by omega), ha₀,
    mul_one, block_coeff hi, add_comm, remove_low _ (m*p) i]
  · apply congrArg _
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [block_coeff (by omega), show m*p+i-(m*p+j) = i-j by omega, ha (i-j) (by omega)]
  · intro j hj
    rw [vanishes hw hj, zero_mul]

include hw hb hb₀ in
private theorem B_block (p : ℕ) {i : ℕ} (hi : i < m) :
    (block m M p * S).coeff i =
      ∑ j ∈ Finset.range (m*(p+1)+i), (M j).coeff p * B (m*(p+1)+i-j) := by
  have hm : m*(p+1) = m*p+m := Nat.mul_succ ..
  rw [remove_high _ (show m*p+(i+1) ≤ m*(p+1)+i by omega),
    remove_low _ (m*p) (i+1), prod_coeff]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [block_coeff (by omega), show m*(p+1)+i-(m*p+j) = m+(i-j) by omega,
      hb (i-j) (by omega)]
  · intro j hj
    rw [vanishes hw hj, zero_mul]
  · intro j hj hj'
    rw [hb₀ _ (by omega), mul_zero]

include hM hw ha ha₀ in
private theorem block_zero (hd : m ≤ d) :
    cut m (block m M 0 * R) = cut m (D d R) := by
  apply cut_eq.mpr
  intro i hi
  rw [A_block hw ha ha₀ _ hi, mul_zero, zero_add, D_coeff, ← ha i hi]
  have h := congrArg (fun P : Polynomial ℝ => P.eval 0) (hM i)
  simp only [eval_mul, eval_sub, eval_C, eval_X, zero_mul, sub_zero, eval_finset_sum,
    Nat.cast_sub (show i ≤ d by omega), ← coeff_zero_eq_eval_zero] at h
  linarith

include hM hw ha ha₀ hb hb₀ in
private theorem block_one (hd : 2*m ≤ d) :
    cut m (block m M 1 * R) = cut m (block m M 0 * S - D (d-m) S) := by
  apply cut_eq.mpr
  intro i hi
  rw [A_block hw ha ha₀ _ hi, coeff_sub, B_block hw hb hb₀ _ hi, D_coeff, ← hb i hi]
  have h := coeff_succ hM (m+i) 0
  simp only [Nat.zero_add, mul_one, if_true, ← Nat.sub_sub,
    Nat.cast_sub (show i ≤ d-m by omega)] at h ⊢
  linarith

include hM hw ha ha₀ hb hb₀ in
private theorem block_succ (p : ℕ) :
    cut m (block m M (p+1+1) * R) = cut m (block m M (p+1) * S) := by
  apply cut_eq.mpr
  intro i hi
  rw [A_block hw ha ha₀ _ hi, B_block hw hb hb₀ _ hi, coeff_succ hM, if_neg (by omega)]
  ring

end Blocks

private def geom (m : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range m, (1-P)^j

private theorem geom_inv (m : ℕ) (P : Polynomial ℝ) (h : P.coeff 0 = 1) :
    cut m P * cut m (geom m P) = 1 := by
  have hx : X ∣ 1-P := X_dvd_iff.mpr (by simp [h])
  obtain ⟨V, hv⟩ := hx
  have hz : cut m ((1-P)^m) = 0 := AdjoinRoot.mk_eq_zero.mpr ⟨V^m, by rw [hv, mul_pow]⟩
  have ht : P*geom m P = 1-(1-P)^m := by
    unfold geom
    have he := geom_sum_mul (1-P) m
    linear_combination -he
  rw [← map_mul, ht, map_sub, map_one, hz, sub_zero]

variable {m : ℕ} (u : Scales m)

private abbrev F := (far u).reverse
private abbrev Y := u.E.reverse

private theorem Y_zero : (Y u).coeff 0 = 1 := by
  rw [Y, coeff_reverse, revAt_zero, (E_monic u).coeff_natDegree]

private theorem A_far (hm : 2 ≤ m) (hL : ∀ i, u.L i ≠ 0) (i : ℕ) (hi : i < m) :
    revCoeff u.N u.N.natDegree u.N.leadingCoeff i = (F u * Y u).coeff i := by
  have hn := u.N_degree (by omega) hL
  have ht := near_degree u (by omega)
  have hl := lead_ne u (by omega) hL
  have hd : (far u * u.E).natDegree = 3*m := by
    rw [natDegree_mul (far_monic u).ne_zero (E_monic u).ne_zero, far_degree, u.E_degree]
    omega
  have he : u.N.coeff (3*m-i) = u.N.leadingCoeff * (far u * u.E).coeff (3*m-i) := by
    rw [N_lead u (by omega) hL, N_split u hL, coeff_add,
      coeff_eq_zero_of_natDegree_lt (by omega), coeff_C_mul, zero_add]
    rfl
  unfold F Y revCoeff
  rw [← reverse_mul_of_domain, coeff_reverse, hd, hn, revAt_le (by omega), if_pos (by omega),
    he, mul_right_comm, mul_inv_cancel₀ hl, one_mul]

private theorem B_far (hm : 2 ≤ m) (hL : ∀ i, u.L i ≠ 0) (i : ℕ) (hi : i < m) :
    revCoeff u.E u.N.natDegree u.N.leadingCoeff (m+i) =
      (C u.N.leadingCoeff⁻¹ * Y u).coeff i := by
  unfold Y revCoeff
  rw [coeff_C_mul, coeff_reverse, u.E_degree, u.N_degree (by omega) hL,
    revAt_le (by omega), if_pos (by omega), show 3*m-(m+i) = 2*m-i by omega, mul_comm]

private theorem D_const (d : ℕ) (a : ℝ) (P : Polynomial ℝ) :
    D d (C a * P) = C a * D d P := by
  simp only [D, derivative_mul, derivative_C]
  ring

/-- Newton's identities cancel the reversed denominator and leave only the
reversed far factor. -/
private theorem block_identity (hm : 2 ≤ m) (hL : ∀ i, u.L i ≠ 0)
    (M : ℕ → Polynomial ℝ) (hw : ∀ k, m*(M k).natDegree ≤ k)
    (hv : ∀ k s, val (M k) s = moment (pencil u.N u.E s).roots k) (q : ℕ) :
    cut m (block m M (q+1)) * cut m (F u)^(q+2) =
      cut m (C u.N.leadingCoeff⁻¹)^(q+1) * cut m (D m (F u)) := by
  have hn := u.N_degree (by omega) hL
  have he := u.E_degree
  have hl := lead_ne u (by omega) hL
  have hd : u.E.natDegree < u.N.natDegree := by omega
  have hM := pencil_newton hd M hv
  have ha := A_far u hm hL
  have hb := B_far u hm hL
  have ha₀ : revCoeff u.N u.N.natDegree u.N.leadingCoeff 0 = 1 := by simp [revCoeff, hl]
  have hb₀ (i : ℕ) (hi : i < m) : revCoeff u.E u.N.natDegree u.N.leadingCoeff i = 0 := by
    unfold revCoeff
    rw [if_pos (by omega), coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have h₀ := block_zero hM hw ha ha₀ (by omega)
  have h₁ := block_one hM hw ha ha₀ hb hb₀ (by omega)
  have hs := block_succ hM hw ha ha₀ hb hb₀
  rw [show u.N.natDegree = m+2*m by omega, D_mul] at h₀
  rw [show u.N.natDegree-m = 2*m by omega, D_const] at h₁
  simp only [map_mul, map_add, map_sub] at h₀ h₁ hs
  have hy := geom_inv m (Y u) (Y_zero u)
  have cancel {a b : AdjoinRoot ((X : Polynomial ℝ)^m)}
      (h : a*cut m (Y u) = b*cut m (Y u)) : a = b := by
    simpa only [mul_assoc, hy, mul_one] using congrArg (· * cut m (geom m (Y u))) h
  induction q with
  | zero =>
    simp only [zero_add, pow_one]
    apply cancel
    linear_combination cut m (F u)*h₁ + cut m (C u.N.leadingCoeff⁻¹)*h₀
  | succ q ih =>
    have h : cut m (block m M (q+1+1))*cut m (F u) =
        cut m (block m M (q+1))*cut m (C u.N.leadingCoeff⁻¹) := by
      apply cancel
      simpa only [mul_assoc] using hs q
    rw [show q+1+2 = (q+2)+1 by omega, pow_succ' _ (q+2), ← mul_assoc, h,
      mul_right_comm, ih, pow_succ _ (q+1)]
    ring

private def Pos (m : ℕ) (P : Polynomial ℝ) : Prop := ∀ i < m, 0 < P.coeff i

private theorem pos_mul {P Q : Polynomial ℝ} (hp : Pos m P) (hq : Pos m Q) :
    Pos m (P*Q) := by
  intro i hi
  rw [prod_coeff]
  apply Finset.sum_pos
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact mul_pos (hp _ (by omega)) (hq _ (by omega))
  · exact ⟨0, Finset.mem_range.mpr (by omega)⟩

private theorem pos_pow_mul {P Q : Polynomial ℝ} (hp : Pos m P) (hq : Pos m Q) (n : ℕ) :
    Pos m (P^n * Q) := by
  induction n with
  | zero => simpa using hq
  | succ n ih => rw [pow_succ', mul_assoc]; exact pos_mul hp ih

private def lin (a : ℝ) := (1 : Polynomial ℝ) - C a*X

private theorem lin_reverse (a : ℝ) : (X-C a).reverse = lin a := by
  rw [reverse, natDegree_X_sub_C, reflect_sub, reflect_C]
  have h : reflect 1 (X : Polynomial ℝ) = 1 := by
    rw [← pow_one X, reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
  rw [h, pow_one]
  rfl

private theorem lin_D (a : ℝ) : D 1 (lin a) = 1 := by
  simp [D, lin]

private theorem lin_pos (a : ℝ) (ha : 0 < a) : Pos m (geom m (lin a)) := by
  have ht : geom m (lin a) = band m (fun i => a^i) := by
    simp [geom, lin, band, mul_pow]
  intro i hi
  rw [ht, band_coeff hi]
  exact pow_pos ha _

private def partialF (t : Finset (Fin m)) := (∏ i ∈ t, (X-C (u.L i))).reverse

/-- The first m Taylor terms of 1 / (1 - a X). -/
def reciprocal (m : ℕ) (a : ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range m, (C a * X)^j

private theorem reciprocal_eq (a : ℝ) : reciprocal m a = geom m (lin a) := by
  simp [reciprocal, geom, lin]

def H (t : Finset (Fin m)) := ∏ i ∈ t, reciprocal m (u.L i)
def J (t : Finset (Fin m)) := ∑ i ∈ t, reciprocal m (u.L i)

private theorem partial_inv (hL : ∀ i, 0 < u.L i) (t : Finset (Fin m)) (ht : t.Nonempty) :
    Pos m (H u t) ∧ Pos m (J u t) ∧
      cut m (partialF u t)*cut m (H u t) = 1 ∧
      cut m (D t.card (partialF u t))*cut m (H u t) = cut m (J u t) := by
  induction t using Finset.induction with
  | empty => simp at ht
  | @insert a s ha ih =>
    let l := lin (u.L a)
    let Z := geom m l
    have hz : Pos m Z := lin_pos _ (hL a)
    have hl : cut m l*cut m Z = 1 := geom_inv m l (by simp [l, lin])
    have hD : D 1 l = 1 := lin_D _
    rw [show H u (insert a s) = Z * H u s by
      simp [H, ha, Z, l, reciprocal_eq],
      show J u (insert a s) = Z + J u s by
      simp [J, ha, Z, l, reciprocal_eq]]
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      have he : partialF u (insert a ∅) = l := by simp [partialF, l, lin_reverse]
      rw [he, Finset.card_insert_of_not_mem ha, Finset.card_empty, zero_add, hD]
      simp only [H, J, Finset.sum_empty, Finset.prod_empty, mul_one, add_zero]
      exact ⟨hz, hz, hl, by simp⟩
    · obtain ⟨hH, hJ, hi, hj⟩ := ih h
      let H := H u s
      let J := J u s
      change Pos m (Z*H) ∧ Pos m (Z+J) ∧
        cut m (partialF u (insert a s))*cut m (Z*H) = 1 ∧
        cut m (D (insert a s).card (partialF u (insert a s)))*cut m (Z*H) = cut m (Z+J)
      change cut m (partialF u s)*cut m H = 1 at hi
      change cut m (D s.card (partialF u s))*cut m H = cut m J at hj
      have he : partialF u (insert a s) = l*partialF u s := by
        unfold partialF
        rw [Finset.prod_insert ha, reverse_mul_of_domain, lin_reverse]
      have hadd : Pos m (Z+J) := by
        intro i hi'
        rw [coeff_add]
        exact add_pos (hz i hi') (hJ i hi')
      refine ⟨pos_mul hz hH, hadd, ?_, ?_⟩
      · rw [he, map_mul, map_mul, mul_mul_mul_comm, hl, hi, one_mul]
      · rw [he, Finset.card_insert_of_not_mem ha, add_comm s.card 1, D_mul, hD, one_mul]
        simp only [map_mul, map_add]
        linear_combination cut m Z*hi + cut m (D s.card (partialF u s))*cut m H*hl + hj

private theorem far_inv (hm : 2 ≤ m) (hL : ∀ i, 0 < u.L i) :
    Pos m (H u Finset.univ) ∧ Pos m (J u Finset.univ) ∧
      cut m (F u)*cut m (H u Finset.univ) = 1 ∧
      cut m (D m (F u))*cut m (H u Finset.univ) = cut m (J u Finset.univ) := by
  simpa [partialF, F, far] using partial_inv u hL Finset.univ
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- The coefficient of degree r in the product in Lemma 2.2, without
the scalar prefactor. Only the first m Taylor terms are needed. -/
def auxCoeff (q r : ℕ) : ℝ :=
  ((H u Finset.univ)^q * (J u Finset.univ * J u Finset.univ)).coeff r

theorem auxCoeff_pos (hm : 2 ≤ m) (hL : ∀ i, 0 < u.L i) (q : ℕ) {r : ℕ} (hr : r < m) :
    0 < auxCoeff u q r := by
  obtain ⟨hH, hJ, _, _⟩ := far_inv u hm hL
  exact pos_pow_mul hH (pos_mul hJ hJ) q r hr

private theorem top_coeff (hm : 2 ≤ m) (hL : ∀ i, 0 < u.L i)
    (M : ℕ → Polynomial ℝ) (hw : ∀ k, m*(M k).natDegree ≤ k)
    (hv : ∀ k s, val (M k) s = moment (pencil u.N u.E s).roots k)
    (q : ℕ) {r : ℕ} (hr : r < m) :
    (block m M (q+1)*D m (F u)).coeff r =
      u.N.leadingCoeff⁻¹^(q+1)*auxCoeff u q r := by
  obtain ⟨_, _, hi, hj⟩ := far_inv u hm hL
  let H := H u Finset.univ
  let J := J u Finset.univ
  change cut m (F u) * cut m H = 1 at hi
  change cut m (D m (F u)) * cut m H = cut m J at hj
  have hL' : ∀ i, u.L i ≠ 0 := fun i => (hL i).ne'
  have h := block_identity u hm hL' M hw hv q
  have he : cut m (block m M (q+1)*D m (F u)) =
      cut m (C (u.N.leadingCoeff⁻¹^(q+1)) * (H^q*(J*J))) := by
    have h' : cut m (block m M (q+1)) =
        cut m (C u.N.leadingCoeff⁻¹)^(q+1)*cut m (D m (F u))*cut m H^(q+2) := by
      rw [← h, mul_assoc, ← mul_pow, hi, one_pow, mul_one]
    simp only [map_mul, map_pow, h', ← hj, pow_add]
    ring
  rw [cut_eq.mp he r hr, coeff_C_mul]
  rfl

private theorem trace_eq_sum (p : Polynomial ℝ) {n : ℕ} (hn : p.natDegree < n)
    (r : Multiset ℂ) :
    (r.map (val p)).sum = ∑ j ∈ Finset.range n, (p.coeff j : ℂ) * moment r j := by
  induction r using Multiset.induction_on with
  | empty => simp [moment]
  | cons x r ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    simp only [moment, Multiset.map_cons, Multiset.sum_cons, mul_add, Finset.sum_add_distrib]
    simp only [val, eval₂_eq_sum_range' _ hn, Complex.ofRealHom_eq_coe]

private def weighted (K : ℕ) := (far u).derivative * X^(K+1)

private theorem weighted_coeff {i : ℕ} (hi : i < m) (K : ℕ) :
    (weighted u K).coeff (m+K-i) = (D m (F u)).coeff i := by
  rw [weighted, show m+K-i = (m-1-i)+(K+1) by omega, coeff_mul_X_pow, coeff_derivative,
    ← Nat.cast_succ, show (m-1-i).succ = m-i by omega, show m-1-i+1 = m-i by omega,
    Nat.cast_sub hi.le, D_coeff, F, coeff_reverse, far_degree, revAt_le hi.le, mul_comm]

private theorem weighted_degree (hm : 0 < m) (K : ℕ) :
    (weighted u K).natDegree ≤ m+K := by
  have h := natDegree_derivative_le (far u)
  rw [far_degree] at h
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  omega


/- Extracting the top energy coefficient requires only the reversed
coefficients of the weight at distance less than m. -/
private theorem moment_coeff {p r : ℕ} (hr : r < m)
    (M : ℕ → Polynomial ℝ) (hw : ∀ k, m*(M k).natDegree ≤ k)
    (hv : ∀ k s, val (M k) s = moment (pencil u.N u.E s).roots k)
    (W : Polynomial ℝ) (hW : W.natDegree ≤ m*p+r) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ p ∧
      P.coeff p = (block m M p * W.reflect (m*p+r)).coeff r ∧
      ∀ s, val P s = ((pencil u.N u.E s).roots.map (val W)).sum := by
  let P := ∑ i ∈ Finset.range (m*p+(r+1)), C (W.coeff i) * M i
  refine ⟨P, ?_, ?_, fun s => ?_⟩
  · unfold P
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have h := Finset.mem_range.mp hj
    have hlt : j < m*(p+1) := by rw [Nat.mul_succ m p]; omega
    exact (natDegree_C_mul_le _ _).trans
      (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left ((hw j).trans_lt hlt)))
  · simp only [P, finset_sum_coeff, coeff_C_mul, prod_coeff]
    rw [remove_low _ (m*p) (r+1)]
    · apply Finset.sum_congr rfl
      intro j hj
      have h := Finset.mem_range.mp hj
      rw [block_coeff (by omega), coeff_reflect, revAt_le (by omega),
        show m*p+r-(r-j) = m*p+j by omega, mul_comm]
    · intro j hj
      rw [vanishes hw hj, mul_zero]
  · rw [trace_eq_sum W (n := m*p+(r+1)) (by omega)]
    simp only [val] at hv
    simp only [P, val, eval₂_finset_sum, eval₂_mul, eval₂_C, hv, Complex.ofRealHom_eq_coe]

private theorem weighted_trace {q r : ℕ} (hm : 2 ≤ m) (hr : r < m)
    (hL : ∀ i, 0 < u.L i) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ q+1 ∧
      P.coeff (q+1) = u.N.leadingCoeff⁻¹^(q+1)*auxCoeff u q r ∧
      ∀ s, val P s = ((pencil u.N u.E s).roots.map (val (weighted u (m*q+r)))).sum := by
  have hn := u.N_degree (by omega) (fun i => (hL i).ne')
  have hE := u.E_degree
  have hh (j : ℕ) := pencil_moment (N := u.N) (E := u.E) (m := m) (by omega) (by omega) j
  choose M hw hv using hh
  let W := weighted u (m*q+r)
  have he : m*(q+1)+r = m+(m*q+r) := by rw [Nat.mul_succ]; omega
  obtain ⟨P, hP, hc, hp⟩ := moment_coeff u (p := q+1) hr M hw hv W
    (by rw [he]; exact weighted_degree u (by omega) _)
  have hrev : cut m (W.reflect (m*(q+1)+r)) = cut m (D m (F u)) := by
    apply cut_eq.mpr
    intro i hi
    rw [coeff_reflect, he, revAt_le (by omega)]
    exact weighted_coeff u hi _
  have heq : cut m (block m M (q+1) * W.reflect (m*(q+1)+r)) =
      cut m (block m M (q+1)*D m (F u)) := by rw [map_mul, map_mul, hrev]
  refine ⟨P, hP, ?_, hp⟩
  rw [hc, cut_eq.mp heq r hr, top_coeff u hm hL M hw hv q hr]

/-- Cancellation of the apparent cubic term after two divisions by E. -/
private theorem block_step (hm : 2 ≤ m) (hL : ∀ i, 0 < u.L i)
    (M : ℕ → Polynomial ℝ) (hw : ∀ k, m*(M k).natDegree ≤ k)
    (hv : ∀ k s, val (M k) s = moment (pencil u.N u.E s).roots k) :
    cut m (block m M 2 * C u.N.leadingCoeff * F u) = cut m (block m M 1) := by
  obtain ⟨_, _, hu, _⟩ := far_inv u hm hL
  have hL' : ∀ i, u.L i ≠ 0 := fun i => (hL i).ne'
  have h₁ := block_identity u hm hL' M hw hv 0
  have h₂ := block_identity u hm hL' M hw hv 1
  simp only [Nat.zero_add, Nat.reduceAdd, pow_one] at h₁ h₂
  have hc : cut m (C u.N.leadingCoeff) * cut m (C u.N.leadingCoeff⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ (lead_ne u (by omega) hL'), map_one, map_one]
  have he : cut m (block m M 2 * C u.N.leadingCoeff * F u)*cut m (F u)^2 =
      cut m (block m M 1)*cut m (F u)^2 := by
    rw [map_mul, map_mul]
    linear_combination cut m (C u.N.leadingCoeff)*h₂ - h₁ +
      cut m (C u.N.leadingCoeff⁻¹)*cut m (D m (F u))*hc
  have hs (a : AdjoinRoot ((X : Polynomial ℝ)^m)) :
      a*cut m (F u)^2*cut m (H u Finset.univ)^2 = a := by
    rw [mul_assoc, ← mul_pow, hu, one_pow, mul_one]
  exact (hs _).symm.trans ((congrArg (· * cut m (H u Finset.univ)^2) he).trans (hs _))

/-- In the decomposition A = G E + B N the high coefficients of G
come entirely from cancelling the far factor in B N. -/
private theorem reverse_cancel (hm : 2 ≤ m) (hL : ∀ i, u.L i ≠ 0)
    {A G B : Polynomial ℝ} (h : A = G*u.E + B*u.N)
    (hA : A.natDegree < 4*m) (hB : B.natDegree < 2*m) :
    cut m (G.reflect (3*m-1) + C u.N.leadingCoeff * (F u * B.reflect (2*m-1))) = 0 := by
  let L := G + C u.N.leadingCoeff * (far u * B)
  have he : L*u.E = A - B*near u := by
    unfold L
    rw [h, N_lead u (by omega) hL, N_split u hL]
    unfold scale
    ring
  have hlow : L.natDegree < 2*m := by
    by_cases hz : L = 0
    · simp [hz, show 0 < m by omega]
    have hd := natDegree_sub_le A (B*near u)
    have hmul : (B*near u).natDegree ≤ B.natDegree + (near u).natDegree := natDegree_mul_le
    have ht := near_degree u (by omega)
    rw [← he, natDegree_mul hz (E_monic u).ne_zero, u.E_degree] at hd
    omega
  have hrev : L.reflect (3*m-1) =
      G.reflect (3*m-1) + C u.N.leadingCoeff * (F u * B.reflect (2*m-1)) := by
    unfold L F reverse
    rw [reflect_add, reflect_C_mul, far_degree, show 3*m-1 = m+(2*m-1) by omega,
      reflect_mul _ _ (far_degree u).le (show B.natDegree ≤ 2*m-1 by omega)]
  rw [← hrev, ← map_zero (cut m)]
  apply cut_eq.mpr
  intro i hi
  rw [coeff_reflect, revAt_le (by omega), coeff_eq_zero_of_natDegree_lt (by omega), coeff_zero]

/-- The sum of the two energy-dependent polynomial traces has degree
at most two. Each summand on its own could have degree three. -/
private theorem cancel_trace (hm : 2 ≤ m) (hL : ∀ i, 0 < u.L i)
    {A G B : Polynomial ℝ} (h : A = G*u.E + B*u.N)
    (hA : A.natDegree < 4*m) (hG : G.natDegree < 3*m) (hB : B.natDegree < 2*m) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 2 ∧
      ∀ s, val P s = s*((pencil u.N u.E s).roots.map (val G)).sum +
        s^2*((pencil u.N u.E s).roots.map (val B)).sum := by
  have hL' : ∀ i, u.L i ≠ 0 := fun i => (hL i).ne'
  have hn := u.N_degree (by omega) hL'
  have hE := u.E_degree
  have hh (j : ℕ) := pencil_moment (N := u.N) (E := u.E) (m := m) (by omega) (by omega) j
  choose M hw hv using hh
  have hl : m-1 < m := by omega
  obtain ⟨S, dS, cS, eS⟩ := moment_coeff u (p := 2) hl M hw hv G (by omega)
  obtain ⟨T, dT, cT, eT⟩ := moment_coeff u (p := 1) hl M hw hv B (by omega)
  rw [show m*2+(m-1) = 3*m-1 by omega] at cS
  rw [show m*1+(m-1) = 2*m-1 by omega] at cT
  have hr := reverse_cancel u hm hL' h hA hB
  have hb := block_step u hm hL M hw hv
  have he : cut m (block m M 2 * G.reflect (3*m-1) + block m M 1 * B.reflect (2*m-1)) =
      cut m 0 := by
    simp only [map_add, map_mul, map_zero] at hr hb ⊢
    rw [← hb]
    linear_combination cut m (block m M 2) * hr
  have hc : (S+X*T).coeff 2 = 0 := by
    rw [coeff_add, coeff_X_mul, cS, cT, ← coeff_add, cut_eq.mp he _ hl, coeff_zero]
  have hd : (S+X*T).natDegree ≤ 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rcases eq_or_lt_of_le (show 2 ≤ j by omega) with rfl|hj'
    · exact hc
    have hmul : (X*T).natDegree ≤ 1+T.natDegree := by
      simpa using (natDegree_mul_le (p := X) (q := T))
    exact coeff_eq_zero_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (by omega))
  refine ⟨X*(S+X*T), ?_, fun s => ?_⟩
  · apply natDegree_mul_le.trans
    rw [natDegree_X]
    omega
  · simp only [val] at eS eT ⊢
    rw [eval₂_mul, eval₂_add, eval₂_mul, eval₂_X, eS, eT]
    ring

private def polePart (K : ℕ) :=
  ((near u).derivative*u.E - near u*u.E.derivative)*X^(K+1)

private theorem pole_trace {q r : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (hr : r < m)
    (hL : ∀ i, 0 < u.L i) (hc : IsCoprime u.N u.E) :
    ∃ R : Polynomial ℝ, R.natDegree ≤ q ∧
      ∀ s, val R s = Sextic.Trace.trace u.N u.E (polePart u (m*q+r)) s := by
  have hn := near_degree u (by omega)
  have he := u.E_degree
  have hn' := natDegree_derivative_le (near u)
  have he' := natDegree_derivative_le u.E
  have hnear :
      ((near u).derivative * u.E - near u * u.E.derivative).natDegree ≤ 4*m-1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le <;> apply natDegree_mul_le.trans <;> omega
  have hR : (polePart u (m*q+r)).natDegree ≤ 4*m+m*q+r := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    omega
  have hN := u.N_degree (by omega) (fun i => (hL i).ne')
  have he₂ : (u.E^2).natDegree = 4*m := by rw [natDegree_pow, he]; omega
  obtain ⟨Q, A, hF, hA, hQ⟩ := decompose (E := u.E^2) (by omega) hc.pow_right
    (polePart u (m*q+r))
  obtain ⟨G, B, hA', hB, hG⟩ := decompose (by omega) hc A
  obtain ⟨S, hS, eS⟩ := pencil_trace_poly (N := u.N) (E := u.E) (m := m)
    (by omega) (by omega) Q
  have hmul : m*(q+1) = m*q+m := Nat.mul_succ ..
  have h₃ : 3*m ≤ m*(q+1) := by nlinarith
  have hs : S.natDegree ≤ q :=
    Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (show m*S.natDegree < m*(q+1) by omega))
  obtain ⟨T, hT, eT⟩ := cancel_trace u hm hL hA' (by omega) (by omega) (by omega)
  refine ⟨S+T, (natDegree_add_le _ _).trans (max_le hs (hT.trans hq)), fun s => ?_⟩
  simp only [val] at eS eT ⊢
  rw [eval₂_add, eS, eT]
  unfold Sextic.Trace.trace
  rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_add,
    ← Multiset.sum_map_add]
  refine congrArg _ (Multiset.map_congr rfl ?_)
  intro t ht
  obtain ⟨htn, hte⟩ := pencil_root hc ht
  simp only [val] at htn hte
  simp only [val, hF, hA', eval₂_add, eval₂_mul, eval₂_pow, htn]
  field_simp [hte]
  ring

private theorem combine {K : ℕ} (hm : 2 ≤ m) (hL : ∀ i, u.L i ≠ 0)
    (hc : IsCoprime u.N u.E) {P R : Polynomial ℝ}
    (hp : ∀ s, val P s = ((pencil u.N u.E s).roots.map (val (weighted u K))).sum)
    (hr : ∀ s, val R s = Sextic.Trace.trace u.N u.E (polePart u K) s) :
    u.CompleteTrace K (C u.N.leadingCoeff * P + R) := by
  intro s
  simp only [val] at hp hr ⊢
  simp only [eval₂_add, eval₂_mul, eval₂_C, hp, hr, Sextic.Trace.trace]
  rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_add]
  refine congrArg _ (Multiset.map_congr rfl ?_)
  intro t ht
  have he := (pencil_root hc ht).2
  simp only [val] at he
  simp only [Scales.measure, U_split u (by omega) hL, polePart, weighted, val,
    eval₂_sub, eval₂_mul, eval₂_C, eval₂_add, eval₂_X, eval₂_pow]
  field_simp [he]
  ring


/-- Formula for the leading coefficient, including all residue classes
of the exponent modulo m. No assumption on the parity of k is needed. -/
theorem completeTrace_formula {k : ℕ} (hm : 2 ≤ m) (he : Even m)
    (hL : ∀ i, 0 < u.L i) (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2)
    (hk : 2*m ≤ k) :
    ∃ P : Polynomial ℝ, u.CompleteTrace k P ∧ P.natDegree = k/m+1 ∧
      P.leadingCoeff = (Turning.leading u)⁻¹^(k/m)*auxCoeff u (k/m) (k%m) ∧
      0 < P.leadingCoeff := by
  have hl : ∀ i, u.L i ≠ 0 := fun i => (hL i).ne'
  have hc := u.coprime hp hd
  have hq : 2 ≤ k/m := (Nat.le_div_iff_mul_le (by omega)).mpr hk
  have hr : k%m < m := Nat.mod_lt _ (by omega)
  obtain ⟨P, dp, cp, ep⟩ := weighted_trace u (q := k/m) hm hr hL
  obtain ⟨R, dr, er⟩ := pole_trace u hm hq hr hL hc
  rw [Nat.div_add_mod] at ep er
  let c := Turning.leading u
  have hpos : 0 < c := Turning.leading_pos u he hL
  have hn : u.N.leadingCoeff = c := N_lead u (by omega) hl
  let T := C u.N.leadingCoeff * P + R
  have htop : T.coeff (k/m+1) = c⁻¹^(k/m)*auxCoeff u (k/m) (k%m) := by
    unfold T
    rw [coeff_add, coeff_C_mul, cp,
      show R.coeff (k/m+1) = 0 from coeff_eq_zero_of_natDegree_lt (by omega), add_zero,
      hn, pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  have ht : 0 < T.coeff (k/m+1) := by
    rw [htop]
    exact mul_pos (pow_pos (inv_pos.mpr hpos) _) (auxCoeff_pos u hm hL _ hr)
  have hdeg : T.natDegree = k/m+1 := by
    apply le_antisymm _ (le_natDegree_of_ne_zero ht.ne')
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans dp) (by omega)
  refine ⟨T, combine u hm hl hc ep er, hdeg, ?_⟩
  rw [← coeff_natDegree, hdeg]
  exact ⟨htop, ht⟩

end Sextic.TraceExtra

namespace Sextic

/-- Lemma 2.2. The unique polynomial representing the complete trace
over the complex pencil roots has exact degree 1 + ⌊k/m⌋ and positive
leading coefficient. -/
theorem lemma_2_2 {m k : ℕ} (u : Scales m) (hm : 2 ≤ m) (he : Even m)
    (hL : ∀ i, 0 < u.L i) (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2)
    (hk : 2*m ≤ k) :
    ∃! P : Polynomial ℝ, u.CompleteTrace k P ∧ P.natDegree = k/m+1 ∧
      0 < P.leadingCoeff := by
  obtain ⟨P, hP, hdeg, _, hc⟩ := TraceExtra.completeTrace_formula u hm he hL hp hd hk
  exact ⟨P, ⟨hP, hdeg, hc⟩, fun _ hQ => TraceExtra.completeTrace_unique u hQ.1 hP⟩

theorem completeTrace_degree_pos {m k : ℕ} (u : Scales m) (hm : 2 ≤ m) (he : Even m)
    (hL : ∀ i, 0 < u.L i) (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2)
    (hk : 2*m ≤ k) {P : Polynomial ℝ} (hP : u.CompleteTrace k P) :
    P.natDegree = k/m+1 ∧ 0 < P.leadingCoeff := by
  obtain ⟨T, hT, _⟩ := lemma_2_2 u hm he hL hp hd hk
  rw [TraceExtra.completeTrace_unique u hP hT.1]
  exact hT.2

/-- The exponent used for the sextic lower bound. -/
theorem completeTrace_selected {m : ℕ} (u : Scales m) (hm : 2 ≤ m) (he : Even m)
    (hL : ∀ i, 0 < u.L i) (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2)
    {P : Polynomial ℝ} (hP : u.CompleteTrace (m^2+1) P) :
    P.natDegree = m+1 ∧ 0 < P.leadingCoeff := by
  have h := completeTrace_degree_pos u hm he hL hp hd (by nlinarith) hP
  rwa [pow_two, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt (by omega : 1 < m),
    add_zero] at h

end Sextic
