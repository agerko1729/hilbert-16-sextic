module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Newton sums on a rational fibre, counting multiplicity

Deleting one root from the factorization gives a polynomial of degree d−1.
The sum of these polynomials with weights r^k has leading coefficient the kth
power sum. Multiplying by X and subtracting a multiple of the original
polynomial gives the next weighted sum.
-/

noncomputable section

namespace Sextic.Trace

open Polynomial

def factors (r : Multiset ℂ) : Polynomial ℂ := (r.map fun t => X - C t).prod

def moment (r : Multiset ℂ) (k : ℕ) : ℂ := (r.map fun t => t^k).sum

def momentPoly (r : Multiset ℂ) (k : ℕ) : Polynomial ℂ :=
  (r.map fun t => C (t^k) * factors (r.erase t)).sum

theorem momentPoly_zero (r : Multiset ℂ) :
    momentPoly r 0 = derivative (factors r) := by
  simp [momentPoly, factors, derivative_prod]

private theorem factors_erase {r : Multiset ℂ} {t : ℂ} (ht : t ∈ r) :
    (X - C t) * factors (r.erase t) = factors r := by
  conv_rhs => rw [← Multiset.cons_erase ht]
  simp [factors]

theorem momentPoly_coeff (r : Multiset ℂ) (k : ℕ) :
    (momentPoly r k).coeff (r.card-1) = moment r k := by
  unfold momentPoly moment
  rw [← lcoeff_apply, map_multiset_sum, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl ?_)
  intro x hx
  have hd : (factors (r.erase x)).natDegree = r.card-1 := by
    rw [factors, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_erase_of_mem hx]
    rfl
  have hm : (factors (r.erase x)).Monic := monic_multisetProd_X_sub_C _
  simp only [Function.comp_apply, lcoeff_apply, coeff_C_mul, ← hd, hm.coeff_natDegree, mul_one]

theorem momentPoly_succ (r : Multiset ℂ) (k : ℕ) :
    momentPoly r (k+1) = X * momentPoly r k - C (moment r k) * factors r := by
  unfold momentPoly moment
  rw [map_multiset_sum, Multiset.map_map, ← Multiset.sum_map_mul_left,
    ← Multiset.sum_map_mul_right, ← Multiset.sum_map_sub]
  refine congrArg _ (Multiset.map_congr rfl ?_)
  intro x hx
  simp only [Function.comp_apply, pow_succ, map_mul, ← factors_erase hx]
  ring

/-- Evaluate a real polynomial at a complex number. -/
abbrev val (p : Polynomial ℝ) (z : ℂ) : ℂ := p.eval₂ Complex.ofRealHom z

/-- A function of energy is a real polynomial of weighted degree ≤ k. -/
def Rep (m k : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ p : Polynomial ℝ, m*p.natDegree ≤ k ∧ ∀ z, val p z = f z

namespace Rep

variable {m i j k : ℕ} {f g : ℂ → ℂ}

theorem weaken (h : Rep m i f) (hk : i ≤ k) : Rep m k f := by
  obtain ⟨p, hp, he⟩ := h
  exact ⟨p, hp.trans hk, he⟩

theorem congr (h : Rep m i f) (hk : ∀ z, f z = g z) : Rep m i g := by
  rw [funext hk] at h
  exact h

theorem const (m k : ℕ) (a : ℝ) : Rep m k (fun _ => (a : ℂ)) :=
  ⟨C a, by simp, by simp [val]⟩

theorem energy (m : ℕ) : Rep m m (fun z => z) :=
  ⟨X, by simp, by simp [val]⟩

theorem mul (h : Rep m i f) (h' : Rep m j g) : Rep m (i+j) (fun z => f z * g z) := by
  obtain ⟨p, hp, ep⟩ := h
  obtain ⟨q, hq, eq⟩ := h'
  refine ⟨p*q, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left _ natDegree_mul_le).trans (by rw [mul_add]; omega)
  · intro z
    dsimp only []
    rw [← ep, ← eq]
    exact eval₂_mul ..

theorem smul (a : ℝ) (h : Rep m i f) : Rep m i (fun z => (a : ℂ) * f z) := by
  simpa using (const m 0 a).mul h

theorem add (h : Rep m i f) (h' : Rep m i g) : Rep m i (fun z => f z + g z) := by
  obtain ⟨p, hp, ep⟩ := h
  obtain ⟨q, hq, eq⟩ := h'
  refine ⟨p+q, ?_, ?_⟩
  · apply (Nat.mul_le_mul_left _ (natDegree_add_le _ _)).trans
    rcases le_total p.natDegree q.natDegree with ht|ht
    · rwa [max_eq_right ht]
    · rwa [max_eq_left ht]
  · intro z
    dsimp only []
    rw [← ep, ← eq]
    exact eval₂_add ..

theorem sub (h : Rep m i f) (h' : Rep m i g) : Rep m i (fun z => f z - g z) := by
  simpa [sub_eq_add_neg] using h.add (smul (-1) h')

end Rep

/-- Weighted Newton sums. A coefficient at position j of the monic polynomial
has weight at most d−j. The same bound propagated through the recurrence
allows at most one degree in the energy per m powers of the root. -/
theorem moment_rep {m d : ℕ} (hd : 0 < d) (r : ℂ → Multiset ℂ)
    (hc : ∀ s, (r s).card = d)
    (h : ∀ j ≤ d, Rep m (d-j) (fun s => (factors (r s)).coeff j)) (k : ℕ) :
    Rep m k (fun s => moment (r s) k) := by
  have top (n : ℕ) (ht : Rep m (d-1-(d-1)+n)
      (fun s => (momentPoly (r s) n).coeff (d-1))) :
      Rep m n (fun s => moment (r s) n) := by
    rw [Nat.sub_self, zero_add] at ht
    apply ht.congr
    intro s
    rw [← hc s, momentPoly_coeff]
  apply top
  suffices hh : ∀ j < d, Rep m (d-1-j+k) (fun s => (momentPoly (r s) k).coeff j) by
    exact hh (d-1) (by omega)
  induction k with
  | zero =>
    intro j hj
    have h' := Rep.smul ((j+1 : ℕ) : ℝ) (h (j+1) (by omega))
    apply (h'.weaken (k := d-1-j+0) (by omega)).congr
    intro s
    simp [momentPoly_zero, coeff_derivative, mul_comm]
  | succ k ih =>
    intro j hj
    have ht := top k (ih (d-1) (by omega))
    have hsub : Rep m (d-1-j+(k+1)) (fun s => moment (r s) k * (factors (r s)).coeff j) :=
      (ht.mul (h j hj.le)).weaken (by omega)
    have hshift : Rep m (d-1-j+(k+1)) (fun s => (X * momentPoly (r s) k).coeff j) := by
      cases j with
      | zero => simpa only [coeff_X_mul_zero, Complex.ofReal_zero] using
          Rep.const m (d-1-0+(k+1)) 0
      | succ j =>
        simp only [coeff_X_mul]
        exact (ih j (by omega)).weaken (by omega)
    simpa only [momentPoly_succ, coeff_sub, coeff_C_mul] using hshift.sub hsub

def pencil (N E : Polynomial ℝ) (s : ℂ) : Polynomial ℂ :=
  N.map Complex.ofRealHom - C s * E.map Complex.ofRealHom

theorem pencil_coeff (N E : Polynomial ℝ) (s : ℂ) (j : ℕ) :
    (pencil N E s).coeff j = (N.coeff j : ℂ) - s * (E.coeff j : ℂ) := by
  simp [pencil]

theorem pencil_degree {N E : Polynomial ℝ} (h : E.natDegree < N.natDegree) (s : ℂ) :
    (pencil N E s).natDegree = N.natDegree := by
  have hl := (@natDegree_C_mul_le ℂ _ s (E.map Complex.ofRealHom)).trans natDegree_map_le
  unfold pencil
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_map]
  rw [natDegree_map]
  exact hl.trans_lt h

theorem pencil_lead {N E : Polynomial ℝ} (h : E.natDegree < N.natDegree) (s : ℂ) :
    (pencil N E s).leadingCoeff = (N.leadingCoeff : ℂ) := by
  rw [← coeff_natDegree, pencil_degree h, pencil_coeff, coeff_eq_zero_of_natDegree_lt h]
  simp

theorem pencil_moment {N E : Polynomial ℝ} {m : ℕ} (hm : 0 < m)
    (hd : E.natDegree + m ≤ N.natDegree) (k : ℕ) :
    Rep m k (fun s => moment (pencil N E s).roots k) := by
  have hlt : E.natDegree < N.natDegree := by omega
  have hn : N ≠ 0 := by intro h; simp [h] at hlt
  have hl : (N.leadingCoeff : ℂ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hn
  apply moment_rep (d := N.natDegree) (by omega)
  · intro s
    rw [← pencil_degree hlt s]
    exact splits_iff_card_roots.mp (IsAlgClosed.splits _)
  intro j hj
  have he : Rep m (N.natDegree-j) (fun s => s * (E.coeff j : ℂ)) := by
    by_cases hj' : j ≤ E.natDegree
    · exact ((Rep.energy m).mul (Rep.const m 0 (E.coeff j))).weaken (by omega)
    · simp only [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hj'), Complex.ofReal_zero,
        mul_zero]
      exact Rep.const m _ 0
  have hcoeff := (Rep.const m (N.natDegree-j) (N.coeff j)).sub he
  apply (Rep.smul N.leadingCoeff⁻¹ hcoeff).congr
  intro s
  have hf := (IsAlgClosed.splits (pencil N E s)).eq_prod_roots
  have hfc := congrArg (fun p : Polynomial ℂ => p.coeff j) hf
  rw [coeff_C_mul, pencil_lead hlt, pencil_coeff] at hfc
  simp only [Complex.ofReal_inv, hfc, ← mul_assoc, inv_mul_cancel₀ hl, one_mul, factors]

private theorem trace_eq_poly (p : Polynomial ℝ) (r : Multiset ℂ) :
    (r.map (val p)).sum = ∑ j ∈ p.support, (p.coeff j : ℂ) * moment r j := by
  induction r using Multiset.induction_on with
  | empty => simp [moment]
  | cons x r ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    simp only [moment, Multiset.map_cons, Multiset.sum_cons, mul_add, Finset.sum_add_distrib]
    simp [val, eval₂_eq_sum, Polynomial.sum]

private theorem Rep.sum {ι : Type*} {m k : ℕ} {f : ι → ℂ → ℂ} (s : Finset ι)
    (h : ∀ i ∈ s, Rep m k (f i)) : Rep m k (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Rep.const m k 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem pencil_trace_poly {N E : Polynomial ℝ} {m : ℕ} (hm : 0 < m)
    (hd : E.natDegree + m ≤ N.natDegree) (p : Polynomial ℝ) :
    Rep m p.natDegree (fun s => ((pencil N E s).roots.map (val p)).sum) := by
  simp_rw [trace_eq_poly]
  apply Rep.sum
  intro j hj
  exact (Rep.smul (p.coeff j) (pencil_moment hm hd j)).weaken (le_natDegree_of_mem_supp j hj)

/-- Reduce a Bézout coefficient modulo the denominator. -/
theorem decompose {N E : Polynomial ℝ} (he : 0 < E.natDegree) (hc : IsCoprime N E)
    (F : Polynomial ℝ) :
    ∃ Q A : Polynomial ℝ, F = Q*E + A*N ∧ A.natDegree < E.natDegree ∧
      Q.natDegree ≤ max (F.natDegree-E.natDegree) (N.natDegree-1) := by
  obtain ⟨u, v, huv⟩ := hc
  let A := (F*u) % E
  let Q := F*v + (F*u) / E * N
  have hA : A.natDegree < E.natDegree := natDegree_mod_lt _ he.ne'
  have hF : F = Q*E + A*N := by
    dsimp only [Q, A]
    calc
      F = F*(u*N + v*E) := by rw [huv, mul_one]
      _ = F*v*E + (F*u)*N := by ring
      _ = _ := by
        nth_rw 1 [← EuclideanDomain.mod_add_div (F*u) E]
        ring
  refine ⟨Q, A, hF, hA, ?_⟩
  by_cases hz : Q = 0
  · simp [hz]
  have he' : E ≠ 0 := by intro e; simp [e] at he
  have hQ : (Q*E).natDegree ≤ max F.natDegree (A*N).natDegree := by
    rw [show Q*E = F-A*N by rw [hF]; ring]
    exact natDegree_sub_le _ _
  rw [natDegree_mul hz he'] at hQ
  have hn : (A*N).natDegree ≤ A.natDegree + N.natDegree := natDegree_mul_le
  omega

theorem pencil_root {N E : Polynomial ℝ} (h : IsCoprime N E) {s t : ℂ}
    (ht : t ∈ (pencil N E s).roots) :
    val N t = s * val E t ∧ val E t ≠ 0 := by
  have hx := isRoot_of_mem_roots ht
  simp only [IsRoot, pencil, eval_sub, eval_mul, eval_C, eval_map, sub_eq_zero] at hx
  change val N t = s * val E t at hx
  refine ⟨hx, ?_⟩
  intro hE
  obtain ⟨u, v, huv⟩ := h
  have hN : val N t = 0 := hx.trans (by rw [hE, mul_zero])
  have heq := congrArg (fun p => val p t) huv
  simp only [val] at hN hE heq
  simp only [eval₂_mul, eval₂_add, eval₂_one, hN, hE, mul_zero, zero_add, zero_ne_one] at heq

/-- The sum is over all complex roots, with algebraic multiplicity. -/
def trace (N E F : Polynomial ℝ) (s : ℂ) : ℂ :=
  ((pencil N E s).roots.map fun t => val F t / val E t ^ 2).sum

/-- Two divisions reduce a rational trace to ordinary Newton sums.
The weight estimate alone suffices in the parameter range of the construction. -/
theorem trace_rep {N E : Polynomial ℝ} {m : ℕ} (hm : 0 < m)
    (hn : N.natDegree = 3*m) (he : E.natDegree = 2*m) (hc : IsCoprime N E)
    (F : Polynomial ℝ) :
    Rep m (max (F.natDegree-4*m) (4*m-1)) (trace N E F) := by
  have he₂ : (E^2).natDegree = 4*m := by rw [natDegree_pow, he]; omega
  obtain ⟨Q, A, hF, hA, hQ⟩ := decompose (E := E^2) (by omega) hc.pow_right F
  obtain ⟨H, B, hA', hB, hH⟩ := decompose (by omega) hc A
  have hd : E.natDegree + m ≤ N.natDegree := by omega
  let k := max (F.natDegree-4*m) (4*m-1)
  have q := (pencil_trace_poly hm hd Q).weaken (k := k) (by dsimp [k]; omega)
  have h := ((Rep.energy m).mul (pencil_trace_poly hm hd H)).weaken
    (k := k) (by dsimp [k]; omega)
  have b := (((Rep.energy m).mul (Rep.energy m)).mul (pencil_trace_poly hm hd B)).weaken
    (k := k) (by dsimp [k]; omega)
  apply ((q.add h).add b).congr
  intro s
  unfold trace
  rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_add,
    ← Multiset.sum_map_add]
  refine congrArg _ (Multiset.map_congr rfl ?_)
  intro t ht
  obtain ⟨htn, hte⟩ := pencil_root hc ht
  simp only [val] at htn hte
  simp only [val, hF, hA', eval₂_add, eval₂_mul, eval₂_pow, htn]
  field_simp [hte]
  ring

/-- In particular, (4)'s required bound m+1 holds on the whole complex energy
plane. No simplicity assumption or choice of branches is used. -/
theorem trace_degree {N E U : Polynomial ℝ} {m K : ℕ} (hm : 2 ≤ m)
    (hK : K ≤ m^2+1) (hn : N.natDegree = 3*m) (he : E.natDegree = 2*m)
    (hu : U.natDegree ≤ 5*m-1) (hc : IsCoprime N E) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ m+1 ∧
      ∀ s, val P s = trace N E (U * X^(K+1)) s := by
  have hF : (U * X^(K+1)).natDegree ≤ 5*m + K := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    omega
  obtain ⟨P, hp, h⟩ := trace_rep (by omega) hn he hc (U * X^(K+1))
  refine ⟨P, ?_, h⟩
  have h₁ : m^2+m+1 < m*(m+2) := by nlinarith
  have h₂ : 4*m ≤ m*(m+2) := by nlinarith
  have h₃ : m*P.natDegree < m*(m+2) := by omega
  nlinarith

end Sextic.Trace
