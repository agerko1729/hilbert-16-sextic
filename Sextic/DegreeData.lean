module

public import Sextic.DegreeTrace
public import Sextic.DegreeClearing
public import Sextic.Scales
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

/-!
# Numerator and denominator of (1)

The factorization exposes both the exact degrees and explicit Bézout
certificates. The construction also supplies the input data for (6).
-/

noncomputable section

namespace Sextic.Scales

open Polynomial Trace
open Finset hiding val

variable {m : ℕ} (u : Scales m)

def poleFactor (i : Fin m) : Polynomial ℝ := X^2 + C (u.p2 i)
def poleNum (i : Fin m) : Polynomial ℝ := C (u.p2 i) + C (u.A i) * X
def farFactor (i : Fin m) : Polynomial ℝ := 1 - C (u.L i)⁻¹ * X
def rest (i : Fin m) : Polynomial ℝ := ∏ j ∈ univ.erase i, u.poleFactor j
def E : Polynomial ℝ := ∏ i, u.poleFactor i
def N : Polynomial ℝ := (∑ i, u.poleNum i * u.rest i) + ((∏ i, u.farFactor i) - 1)*u.E
def U : Polynomial ℝ := u.N.derivative * u.E - u.N * u.E.derivative

theorem poleFactor_mul_rest (i : Fin m) : u.poleFactor i * u.rest i = u.E :=
  mul_prod_erase _ _ (mem_univ i)

theorem E_pos (hp : ∀ i, 0 < u.p2 i) (t : ℝ) : 0 < u.E.eval t := by
  simp only [E, eval_prod, poleFactor, eval_add, eval_pow, eval_X, eval_C]
  exact prod_pos fun i _ => add_pos_of_nonneg_of_pos (sq_nonneg _) (hp i)

@[simp] theorem degree_pole (i : Fin m) : (u.poleFactor i).natDegree = 2 :=
  natDegree_X_pow_add_C

private theorem pole_ne (i : Fin m) : u.poleFactor i ≠ 0 := by
  intro h
  have hd := u.degree_pole i
  simp [h] at hd

@[simp] theorem E_degree : u.E.natDegree = 2*m := by
  unfold E
  rw [natDegree_prod _ _ (fun i _ => u.pole_ne i)]
  simp [mul_comm]

theorem degree_poleNum (i : Fin m) : (u.poleNum i).natDegree ≤ 1 := by
  unfold poleNum
  apply (natDegree_add_le _ _).trans
  exact max_le (by simp) ((natDegree_C_mul_le _ _).trans_eq natDegree_X)

theorem deg_far {i : Fin m} (hi : u.L i ≠ 0) : (u.farFactor i).natDegree = 1 := by
  have h := natDegree_C_mul_X _ (inv_ne_zero hi)
  unfold farFactor
  rw [natDegree_sub_eq_right_of_natDegree_lt, h]
  rw [h, natDegree_one]
  decide

theorem N_degree (hm : 0 < m) (hL : ∀ i, u.L i ≠ 0) : u.N.natDegree = 3*m := by
  have hd (i : Fin m) := u.deg_far (hL i)
  have hn (i : Fin m) : u.farFactor i ≠ 0 := by
    intro h
    have h' := hd i
    simp [h] at h'
  have hprod : (∏ i, u.farFactor i).natDegree = m := by
    rw [natDegree_prod _ _ (fun i _ => hn i)]
    simp [hd]
  have hsub : ((∏ i, u.farFactor i) - 1).natDegree = m := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa [hprod]), hprod]
  have hsub' : (∏ i, u.farFactor i) - 1 ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hsub
    omega
  have he' : u.E ≠ 0 := by
    intro he
    have h := u.E_degree
    rw [he, natDegree_zero] at h
    omega
  have hfar : (((∏ i, u.farFactor i) - 1)*u.E).natDegree = 3*m := by
    rw [natDegree_mul hsub' he', hsub, u.E_degree]
    omega
  have hnear : (∑ i, u.poleNum i * u.rest i).natDegree ≤ 2*m-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hr : (u.rest i).natDegree = (m-1)*2 := by
      unfold rest
      rw [natDegree_prod _ _ (fun j _ => u.pole_ne j)]
      simp
    have hnum := u.degree_poleNum i
    apply natDegree_mul_le.trans
    omega
  unfold N
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega), hfar]

theorem U_degree (hm : 0 < m) (hL : ∀ i, u.L i ≠ 0) : u.U.natDegree ≤ 5*m-1 := by
  have n := u.N_degree hm hL
  have e := u.E_degree
  have n' := natDegree_derivative_le u.N
  have e' := natDegree_derivative_le u.E
  unfold U
  apply (natDegree_sub_le _ _).trans
  apply max_le <;> apply natDegree_mul_le.trans <;> omega

private lemma coprime_of_const {x y a b : Polynomial ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : a*x+b*y = C c) : IsCoprime x y := by
  refine ⟨C c⁻¹*a, C c⁻¹*b, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← map_mul, inv_mul_cancel₀ hc, map_one]

theorem coprime_poleNum (i : Fin m) (hp : 0 < u.p2 i) :
    IsCoprime (u.poleNum i) (u.poleFactor i) := by
  have hc : 0 < u.p2 i ^ 2 + u.A i ^ 2 * u.p2 i := by positivity
  apply coprime_of_const (a := C (u.p2 i) - C (u.A i)*X) (b := C (u.A i)^2) hc.ne'
  simp only [poleNum, poleFactor, map_add, map_mul, map_pow]
  ring

theorem coprime_poleFactor {i j : Fin m} (h : u.p2 i ≠ u.p2 j) :
    IsCoprime (u.poleFactor i) (u.poleFactor j) := by
  apply coprime_of_const (a := 1) (b := -1) (sub_ne_zero.mpr h)
  simp only [poleFactor, map_sub]
  ring

theorem coprime (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2) :
    IsCoprime u.N u.E := by
  apply IsCoprime.prod_right
  intro i hi
  have hrest : IsCoprime (u.rest i) (u.poleFactor i) :=
    IsCoprime.prod_left (fun j hj => u.coprime_poleFactor (hd.ne (mem_erase.mp hj).1))
  have hnum := (u.coprime_poleNum i (hp i)).mul_left hrest
  have hdiv : u.poleFactor i ∣ u.N - u.poleNum i * u.rest i := by
    have hE : u.poleFactor i ∣ u.E := ⟨u.rest i, (u.poleFactor_mul_rest i).symm⟩
    have heq : u.N - u.poleNum i * u.rest i =
        (∑ j ∈ univ.erase i, u.poleNum j * u.rest j) + ((∏ j, u.farFactor j)-1)*u.E := by
      rw [N, ← sum_erase_add _ _ hi]
      ring
    rw [heq]
    refine dvd_add (Finset.dvd_sum ?_) (hE.mul_left _)
    intro j hj
    have h : u.poleFactor i ∣ u.rest j :=
      dvd_prod_of_mem _ (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, hi⟩)
    exact h.mul_left _
  obtain ⟨a, b, hab⟩ := hnum
  obtain ⟨v, hv⟩ := hdiv
  refine ⟨a, b-a*v, ?_⟩
  rw [show u.N = u.poleNum i*u.rest i + u.poleFactor i*v from sub_eq_iff_eq_add'.mp hv, ← hab]
  ring

/-- Off the poles the explicit sum in (1) equals its common fraction. -/
theorem g_eq_div {z : ℂ} (he : val u.E z ≠ 0) : u.g z = val u.N z / val u.E z := by
  apply (eq_div_iff he).mpr
  have hf (i : Fin m) :
      (z^2+u.p2 i) * val (u.rest i) z = val u.E z := by
    have h := congrArg (fun p => val p z) (u.poleFactor_mul_rest i)
    simpa [val, poleFactor] using h
  have ht (i : Fin m) :
      (((u.p2 i : ℂ)+u.A i*z)/(z^2+u.p2 i))*val u.E z = val (u.poleNum i*u.rest i) z := by
    have hne : z^2+u.p2 i ≠ 0 := by
      intro h
      exact he (by rw [← hf i, h, zero_mul])
    rw [← hf i, ← mul_assoc, div_mul_cancel₀ _ hne]
    simp [val, poleNum]
  have hs : (∑ i, ((u.p2 i : ℂ)+u.A i*z)/(z^2+u.p2 i))*val u.E z =
      val (∑ i, u.poleNum i*u.rest i) z := by
    rw [sum_mul]
    simp only [val, eval₂_finsetSum]
    exact sum_congr rfl (fun i _ => ht i)
  have ht' : val (∏ i, u.farFactor i) z = ∏ i, (1-z/u.L i) := by
    simp only [val, eval₂_finsetProd, farFactor, eval₂_sub, eval₂_one, eval₂_mul,
      eval₂_C, eval₂_X]
    apply prod_congr rfl
    intro i hi
    simp [div_eq_mul_inv, mul_comm]
  rw [g, N, add_sub_assoc, add_mul, hs, ← ht']
  simp only [val, eval₂_add, eval₂_mul, eval₂_sub, eval₂_one]

theorem g_hasDerivAt {z : ℂ} (he : val u.E z ≠ 0) :
    HasDerivAt u.g (val u.U z / val u.E z ^ 2) z := by
  have hn : HasDerivAt (val u.N) (val u.N.derivative z) z := u.N.hasDerivAt_aeval z
  have hd : HasDerivAt (val u.E) (val u.E.derivative z) z := u.E.hasDerivAt_aeval z
  have h := hn.div hd he
  rw [show val u.U z = val u.N.derivative z * val u.E z - val u.N z * val u.E.derivative z
    by simp [U, val]]
  apply h.congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually_ne he] with t ht
  exact u.g_eq_div ht

@[simp] theorem val_ofReal (p : Polynomial ℝ) (x : ℝ) : val p x = Complex.ofReal (p.eval x) :=
  eval₂_at_apply Complex.ofRealHom x

@[simp] theorem val_conj (p : Polynomial ℝ) (x : ℂ) :
    val p (starRingEnd ℂ x) = starRingEnd ℂ (val p x) := by
  simp [val, eval₂_eq_sum, Polynomial.sum]

theorem gReal_eq_div (hp : ∀ i, 0 < u.p2 i) (t : ℝ) :
    u.gReal t = u.N.eval t / u.E.eval t := by
  have he : val u.E (t : ℂ) ≠ 0 := by simpa using (u.E_pos hp t).ne'
  have h := u.g_eq_div he
  rw [g_ofReal, val_ofReal, val_ofReal, ← Complex.ofReal_div] at h
  exact Complex.ofReal_injective h

theorem gReal_hasDerivAt (hp : ∀ i, 0 < u.p2 i) (t : ℝ) :
    HasDerivAt u.gReal (u.U.eval t / u.E.eval t ^ 2) t := by
  simp only [U, eval_sub, eval_mul]
  rw [funext (u.gReal_eq_div hp)]
  exact (u.N.hasDerivAt t).div (u.E.hasDerivAt t) (u.E_pos hp t).ne'

theorem mem_pencil_roots_iff (hm : 0 < m) (hL : ∀ i, u.L i ≠ 0)
    (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2) (s t : ℂ) :
    t ∈ (pencil u.N u.E s).roots ↔ val u.E t ≠ 0 ∧ u.g t = s := by
  constructor
  · intro ht
    obtain ⟨hn, he⟩ := pencil_root (u.coprime hp hd) ht
    exact ⟨he, by rw [u.g_eq_div he, hn, mul_div_cancel_right₀ _ he]⟩
  · rintro ⟨he, hg⟩
    have hlt : u.E.natDegree < u.N.natDegree := by rw [u.E_degree, u.N_degree hm hL]; omega
    have hn : pencil u.N u.E s ≠ 0 := by
      intro h
      have h' := pencil_degree hlt s
      rw [h, natDegree_zero] at h'
      omega
    apply (mem_roots hn).mpr
    simp only [IsRoot, pencil, eval_sub, eval_mul, eval_C, eval_map, sub_eq_zero]
    rw [u.g_eq_div he] at hg
    exact (div_eq_iff he).mp hg

def measure (K : ℕ) (t : ℂ) : ℂ := val u.U t / val u.E t ^ 2 * t^(K+1)

theorem measure_eq (K : ℕ) {t : ℂ} (he : val u.E t ≠ 0) :
    u.measure K t = deriv u.g t * t^(K+1) := by
  rw [measure, (u.g_hasDerivAt he).deriv]

theorem measure_real (K : ℕ) (hp : ∀ i, 0 < u.p2 i) (t : ℝ) :
    u.measure K t = ((deriv u.gReal t * t^(K+1) : ℝ) : ℂ) := by
  rw [measure, (u.gReal_hasDerivAt hp t).deriv]
  simp

theorem measure_conj (K : ℕ) (t : ℂ) :
    u.measure K (starRingEnd ℂ t) = starRingEnd ℂ (u.measure K t) := by
  simp [measure, map_div₀]

def CompleteTrace (K : ℕ) (P : Polynomial ℝ) : Prop :=
  ∀ s : ℂ, val P s = ((pencil u.N u.E s).roots.map (u.measure K)).sum

theorem exists_trace {K : ℕ} (hm : 2 ≤ m) (hK : K ≤ m^2+1)
    (hL : ∀ i, u.L i ≠ 0) (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ m+1 ∧ u.CompleteTrace K P := by
  obtain ⟨P, hP, h⟩ := trace_degree hm hK (u.N_degree (by omega) hL)
    u.E_degree (u.U_degree (by omega) hL) (u.coprime hp hd)
  refine ⟨P, hP, fun s => (h s).trans ?_⟩
  unfold Trace.trace
  refine congrArg _ (Multiset.map_congr rfl ?_)
  intro t ht
  simp only [measure, val, eval₂_mul, eval₂_pow, eval₂_X]
  ring

/-- If exactly one conjugate pair is omitted then subtracting the complete
trace from the real sum detects the real part at that pair. -/
theorem omitted_pair {K : ℕ} (hp : ∀ i, 0 < u.p2 i) {P : Polynomial ℝ}
    (hP : u.CompleteTrace K P) {s : ℝ} {r : Multiset ℝ} {w : ℂ}
    (hr : (pencil u.N u.E s).roots = w ::ₘ (starRingEnd ℂ w) ::ₘ r.map Complex.ofReal) :
    (r.map fun t => deriv u.gReal t * t^(K+1)).sum - P.eval s =
      -2 * (u.measure K w).re := by
  have hs := hP s
  rw [hr, Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_map, u.measure_conj, val_ofReal] at hs
  have hh : (r.map (u.measure K ∘ Complex.ofReal)).sum =
      ((r.map (fun t => deriv u.gReal t * t^(K+1))).sum : ℂ) := by
    change _ = Complex.ofRealHom _
    rw [map_multiset_sum, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl (fun t _ => u.measure_real K hp t))
  rw [hh] at hs
  have hx := congrArg Complex.re hs
  simp only [Complex.add_re, Complex.ofReal_re, Complex.conj_re] at hx
  linarith

/-- Quadratic used at the two outer crossings. -/
def energyPoly (m : ℕ) (R T α β : ℝ) : Polynomial ℝ :=
  C (m*R/(2*T^2)) * (X-C α) * (X-C β)

def correction (m : ℕ) (P : Polynomial ℝ) (R T α β : ℝ) : Polynomial ℝ :=
  C T⁻¹ * X * P.comp (energyPoly m R T α β)

theorem eval_correction (P : Polynomial ℝ) (R T α β t : ℝ) :
    (correction m P R T α β).eval t = t/T * P.eval (m*R/(2*T^2)*(t-α)*(t-β)) := by
  simp only [correction, energyPoly, eval_mul, eval_X, eval_C, eval_comp, eval_sub,
    div_eq_mul_inv, mul_comm T⁻¹ t]

theorem correction_degree {P : Polynomial ℝ} (hP : P.natDegree ≤ m+1) (R T α β : ℝ) :
    (correction m P R T α β).natDegree ≤ 2*m+3 := by
  have hQ : (energyPoly m R T α β).natDegree ≤ 2 :=
    natDegree_mul_le.trans (add_le_add ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_sub_C α))
      (natDegree_X_sub_C β).le)
  have hPQ : (P.comp (energyPoly m R T α β)).natDegree ≤ (m+1)*2 :=
    natDegree_comp_le.trans (Nat.mul_le_mul hP hQ)
  have hX : (C T⁻¹ * X).natDegree ≤ 1 := (natDegree_C_mul_le ..).trans_eq natDegree_X
  exact (natDegree_mul_le.trans (add_le_add hX hPQ)).trans (by omega)

/-- Sign polynomial with one factor at each chosen gap. -/
def orientation (gaps : Finset ℝ) (ω : ℝ) : Polynomial ℝ :=
  C ω * ∏ c ∈ gaps, (X^2 - C (c^2))

theorem orientation_degree (gaps : Finset ℝ) (ω : ℝ) :
    (orientation gaps ω).natDegree ≤ 2*gaps.card := by
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_prod_le ..).trans
  simp only [natDegree_X_pow_sub_C, sum_const, nsmul_eq_mul, Nat.cast_id]
  omega

def fieldData (W P : Polynomial ℝ) (R T α β d ε : ℝ) (K : ℕ) : Degree.Data :=
  ⟨u.E, u.U, W, correction m P R T α β, R, d, K, ε⟩

theorem fieldData_bounded (hm : 0 < m) (hL : ∀ i, u.L i ≠ 0) {W P : Polynomial ℝ}
    (hW : W.natDegree ≤ 6*m) (hP : P.natDegree ≤ m+1) (R T α β d ε : ℝ) (K : ℕ) :
    (u.fieldData W P R T α β d ε K).bounded m :=
  ⟨u.E_degree.le, (u.U_degree hm hL).trans (Nat.sub_le _ _), hW, correction_degree hP R T α β⟩

theorem fieldData_regular (hp : ∀ i, 0 < u.p2 i) (W P : Polynomial ℝ)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (T α β ε : ℝ) {K : ℕ} (hK : 1 < K) :
    (u.fieldData W P R T α β d ε K).regular :=
  ⟨hd, Nat.one_lt_cast.mpr hK, hR, fun t => (u.E_pos hp t).ne'⟩

theorem fieldData_gPrime (hp : ∀ i, 0 < u.p2 i) (W P : Polynomial ℝ) (R T α β d ε : ℝ)
    (K : ℕ) (t : ℝ) :
    Degree.gPrime (u.fieldData W P R T α β d ε K) t = deriv u.gReal t :=
  (u.gReal_hasDerivAt hp t).deriv.symm

end Sextic.Scales
