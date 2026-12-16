module

public import Sextic.Secant
public import Sextic.Scales
public import Sextic.PairBranch
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

/-! Equation (5). Parameterize the distant crossings by the inverse scale h. -/
noncomputable section
open Filter Set Topology
namespace Sextic.Turning
variable {m : ℕ} (u : Scales m)

def leading : ℝ := ∏ j, -(u.L j)⁻¹
def radius (h : ℝ) := leading u / h^m
def V (p : Point) : ℝ :=
  (∏ j, (p.2 - p.1 * u.L j)) + p.1^m / leading u *
    ((∑ j, (u.p2 j * p.1^2 + u.A j * p.1 * p.2) / (p.2^2 + u.p2 j * p.1^2))-1)

theorem leading_pos (he : Even m) (hL : ∀ j, 0 < u.L j) : 0 < leading u := by
  unfold leading
  rw [Finset.prod_neg]
  simp only [Finset.card_univ, Fintype.card_fin, he.neg_one_pow, one_mul]
  exact Finset.prod_pos fun j _ => inv_pos.mpr (hL j)

lemma V_zero (hm : 0 < m) (a : ℝ) : V u (0,a) = a^m := by
  simp [V, zero_pow hm.ne']

lemma V_zero_deriv (hm : 0 < m) (a : ℝ) :
    vertical (V u) (0,a) = (m:ℝ)*a^(m-1) := by
  simp only [vertical, V_zero u hm]
  exact (hasDerivAt_pow m a).deriv

lemma secant_V {a : ℝ} (ha : a ≠ 0) (hc : leading u ≠ 0) : Secant (V u) (0,a) := by
  unfold V
  apply Secant.add
  · apply secant_prod
    intro i
    exact secant_snd.sub (secant_fst.mul (secant_const _))
  apply Secant.mul
  · exact (secant_fst.pow _).div (secant_const _) hc
  apply Secant.sub _ (secant_const 1)
  apply secant_sum
  intro i
  apply Secant.div
  · exact ((secant_const _).mul (secant_fst.pow 2)).add
      (((secant_const _).mul secant_fst).mul secant_snd)
  · exact (secant_snd.pow 2).add ((secant_const _).mul (secant_fst.pow 2))
  · simpa using pow_ne_zero 2 ha

lemma rescale {h : ℝ} (hh : h ≠ 0) (hl : ∀ i, u.L i ≠ 0)
    (hp : ∀ i, 0 < u.p2 i) (hc : leading u ≠ 0) (a : ℝ) :
    u.gReal (a/h) = radius u h * V u (h,a) := by
  have hs (i : Fin m) : (u.p2 i + u.A i * (a/h)) / ((a/h)^2 + u.p2 i)
      = (u.p2 i*h^2 + u.A i*h*a)/(a^2+u.p2 i*h^2) := by
    have hi := hp i
    have hj : 0 < a^2 + u.p2 i*h^2 := by positivity
    field_simp
  have hf (i : Fin m) : 1 - a/h/u.L i = (-(u.L i)⁻¹/h) * (a-h*u.L i) := by
    field_simp [hl i]; ring
  have hpr : (∏ i, (1 - a/h/u.L i)) = radius u h * (∏ i, (a-h*u.L i)) := by
    simp_rw [hf]
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]
    simp [radius, leading]
  simp only [Scales.gReal, hs, hpr, V, radius]
  have hfactor : leading u / h^m * (h^m / leading u) = 1 := by field_simp
  rw [mul_add, ← mul_assoc, hfactor, one_mul]
  abel

/-- A root of the equation at infinity and a regularized divided difference.
u(h,s) - u(h,0) = s * h^m / leading * d(h,s). -/
structure EndBranch (a : ℝ) where
  root : Point → ℝ
  invSlope : Point → ℝ
  smooth : ∀ s, ContDiffAt ℝ ⊤ root (0,s)
  smooth_inv : ∀ s, ContDiffAt ℝ ⊤ invSlope (0,s)
  value : ∀ s, root (0,s) = a
  slope : ∀ s, invSlope (0,s) = a / m
  properties : ∀ s, ∀ᶠ p in 𝓝 (0,s),
    V u (p.1,root p) = 1+p.1^m/leading u*p.2 ∧
    0 < a * vertical (V u) (p.1,root p) ∧
    root p - root (p.1,0) = p.2 * (p.1^m/leading u) * invSlope p

theorem end_branch (hm : 0 < m) (hc : leading u ≠ 0) {a : ℝ}
    (ha : a^2 = 1) (ham : a^m = 1) : Nonempty (EndBranch u a) := by
  have ha' : a ≠ 0 := by nlinarith
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have ha1 : a^(m-1) = a := by
    apply mul_right_cancel₀ ha'
    rw [← pow_succ, Nat.sub_add_cancel hm, ham, ← pow_two, ha]
  have hs := secant_V u ha' hc
  have hv : V u (0,a) = 1 := (V_zero u hm a).trans ham
  have hd : vertical (V u) (0,a) = m*a := by rw [V_zero_deriv u hm, ha1]
  have hn : vertical (V u) (0,a) ≠ 0 := hd.symm ▸ mul_ne_zero hm'.ne' ha'
  obtain ⟨B,hB,hB₀,heB,_⟩ := local_branch hs.1 hn
  rw [hv] at hB hB₀ heB
  obtain ⟨H,hH,hH₀,heH⟩ := hs.exists_same
  let w : Point → Point := fun p => (p.1,1 + p.1^m/leading u*p.2)
  have hw (s : ℝ) : w (0,s) = (0,1) := by simp [w,zero_pow hm.ne']
  have sw (s : ℝ) : ContDiffAt ℝ ⊤ w (0,s) := by unfold w; fun_prop (disch := assumption)
  let r := B ∘ w
  have hr (s : ℝ) : r (0,s) = a := by simp [r,hw,hB₀]
  have sr (s : ℝ) : ContDiffAt ℝ ⊤ r (0,s) :=
    ((hw s).symm ▸ hB).comp _ (sw s)
  let z : Point → Point := fun p => (p.1,0)
  have sz (s : ℝ) : ContDiffAt ℝ ⊤ z (0,s) := contDiffAt_fst.prodMk contDiffAt_const
  let φ : Point → Triple := fun p => (p.1, r p,r (z p))
  have hφ (s : ℝ) : φ (0,s) = diag (0,a) := by simp only [φ,z,hr,diag]
  have sφ (s : ℝ) : ContDiffAt ℝ ⊤ φ (0,s) :=
    contDiffAt_fst.prodMk ((sr s).prodMk (ContDiffAt.comp (f := z) _ (sr 0) (sz s)))
  have sg (s : ℝ) : ContDiffAt ℝ ⊤ (H ∘ φ) (0,s) :=
    ((hφ s).symm ▸ hH).comp _ (sφ s)
  have hg (s : ℝ) : H (φ (0,s)) = (m:ℝ)*a := by rw [hφ,hH₀,hd]
  have hgn (s : ℝ) : H (φ (0,s)) ≠ 0 := by rw [hg]; exact mul_ne_zero hm'.ne' ha'
  have he (s : ℝ) : ∀ᶠ p in 𝓝 (0,s), V u (p.1, r p) = 1+p.1^m/leading u*p.2 := by
    have ht : Tendsto w (𝓝 (0,s)) (𝓝 (0,1)) := (hw s) ▸ (sw s).continuousAt.tendsto
    exact (ht.eventually heB).mono fun p hp => hp.1
  refine ⟨⟨r, fun p => (H (φ p))⁻¹, sr, fun s => (sg s).inv (hgn s), hr,?_,?_⟩⟩
  · intro s
    rw [hg]
    field_simp; nlinarith
  intro s
  have hdir : ∀ᶠ q in 𝓝 (0,a), 0 < a * vertical (V u) q := by
    have hvd : 0 < a * vertical (V u) (0,a) := by
      rw [hd,show a*((m:ℝ)*a) = m*a^2 by ring,ha,mul_one]
      exact hm'
    exact (continuousAt_const.mul (vertical_contDiffAt hs.1).continuousAt).tendsto.eventually
      (lt_mem_nhds hvd)
  have ht : Tendsto φ (𝓝 (0,s)) (𝓝 (diag (0,a))) := (hφ s) ▸ (sφ s).continuousAt.tendsto
  have hj : Tendsto left (𝓝 (diag (0,a))) (𝓝 (0,a)) :=
    (continuousAt_fst.prodMk continuousAt_snd.fst).tendsto
  filter_upwards [he s, (sz s).continuousAt.tendsto.eventually (he 0),
    (hj.comp ht).eventually hdir,ht.eventually heH,(sg s).continuousAt.eventually_ne (hgn s)]
    with p e e0 diri iden nz
  refine ⟨e,diri,?_⟩
  change V u (p.1,r (p.1,0)) = 1+p.1^m/leading u*0 at e0
  change V u (p.1,r p)-V u (p.1,r (p.1,0)) = (r p-r (p.1,0))*H (φ p) at iden
  rw [e,e0] at iden
  change H (φ p) ≠ 0 at nz
  rw [← div_eq_mul_inv, eq_div_iff nz]
  linarith

end Sextic.Turning
