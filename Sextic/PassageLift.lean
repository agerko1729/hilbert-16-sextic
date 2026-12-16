module

public import Sextic.PassageInverse
public import Sextic.PassageRegular

@[expose] public section

/-!
# Lifting the inverse power chart to bounded trajectories

For K = 2m + 1, the inverse chart is a nonsingular root of
t^K = x^K [u+(1-u)t²]^m. Banach-space implicit inversion of this
polynomial equation gives a smooth substitution operator on paths
although the strip parameter u may vary over its full closed interval.
-/

noncomputable section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace Sextic.Passage

open Family

section Scalar

variable {K m : ℕ} (hK : 1 < K) (hm : K = 2 * m + 1)

include hK hm in
theorem xi_power {t u : ℝ} (hb : 0 < base t u) :
    xi (coeff K) t u ^ K = t ^ K / base t u ^ m := by
  have h : (1 : ℝ) < K := by exact_mod_cast hK
  have h' : (K : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
  have hc : -1 / coeff K * (K : ℝ) = -(m : ℝ) := by
    unfold coeff
    field_simp
    rw [h']
    ring
  rw [xi, mul_pow, ← Real.rpow_mul_natCast hb.le, hc, Real.rpow_neg hb.le,
    Real.rpow_natCast, div_eq_mul_inv]

include hK hm in
theorem path_residual {t u x : ℝ} (ht : t ≠ 0) (hu : u ∈ Icc 0 1) :
    path K x u = t ↔ t ^ K = x ^ K * base t u ^ m := by
  have hb := base_pos ht hu
  have ho : Odd K := ⟨m,hm⟩
  have h := xi_power hK hm hb
  constructor
  · intro he
    have h' := xi_path hK ho x hu
    rw [he] at h'
    rw [h'] at h
    exact ((eq_div_iff (pow_ne_zero _ hb.ne')).mp h).symm
  · intro he
    apply path_eq_of_xi hK hu
    apply ho.strictMono_pow.injective
    exact h.trans ((div_eq_iff (pow_ne_zero _ hb.ne')).mpr he)

/-- The t-derivative of the polynomial residual. -/
def residualD (K m : ℕ) (t u x : ℝ) :=
  K * t ^ (K-1) - x ^ K * (m * base t u ^ (m-1) * ((1-u) * (2*t)))

include hK hm in
theorem residualD_ne {x t u : ℝ} (ht : t ≠ 0) (hu : u ∈ Icc 0 1)
    (he : t ^ K = x ^ K * base t u ^ m) : residualD K m t u x ≠ 0 := by
  have hb := base_pos ht hu
  have h' : (K : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
  have heq : residualD K m t u x * base t u =
      t ^ (K-1) * (base t u + 2 * m * u) := by
    unfold residualD
    calc
      _ = K * t ^ (K-1) * base t u -
        (x ^ K * (base t u ^ (m-1) * base t u)) * m * ((1-u) * (2*t)) := by ring
      _ = K * t ^ (K-1) * base t u - t ^ (K-1) * t * m * ((1-u) * (2*t)) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m), ← he,
          ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ K)]
      _ = _ := by rw [h']; unfold base; ring
  have hpos : 0 < base t u + 2 * m * u :=
    add_pos_of_pos_of_nonneg hb (mul_nonneg (by positivity) hu.1)
  exact left_ne_zero_of_mul (heq.symm ▸ mul_ne_zero (pow_ne_zero _ ht) hpos.ne')

end Scalar

namespace Lift

open BoundedContinuousFunction

variable {T : Type*} [TopologicalSpace T]

private abbrev B (T : Type*) [TopologicalSpace T] := T →ᵇ ℝ

private def residual (K m : ℕ) (u t x : B T) := t ^ K - x ^ K * (u + (1-u) * t ^ 2) ^ m

variable (K m : ℕ) (u t i : T →ᵇ ℝ)

private theorem residual_apply (x : B T) (j : T) :
    residual K m u t x j = t j ^ K - x j ^ K * base (t j) (u j) ^ m := by
  simp [residual, base]

private def centered (p : B T × B T) :=
  (i * (residual K m u p.1 p.2 - residual K m u t p.2) + t, p.2)

private theorem smooth_residual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E → B T} {p : E} (hx : ContDiffAt ℝ ⊤ x p) (hy : ContDiffAt ℝ ⊤ y p) :
    ContDiffAt ℝ ⊤ (fun w => residual K m u (x w) (y w)) p :=
  (hx.pow K).sub ((hy.pow K).mul ((contDiffAt_const.add (contDiffAt_const.mul (hx.pow 2))).pow m))

private theorem centered_smooth (p : B T × B T) :
    ContDiffAt ℝ ⊤ (centered K m u t i) p :=
  ((contDiffAt_const.mul ((smooth_residual K m u contDiffAt_fst contDiffAt_snd).sub
    (smooth_residual K m u contDiffAt_const contDiffAt_snd))).add contDiffAt_const).prodMk
      contDiffAt_snd

private theorem scalar_derivative (t₀ x₀ u₀ v w : ℝ) :
    HasDerivAt (fun z : ℝ =>
      (t₀ + z * v) ^ K - (x₀ + z * w) ^ K * base (t₀ + z * v) u₀ ^ m -
      (t₀ ^ K - (x₀ + z * w) ^ K * base t₀ u₀ ^ m)) (residualD K m t₀ u₀ x₀ * v) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add t₀
  have g := ((((hasDerivAt_id' (0 : ℝ)).mul_const w).const_add x₀).pow K)
  have hb := (((h.pow 2).const_mul (1-u₀)).const_add u₀).pow m
  have hr := ((h.pow K).sub (g.mul hb)).sub ((g.mul_const (base t₀ u₀ ^ m)).const_sub (t₀ ^ K))
  convert! hr using 1
  simp only [Pi.pow_apply, zero_mul, one_mul, add_zero, residualD, base]
  ring

private theorem centered_derivative (x : B T)
    (hi : ∀ j, i j * residualD K m (t j) (u j) (x j) = 1) :
    HasFDerivAt (centered K m u t i) (ContinuousLinearEquiv.refl ℝ (B T × B T) : _ →L[ℝ] _)
      (t,x) := by
  let F := centered K m u t i
  have h := ((centered_smooth K m u t i (t,x)).differentiableAt (by simp)).hasFDerivAt
  have he : fderiv ℝ F (t,x) = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    rintro ⟨v,w⟩
    have ht : HasDerivAt (fun z : ℝ => t + z • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add t
    have hx : HasDerivAt (fun z : ℝ => x + z • w) w 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x
    have hd := h.comp_hasDerivAt_of_eq 0 (ht.prodMk hx) (by simp)
    apply Prod.ext
    · ext j
      have hd' := (evalCLM ℝ j).hasFDerivAt.comp_hasDerivAt 0
        (hasFDerivAt_fst.comp_hasDerivAt 0 hd)
      have hd'' := ((scalar_derivative K m (t j) (x j) (u j) (v j) (w j)).const_mul
        (i j)).add_const (t j)
      change HasDerivAt (fun z : ℝ =>
        i j * (residual K m u (t + z • v) (x + z • w) j - residual K m u t (x + z • w) j)
          + t j) ((fderiv ℝ F (t,x) (v,w)).1 j) 0 at hd'
      simp only [residual_apply, BoundedContinuousFunction.add_apply,
        BoundedContinuousFunction.smul_apply, smul_eq_mul] at hd'
      rw [← mul_assoc, hi, one_mul] at hd''
      exact hd'.unique hd''
    · exact (hasFDerivAt_snd.comp_hasDerivAt 0 hd).unique hx
  change HasFDerivAt F (ContinuousLinearMap.id ℝ _) (t,x)
  rwa [← he]

end Lift

namespace Lift

variable {T : Type*} [TopologicalSpace T]

theorem path_acts {K : ℕ} (hK : 1 < K) (ho : Odd K) {a : ℝ} (ha : a ≠ 0)
    (u : T →ᵇ ℝ) (hu : ∀ j, u j ∈ Icc 0 1) : Acts (fun j x => path K x (u j)) a := by
  obtain ⟨m,hm⟩ := ho
  let C : Coeffs T ℝ := ⟨Icc 0 1, isCompact_Icc, u, u.continuous, hu⟩
  let x := flat T a
  have hc := path_continuousOn hK ⟨m,hm⟩ ha
  have hn : ∀ v ∈ Icc (0 : ℝ) 1, path K a v ≠ 0 := fun v hv => path_ne_zero hK ⟨m,hm⟩ ha hv
  have he : ∀ v ∈ Icc (0 : ℝ) 1, path K a v ^ K = a ^ K * base (path K a v) v ^ m :=
    fun v hv => (path_residual hK hm (hn _ hv) hv).mp rfl
  let D := fun v => residualD K m (path K a v) v a
  have hD : ContinuousOn D (Icc 0 1) := by
    unfold D residualD base
    fun_prop
  have hD' : ∀ v ∈ Icc (0 : ℝ) 1, D v ≠ 0 :=
    fun v hv => residualD_ne hK hm (hn _ hv) hv (he _ hv)
  obtain ⟨t,ht⟩ := C.bounded_action hc
  obtain ⟨i,hi⟩ := C.bounded_action (hD.inv₀ hD')
  change ∀ j, t j = path K a (u j) at ht
  change ∀ j, i j = (D (u j))⁻¹ at hi
  have hi' (j : T) : i j * residualD K m (t j) (u j) (x j) = 1 := by
    rw [ht, hi, show x j = a from flat_apply _ _]
    exact inv_mul_cancel₀ (hD' _ (hu j))
  have ht' : residual K m u t x = 0 := by
    ext j
    rw [residual_apply, ht, show x j = a from flat_apply _ _, he _ (hu j), sub_self]
    rfl
  let R := centered K m u t i
  let S := fun y => (i * (0 - residual K m u t y) + t,y)
  have hS : ContDiffAt ℝ ⊤ S x :=
    ((contDiffAt_const.mul (contDiffAt_const.sub (smooth_residual K m u
      contDiffAt_const contDiffAt_id))).add contDiffAt_const).prodMk contDiffAt_id
  have hR := centered_smooth K m u t i (t,x)
  have hd := centered_derivative K m u t i x hi'
  have h₀ : S x = R (t,x) := by simp [R, S, centered, ht']
  let g := hR.localInverse hd (by simp)
  let X := fun y => (g (S y)).1
  have hg : ContDiffAt ℝ ⊤ g (S x) := h₀.symm ▸ hR.to_localInverse hd (by simp)
  have hX : ContDiffAt ℝ ⊤ X x := (hg.comp _ hS).fst
  have hgs : g (S x) = (t,x) := by rw [h₀]; exact hR.localInverse_apply_image hd (by simp)
  have hxt : X x = t := congrArg Prod.fst hgs
  have hright : ∀ᶠ q in 𝓝 (S x), R (g q) = q :=
    h₀.symm ▸ (hR.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse
  obtain ⟨δ,hδ,hδ'⟩ := isCompact_Icc.exists_forall_le' hc.abs (fun v hv => abs_pos.mpr (hn v hv))
  have hclose : ∀ᶠ y in 𝓝 x, ‖X y - t‖ < δ := by
    have hz := (hX.continuousAt.tendsto.sub_const t).norm
    rw [hxt, sub_self, norm_zero] at hz
    exact hz.eventually (eventually_lt_nhds hδ)
  refine ⟨X,hX,?_⟩
  filter_upwards [hS.continuousAt.eventually hright, hclose] with y hy hy' j
  have hne : X y j ≠ 0 := by
    have h := ((X y - t).norm_coe_le_norm j).trans_lt hy'
    change |X y j - t j| < δ at h
    intro hz
    rw [hz, zero_sub, abs_neg, ht] at h
    exact (not_lt.mpr (hδ' _ (hu j))) h
  symm
  apply (path_residual hK hm hne (hu j)).mpr
  have h₂ := congrArg Prod.snd hy
  change (g (S y)).2 = y at h₂
  have h₁ := congrArg (fun p : B T × B T => p.1 j) hy
  change i j * (residual K m u (X y) (g (S y)).2 j - residual K m u t (g (S y)).2 j) + t j =
    i j * (0 - residual K m u t y j) + t j at h₁
  rw [h₂] at h₁
  have hij : i j ≠ 0 := by rw [hi]; exact inv_ne_zero (hD' _ (hu j))
  have hr := sub_left_inj.mp (mul_left_cancel₀ hij (add_right_cancel h₁))
  rw [residual_apply] at hr
  exact sub_eq_zero.mp hr

end Lift

end Sextic.Passage
