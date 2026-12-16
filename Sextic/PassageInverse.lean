module

public import Sextic.Passage
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Regularity of the inverse chart, up to the two edges

At every point with nonzero label the inverse has a smooth local
extension across the edges of the strip. In particular, the inverse
path found by the intermediate value theorem solves the limiting ODE.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Sextic.Passage

private def chart (c : ℝ) (p : ℝ × ℝ) := (xi c p.1 p.2, p.2)

private def tri (A B : ℝ) (hA : A ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (A * p.1 + B * p.2, p.2)
      invFun := fun q => ((q.1 - B * q.2) / A, q.2)
      left_inv := by intro p; ext <;> dsimp; field_simp; ring
      right_inv := by intro q; ext <;> dsimp; field_simp; ring
      map_add' := by intro p q; ext <;> dsimp; ring
      map_smul' := by intro r p; ext <;> dsimp; ring }

theorem xi_smooth {c t u : ℝ} (hb : base t u ≠ 0) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => xi c p.1 p.2) (t,u) := by
  have h : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => base p.1 p.2) (t,u) := by
    unfold base
    exact contDiffAt_snd.add ((contDiffAt_const.sub contDiffAt_snd).mul (contDiffAt_fst.pow 2))
  exact contDiffAt_fst.mul (h.rpow_const_of_ne hb)

private theorem chart_derivative {c t u : ℝ} (hc : c ≠ 0) (hb : 0 < base t u)
    (hT : xiT c t u ≠ 0) :
    HasFDerivAt (chart c)
      (tri (xiT c t u) (xiU c t u) hT : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (t,u) := by
  have hs : ContDiffAt ℝ ⊤ (chart c) (t,u) := (xi_smooth hb.ne').prodMk contDiffAt_snd
  have hf := (hs.differentiableAt (by simp)).hasFDerivAt
  have he : fderiv ℝ (chart c) (t, u) =
      (tri (xiT c t u) (xiU c t u) hT : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    apply ContinuousLinearMap.ext
    rintro ⟨v,w⟩
    have h₁ : HasDerivAt (fun r : ℝ => t + r * v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add t
    have h₂ : HasDerivAt (fun r : ℝ => u + r * w) w 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const w).const_add u
    have hd := hf.comp_hasDerivAt_of_eq 0 (h₁.prodMk h₂) (by simp)
    have hh := (xi_chain hc (by simpa using hb) h₁ h₂).prodMk h₂
    change fderiv ℝ (chart c) (t,u) (v,w) = (xiT c t u * v + xiU c t u * w,w)
    simpa using hd.unique hh
  rwa [he] at hf

/-- A single smooth function agrees with the chosen inverse at *all*
nearby labels and strip coordinates, including both edges. -/
theorem path_extension {K : ℕ} (hK : 1 < K) (ho : Odd K) {a u : ℝ}
    (ha : a ≠ 0) (hu : u ∈ Icc 0 1) :
    ∃ f : ℝ × ℝ → ℝ, ContDiffAt ℝ ⊤ f (a,u) ∧
      (∀ᶠ p in 𝓝 (a,u), xi (coeff K) (f p) p.2 = p.1 ∧
        (p.2 ∈ Icc 0 1 → path K p.1 p.2 = f p)) := by
  let t := path K a u
  have ht : t ≠ 0 := path_ne_zero hK ho ha hu
  have hc := two_lt_coeff hK
  have hb := base_pos ht hu
  have hT := (xiT_pos hc ht hu).ne'
  have he : chart (coeff K) (t,u) = (a,u) := by
    simp [chart, t, xi_path hK ho a hu]
  have hs : ContDiffAt ℝ ⊤ (chart (coeff K)) (t,u) := (xi_smooth hb.ne').prodMk contDiffAt_snd
  have hf := chart_derivative (by linarith : coeff K ≠ 0) hb hT
  let g := hs.localInverse hf (by simp)
  have hg : ContDiffAt ℝ ⊤ g (a,u) := he ▸ hs.to_localInverse hf (by simp)
  have hinv : ∀ᶠ p in 𝓝 (a,u), chart (coeff K) (g p) = p :=
    he ▸ (hs.hasStrictFDerivAt' hf (by simp)).eventually_right_inverse
  refine ⟨fun p => (g p).1, hg.fst, hinv.mono ?_⟩
  intro p hp
  have h₁ : xi (coeff K) (g p).1 (g p).2 = p.1 := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  change (g p).2 = p.2 at h₂
  rw [h₂] at h₁
  exact ⟨h₁, fun hu' => path_eq_of_xi hK hu' h₁⟩

theorem path_smooth {K : ℕ} (hK : 1 < K) (ho : Odd K) {a u : ℝ}
    (ha : a ≠ 0) (hu : u ∈ Icc 0 1) :
    ContDiffWithinAt ℝ ⊤ (fun p : ℝ × ℝ => path K p.1 p.2)
      {p | p.2 ∈ Icc 0 1} (a,u) := by
  obtain ⟨f, hf, he⟩ := path_extension hK ho ha hu
  apply hf.contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hu
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p hp hs
  exact hp.2 hs

theorem path_continuousOn {K : ℕ} (hK : 1 < K) (ho : Odd K) {a : ℝ} (ha : a ≠ 0) :
    ContinuousOn (path K a) (Icc 0 1) := by
  intro u hu
  have hs := (path_smooth hK ho ha hu).continuousWithinAt
  exact hs.comp (continuousWithinAt_const.prodMk continuousWithinAt_id) (fun _ hv => hv)

/-- Differentiate the inverse along any differentiable parameterized curve in the strip. -/
theorem path_chain {K : ℕ} (hK : 1 < K) (ho : Odd K) {a u : ℝ → ℝ} {a' u' x : ℝ}
    (ha : a x ≠ 0) (hu : ∀ᶠ y in 𝓝 x, u y ∈ Icc 0 1)
    (had : HasDerivAt a a' x) (hud : HasDerivAt u u' x) :
    HasDerivAt (fun y => path K (a y) (u y))
      (a' / xiT (coeff K) (path K (a x) (u x)) (u x) +
        speed (coeff K) 0 (path K (a x) (u x)) (u x) * u') x := by
  let t := fun y => path K (a y) (u y)
  have hux := hu.self_of_nhds
  have hc := two_lt_coeff hK
  have ht : t x ≠ 0 := path_ne_zero hK ho ha hux
  obtain ⟨f, hf, he⟩ := path_extension hK ho ha hux
  have hpair := had.prodMk hud
  have heq : t =ᶠ[𝓝 x] (fun y => f (a y,u y)) := by
    filter_upwards [hpair.continuousAt.eventually he, hu] with y hy huy
    exact hy.2 huy
  have hdiff : DifferentiableAt ℝ t x :=
    ((hf.differentiableAt (by simp)).comp x hpair.differentiableAt).congr_of_eventuallyEq heq
  have hξ := xi_chain (by linarith : coeff K ≠ 0) (base_pos ht hux) hdiff.hasDerivAt hud
  have heq' : a =ᶠ[𝓝 x] (fun y => xi (coeff K) (t y) (u y)) :=
    hu.mono fun y hy => (xi_path hK ho (a y) hy).symm
  have hd := (hξ.congr_of_eventuallyEq heq').unique had
  have ht' := transport hc ht hux
  have hT := (xiT_pos hc ht hux).ne'
  have hx : deriv t x = a' / xiT (coeff K) (t x) (u x) +
      speed (coeff K) 0 (t x) (u x) * u' := by
    rw [← hd, show xiU (coeff K) (t x) (u x) =
      -(xiT (coeff K) (t x) (u x) * speed (coeff K) 0 (t x) (u x)) by linarith]
    field_simp
    ring
  rw [← hx]
  exact hdiff.hasDerivAt

theorem hasDerivAt_path_a {K : ℕ} (hK : 1 < K) (ho : Odd K) {a u : ℝ}
    (ha : a ≠ 0) (hu : u ∈ Icc 0 1) :
    HasDerivAt (fun y => path K y u) (1 / xiT (coeff K) (path K a u) u) a := by
  simpa using path_chain hK ho ha (Eventually.of_forall fun _ => hu)
    (hasDerivAt_id' a) (hasDerivAt_const a u)

theorem path_solves {K : ℕ} (hK : 1 < K) (ho : Odd K) {a u : ℝ}
    (ha : a ≠ 0) (hu : u ∈ Ioo 0 1) :
    HasDerivAt (path K a) (speed (coeff K) 0 (path K a u) u) u := by
  have hv : ∀ᶠ v in 𝓝 u, v ∈ Icc (0 : ℝ) 1 := Icc_mem_nhds hu.1 hu.2
  simpa using path_chain hK ho ha hv (hasDerivAt_const u a) (hasDerivAt_id' u)

end Sextic.Passage
