import Extras.ResidueAffine
import Extras.ResidueDegree

/-!
# Simple zeros along an energy curve

A transverse point has two independent image directions under the complex
derivative. One comes from varying the first argument only, the other
from following a real differentiable path at common energy.
-/

noncomputable section
namespace Sextic.Residue
open Filter Topology
open Trace (val)

private theorem injective_of_two (L : Pair →L[ℂ] Pair) {x y : Pair}
    (hx : (L x).1 ≠ 0) (hy : (L y).1 = 0) (hy' : (L y).2 ≠ 0) : Function.Injective L := by
  apply (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mpr
  rintro ⟨a,b⟩
  let c := a / (L x).1
  let d := (b-c*(L x).2) / (L y).2
  refine ⟨c • x + d • y, ?_⟩
  change L (c • x + d • y) = (a,b)
  rw [map_add, map_smul, map_smul]
  apply Prod.ext
  · change c * (L x).1 + d * (L y).1 = a
    rw [hy, mul_zero, add_zero]
    exact div_mul_cancel₀ a hx
  · change c * (L x).2 + d * (L y).2 = b
    rw [show d * (L y).2 = b - c*(L x).2 from div_mul_cancel₀ _ hy']
    ring

variable {m : ℕ} (u : Scales m) (K : ℕ)

theorem comparison_bound (hm : 0 < m) (hl : ∀ i, u.L i ≠ 0) :
    {p | Transverse (energy u) (moving u K) p}.encard ≤ (6*m*(K+5*m) : ℕ) := by
  have h := transverse_bound (d := 3*m) (e := K+5*m) (by omega) (by omega)
    (energy_degree u hm hl) (moving_degree u K hm hl)
  rwa [show 2*(3*m) = 6*m by ring] at h

private theorem val_diff (p : Polynomial ℝ) (z : ℂ) : DifferentiableAt ℂ (val p) z :=
  (p.hasDerivAt_aeval z).differentiableAt

private theorem first_direction {w v : ℂ} (hw : val u.E w ≠ 0) (hv : val u.E v ≠ 0)
    (he : u.g w = u.g v) (hg : deriv u.g w ≠ 0) :
    ((fderiv ℂ (system (energy u) (moving u K)) (w,v)) (1,0)).1 ≠ 0 := by
  let V := system (energy u) (moving u K)
  have hD : DifferentiableAt ℂ V (w,v) := (smooth_system _ _).differentiable (by simp) _
  have hfst := hD.hasFDerivAt.fst.comp_hasDerivAt w
    ((hasDerivAt_id' w).prodMk (hasDerivAt_const w v))
  have eqn : (fun z => (V (z,v)).1) =ᶠ[𝓝 w]
      (fun z => (val u.E z * val u.E v) * (u.g z - u.g v)) := by
    filter_upwards [(val_diff u.E w).continuousAt.eventually_ne hw] with z hz
    exact eval_energy u hz hv
  have h₁ := ((val_diff u.E w).hasDerivAt.mul_const (val u.E v)).mul
    ((u.g_hasDerivAt hw).differentiableAt.hasDerivAt.sub_const (u.g v))
  have h₂ := h₁.congr_of_eventuallyEq eqn
  have heq := hfst.unique h₂
  change ((fderiv ℂ V (w,v)) (1,0)).1 =
    deriv (val u.E) w * val u.E v * (u.g w - u.g v) + val u.E w * val u.E v * deriv u.g w at heq
  rw [he, sub_self, mul_zero, zero_add] at heq
  rw [heq]
  exact mul_ne_zero (mul_ne_zero hw hv) hg

/-- Nonsingularity can be tested along a real differentiable path of
pairs sharing their energy. The derivative of the sum must be nonzero. -/
theorem path_transverse {w v : ℝ → ℂ} {s : ℝ} {a : ℂ}
    (hw : DifferentiableAt ℝ w s) (hv : DifferentiableAt ℝ v s)
    (hwE : val u.E (w s) ≠ 0) (hvE : val u.E (v s) ≠ 0) (hg : deriv u.g (w s) ≠ 0)
    (henergy : ∀ᶠ t in 𝓝 s, u.g (w t) = u.g (v t))
    (hzero : u.measure K (w s) + u.measure K (v s) = 0)
    (ha : HasDerivAt (fun t => u.measure K (w t) + u.measure K (v t)) a s) (hn : a ≠ 0) :
    Transverse (energy u) (moving u K) (w s,v s) := by
  let V := system (energy u) (moving u K)
  let B (t : ℝ) := (val u.E (w t) * val u.E (v t))^2
  have h₁ : DifferentiableAt ℝ (fun t => val u.E (w t)) s :=
    ((val_diff u.E (w s)).restrictScalars ℝ).comp s hw
  have h₂ : DifferentiableAt ℝ (fun t => val u.E (v t)) s :=
    ((val_diff u.E (v s)).restrictScalars ℝ).comp s hv
  have hB : DifferentiableAt ℝ B s := (h₁.mul h₂).pow 2
  have hne : B s ≠ 0 := pow_ne_zero _ (mul_ne_zero hwE hvE)
  have eqn : (fun t => V (w t,v t)) =ᶠ[𝓝 s]
      (fun t => (0,B t * (u.measure K (w t) + u.measure K (v t)))) := by
    filter_upwards [h₁.continuousAt.eventually_ne hwE, h₂.continuousAt.eventually_ne hvE,
      henergy] with t hw' hv' he'
    simp only [V, system, eval_energy u hw' hv', eval_moving u K hw' hv',
      he', sub_self, mul_zero, B]
  have hsol : V (w s,v s) = 0 := by simpa [hzero] using eqn.self_of_nhds
  let L := fderiv ℂ V (w s,v s)
  have hvd : HasFDerivAt V L (w s,v s) :=
    ((smooth_system _ _).differentiable (by simp) _).hasFDerivAt
  have hd := (hvd.restrictScalars ℝ).comp_hasDerivAt s (hw.hasDerivAt.prodMk hv.hasDerivAt)
  have hd' := (hasDerivAt_const s (0 : ℂ)).prodMk (hB.hasDerivAt.mul ha)
  have heq := hd.unique (hd'.congr_of_eventuallyEq eqn)
  change L (deriv w s,deriv v s) =
    (0,deriv B s * (u.measure K (w s) + u.measure K (v s)) + B s * a) at heq
  rw [hzero, mul_zero, zero_add] at heq
  have hx := first_direction u K hwE hvE henergy.self_of_nhds hg
  refine ⟨hsol, injective_of_two L (y := (deriv w s,deriv v s)) hx ?_ ?_⟩
  · rw [heq]
  · rw [heq]
    exact mul_ne_zero hne hn

end Sextic.Residue
