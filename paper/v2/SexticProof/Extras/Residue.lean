import Extras.ResiduePath

/-!
# The conjugate-branch comparison

At a simple zero of the real part of the moving contribution, a local
inverse-energy branch and its conjugate give a transverse affine
intersection. Projecting the bounded set of such intersections to the
energy axis bounds the total number of distinct simple energies, even
if different branches are used on different intervals.
-/

noncomputable section
namespace Sextic.Residue
open Filter Topology
open Trace (val)

variable {m : ℕ} (u : Scales m) (K : ℕ)

private theorem denom_conj {z : ℂ} (h : val u.E z ≠ 0) :
    val u.E (starRingEnd ℂ z) ≠ 0 := by
  rw [Scales.val_conj]
  simpa using h

private theorem energy_conj {z : ℂ} (h : val u.E z ≠ 0) :
    u.g (starRingEnd ℂ z) = starRingEnd ℂ (u.g z) := by
  rw [u.g_eq_div h, u.g_eq_div (denom_conj u h), map_div₀, Scales.val_conj, Scales.val_conj]

private theorem inverse_regular {w : ℝ → ℂ} {s : ℝ}
    (hw : DifferentiableAt ℝ w s) (hwE : val u.E (w s) ≠ 0)
    (henergy : ∀ᶠ t in 𝓝 s, u.g (w t) = (t:ℂ)) : deriv u.g (w s) ≠ 0 := by
  have hd := (u.g_hasDerivAt hwE).differentiableAt.hasDerivAt.comp s hw.hasDerivAt
  have hc : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 s :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have he := hd.unique (hc.congr_of_eventuallyEq henergy)
  intro h
  simp [h] at he

/-- A simple zero of the real part on a regular inverse branch. -/
def SimpleBranch (w : ℝ → ℂ) (s : ℝ) : Prop :=
  DifferentiableAt ℝ w s ∧ val u.E (w s) ≠ 0 ∧
    (∀ᶠ t in 𝓝 s, u.g (w t) = (t:ℂ)) ∧ (u.measure K (w s)).re = 0 ∧
    deriv (fun t => (u.measure K (w t)).re) s ≠ 0

theorem conjugate_transverse {w : ℝ → ℂ} {s : ℝ} (h : SimpleBranch u K w s) :
    Transverse (energy u) (moving u K) (w s, starRingEnd ℂ (w s)) := by
  rcases h with ⟨hw,hE,he,h0,hd⟩
  let v (t : ℝ) := starRingEnd ℂ (w t)
  let f (t : ℝ) := (u.measure K (w t)).re
  have hv : DifferentiableAt ℝ v s := Complex.conjCLE.differentiableAt.comp s hw
  have hg : ∀ᶠ t in 𝓝 s, u.g (w t) = u.g (v t) := by
    have hcon : ContinuousAt (fun t => val u.E (w t)) s :=
      (u.E.hasDerivAt_aeval (w s)).continuousAt.comp hw.continuousAt
    filter_upwards [he, hcon.eventually_ne hE] with t ht hEt
    rw [show v t = starRingEnd ℂ (w t) from rfl, energy_conj u hEt, ht, Complex.conj_ofReal]
  have hsum (t : ℝ) : u.measure K (w t) + u.measure K (v t) = ((2*f t : ℝ) : ℂ) := by
    rw [show v t = starRingEnd ℂ (w t) from rfl, Scales.measure_conj, Complex.add_conj]
  have hz : u.measure K (w s) + u.measure K (v s) = 0 := by rw [hsum, show f s = 0 from h0]; simp
  have hf : HasDerivAt f (deriv f s) s := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
  have hsum' : HasDerivAt (fun t => u.measure K (w t) + u.measure K (v t))
      ((2*deriv f s : ℝ) : ℂ) s := by
    simp only [hsum]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hf.const_mul 2)
  exact path_transverse u K (w := w) (v := v) (s := s) hw hv hE (denom_conj u hE) (inverse_regular u hw hE he)
    hg hz hsum' (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero hd))

/-- Comparison in §8.2, counting distinct simple real energies over
all choices of the conjugate pair. -/
theorem simple_energies_bound (hm : 0 < m) (hl : ∀ i, u.L i ≠ 0) :
    {s : ℝ | ∃ w, SimpleBranch u K w s}.encard ≤ (6*m*(K+5*m) : ℕ) := by
  let Z := {p | Transverse (energy u) (moving u K) p}
  let proj := fun p : Pair => (u.g p.1).re
  have hs : {s : ℝ | ∃ w, SimpleBranch u K w s} ⊆ proj '' Z := by
    rintro s ⟨w,hw⟩
    refine ⟨(w s,starRingEnd ℂ (w s)), conjugate_transverse u K (w := w) (s := s) hw, ?_⟩
    change (u.g (w s)).re = s
    rw [hw.2.2.1.self_of_nhds, Complex.ofReal_re]
  exact (Set.encard_mono hs).trans ((Set.encard_image_le _ _).trans (comparison_bound u K hm hl))

end Sextic.Residue
