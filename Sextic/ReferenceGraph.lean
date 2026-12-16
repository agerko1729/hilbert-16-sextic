module

public import Sextic.DegreeLeg
public import Sextic.SectionChart
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Upper and lower reference arcs

The horizontal coordinate is used first as a parameter on each open
graph. A positive change of time then gives arcs of the reference ODE.
-/

noncomputable section
open Set Filter Topology Hilbert16
namespace Sextic.Degree

def graphHeight (g : ℝ → ℝ) (R s v t : ℝ) :=
  -2 * R + 2 * v * Real.sqrt (R * (R + s - g t))

variable {g : ℝ → ℝ} {R s v t z : ℝ} {A : Data} {x y : Plane}

theorem energy_sq (hR : 0 < R) (h : g t + z + z ^ 2 / (4 * R) = s) :
    (z + 2 * R) ^ 2 = 4 * (R * (R + s - g t)) := by
  field_simp at h
  nlinarith only [h]

theorem energy_sublevel (hR : 0 < R) (h : g t + z + z ^ 2 / (4 * R) = s)
    (hz : z ≠ -2 * R) : g t < R + s := by
  have hs := energy_sq hR h
  have hn : z + 2 * R ≠ 0 := by intro he; apply hz; linarith
  nlinarith [sq_pos_of_ne_zero hn]

theorem graphHeight_eq (hR : 0 < R) (hv : v = 1 ∨ v = -1)
    (h : g t + z + z ^ 2 / (4 * R) = s) (hz : 0 < v * (z + 2 * R)) :
    graphHeight g R s v t = z := by
  have hs := energy_sq hR h
  have hnon : 0 ≤ R * (R + s - g t) := by nlinarith [sq_nonneg (z + 2 * R)]
  have he := Real.sq_sqrt hnon
  have hp := Real.sqrt_nonneg (R * (R + s - g t))
  unfold graphHeight
  rcases hv with rfl | rfl <;> nlinarith

theorem graphHeight_upper (hR : 0 < R) (h : g t < R + s) :
    -2 * R < graphHeight g R s 1 t := by
  have hp := Real.sqrt_pos.mpr (mul_pos hR (sub_pos.mpr h))
  unfold graphHeight
  linarith

theorem graphHeight_ne_zero (hR : 0 < R) (h : g t < R + s) (hne : g t ≠ s) :
    graphHeight g R s 1 t ≠ 0 := by
  have he := Real.sq_sqrt (mul_pos hR (sub_pos.mpr h)).le
  unfold graphHeight
  intro hz
  have hsq : Real.sqrt (R * (R + s - g t)) = R := by linarith
  rw [hsq] at he
  apply hne
  nlinarith

theorem graphHeight_lower (hR : 0 < R) (h : g t < R + s) :
    graphHeight g R s (-1) t < -2 * R := by
  have hp := Real.sqrt_pos.mpr (mul_pos hR (sub_pos.mpr h))
  unfold graphHeight
  linarith

def graphCurve (g : ℝ → ℝ) (R s v t : ℝ) : Plane := ![v * t, graphHeight g R s v (v * t)]

def graphClock (g : ℝ → ℝ) (R s v t : ℝ) : ℝ :=
  R / Real.sqrt (R * (R + s - g (v * t)))

theorem graphCurve_deriv (hR : 0 < A.R) (hv : v = 1 ∨ v = -1)
    (hd : HasDerivAt g (gPrime A (v * t)) (v * t)) (h : g (v * t) < A.R + s) :
    HasDerivAt (graphCurve g A.R s v)
      (graphClock g A.R s v t • reference A (graphCurve g A.R s v t)) t := by
  have hp := mul_pos hR (sub_pos.mpr h)
  have hne := (Real.sqrt_pos.mpr hp).ne'
  have h₀ : HasDerivAt (fun t => v * t) v t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul v
  have h₁ := ((((hd.comp t h₀).const_sub (A.R + s)).const_mul A.R).sqrt hp.ne')
  have h₂ := (h₁.const_mul (2 * v)).const_add (-2 * A.R)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun t => v * t)
      (graphClock g A.R s v t * (1 + graphHeight g A.R s v (v * t) / (2 * A.R))) t
    convert h₀ using 1
    unfold graphClock graphHeight
    generalize Real.sqrt (A.R * (A.R + s - g (v * t))) = b at hne ⊢
    field_simp
    ring
  · change HasDerivAt (fun t => graphHeight g A.R s v (v * t))
      (graphClock g A.R s v t * -gPrime A (v * t)) t
    change HasDerivAt (fun t => graphHeight g A.R s v (v * t)) _ t at h₂
    convert h₂ using 1
    unfold graphClock
    simp only [Function.comp_apply]
    rcases hv with rfl | rfl <;> ring

private theorem graphCurve_label (hR : 0 < R) (hv : v = 1 ∨ v = -1)
    (h : energy g R x = s) (hz : 0 < v * (x 1 + 2 * R)) :
    graphCurve g R s v (v * x 0) = x := by
  have he : v * (v * x 0) = x 0 := by rcases hv with rfl | rfl <;> ring
  have hh := graphHeight_eq hR hv h hz
  unfold graphCurve
  rw [he, hh]
  funext i
  fin_cases i <;> rfl

private theorem graph_leg (hR : 0 < A.R) (hv : v = 1 ∨ v = -1)
    (hg : ∀ t, HasDerivAt g (gPrime A t) t) (hxy : v * x 0 < v * y 0)
    (hx : energy g A.R x = s) (hxv : 0 < v * (x 1 + 2 * A.R))
    (hy : energy g A.R y = s) (hyv : 0 < v * (y 1 + 2 * A.R))
    (hlow : ∀ t ∈ Icc (v * x 0) (v * y 0), g (v * t) < A.R + s)
    (hne : ∀ t ∈ Icc (v * x 0) (v * y 0),
      graphHeight g A.R s v (v * t) ≠ 0 ∧ graphHeight g A.R s v (v * t) ≠ -2 * A.R)
    (hsafe : ∀ t ∈ Ioo (v * x 0) (v * y 0), Away (-2 * A.R) (graphCurve g A.R s v t)) :
    ReferenceLeg A (-2 * A.R) x y := by
  have hp (t : ℝ) (ht : t ∈ Icc (v * x 0) (v * y 0)) :=
    Real.sqrt_pos.mpr (mul_pos hR (sub_pos.mpr (hlow t ht)))
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hc' : ContinuousOn (graphClock g A.R s v) (Icc (v * x 0) (v * y 0)) :=
    continuousOn_const.div (continuous_const.mul
      (continuous_const.sub (hc.comp (continuous_const.mul continuous_id)))).sqrt.continuousOn
      (fun t ht => (hp t ht).ne')
  obtain ⟨T, hT, e, he₀, heT, hd⟩ := reparam_arc hxy hc'
    (fun t ht => div_pos hR (hp t ht))
    (fun t ht => graphCurve_deriv hR hv (hg _) (hlow t ht))
  refine ⟨T, hT, graphCurve g A.R s v ∘ e, ?_, ?_, hd, ?_, ?_⟩
  · rw [Function.comp_apply, he₀, graphCurve_label hR hv hx hxv]
  · rw [Function.comp_apply, heT, graphCurve_label hR hv hy hyv]
  · intro t ht
    exact hne (e t) ⟨he₀ ▸ e.monotone ht.1, heT ▸ e.monotone ht.2⟩
  · intro t ht
    exact hsafe (e t) ⟨he₀ ▸ e.strictMono ht.1, heT ▸ e.strictMono ht.2⟩

theorem upper_leg (hR : 0 < A.R) (hg : ∀ t, HasDerivAt g (gPrime A t) t)
    (hxy : x 0 < y 0) (hx : energy g A.R x = s) (hxv : -2 * A.R < x 1)
    (hy : energy g A.R y = s) (hyv : -2 * A.R < y 1)
    (hlow : ∀ t ∈ Icc (x 0) (y 0), g t < A.R + s)
    (hne : ∀ t ∈ Icc (x 0) (y 0), g t ≠ s) : ReferenceLeg A (-2 * A.R) x y := by
  apply graph_leg hR (v := 1) (Or.inl rfl) hg (by simpa) hx (by linarith) hy (by linarith)
  · simpa only [one_mul] using hlow
  · simp only [one_mul]
    exact fun t ht => ⟨graphHeight_ne_zero hR (hlow t ht) (hne t ht),
      (graphHeight_upper hR (hlow t ht)).ne'⟩
  · simp only [one_mul]
    intro t ht
    right
    change -2 * A.R < graphHeight g A.R s 1 (1 * t)
    rw [one_mul]
    exact graphHeight_upper hR (hlow t (Ioo_subset_Icc_self ht))

theorem lower_leg (hR : 0 < A.R) (hg : ∀ t, HasDerivAt g (gPrime A t) t)
    (hxy : y 0 < x 0) (hx : energy g A.R x = s) (hxv : x 1 < -2 * A.R)
    (hy : energy g A.R y = s) (hyv : y 1 < -2 * A.R)
    (hlow : ∀ t ∈ Icc (y 0) (x 0), g t < A.R + s)
    (hsafe : x 0 ≤ 0 ∨ 0 ≤ y 0) : ReferenceLeg A (-2 * A.R) x y := by
  have hl : ∀ t ∈ Icc (-1 * x 0) (-1 * y 0), g (-1 * t) < A.R + s :=
    fun t ht => hlow _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  apply graph_leg hR (v := -1) (Or.inr rfl) hg (by linarith) hx (by linarith) hy (by linarith) hl
  · intro t ht
    have h := graphHeight_lower hR (hl t ht)
    exact ⟨(h.trans (by linarith)).ne, h.ne⟩
  · intro t ht
    left
    change -1 * t ≠ 0
    rcases hsafe with h | h <;> linarith [ht.1, ht.2]

end Sextic.Degree
