module

public import Sextic.ClockBounds
public import Sextic.Trap

@[expose] public section

/-! From either vertical side to the middle of the upper arc. -/
noncomputable section
open Set Filter Topology Hilbert16
namespace Sextic

private lemma trap_bounds {σ M N : ℝ} (hd : σ=1 ∨ σ= -1) (hN : 0 < N)
    {x : Plane} (hx : x ∈ trap σ M N) :
    |x 0| ≤ 1 ∧ |x 1| ≤ M+N ∧ M ≤ M+N*(1+σ*x 0) := by
  obtain ⟨⟨hl, hr⟩, hz⟩ := hx
  refine ⟨abs_le.mpr ?_, ?_, ?_⟩
  · rcases hd with rfl|rfl <;> constructor <;> linarith
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hN.le hr]
  · exact le_add_of_nonneg_right (mul_nonneg hN.le (by linarith))

theorem cleared_cross {A : Degree.Data} (ha : A.regular) {M N : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hR : M+N < A.R)
    (hG : ∀ t, |t| ≤ 1 → |Degree.gPrime A t| < N/2) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), 0 < p.1 → 0 < p.2 →
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ x : Plane, σ*x 0= -1 → |x 1| ≤ M →
      ∃ T > 0, ∃ z : ℝ → Plane, z 0=x ∧ z T 0=0 ∧ |z T 1| ≤ M+N ∧
        (∀ t ∈ Icc 0 T, HasDerivAt z
          (σ • velocity (Degree.clearedField (Passage.perturbed A p.1 p.2)) (z t)) t) ∧
        ∀ t ∈ Ioo 0 T, σ*z t 0 < 0 := by
  filter_upwards [Clock.estimates ha hM hN hR hG] with p hp hr he σ hd x hx hy
  let a := Passage.perturbed A p.1 p.2
  let V := Degree.clearedField a
  have ha' : a.regular := Degree.perturbed_regular ha hr p.2
  have hb (y : Plane) (ht : y ∈ trap σ M N) := trap_bounds hd hN ht
  have hv (y : Plane) (ht : y ∈ trap σ M N) :
      0 < velocity V y 0 - Degree.L a (y 0) (y 1) * velocity V y 1 :=
    (hp hr he y (hb y ht).1 (hb y ht).2.1).1
  have hc := horizontal_clock ha' (contDiff_velocity V).continuous (compact_trap hd hN.le) hv
  refine trap_cross hd hN.le ?_ ?_ hc hx hy
  · intro y ht hs
    have hsq : y 0 ^ 2 = 1 := by
      rcases hd with rfl|rfl
      · rw [one_mul] at hs
        norm_num [hs]
      · have : y 0 = 1 := by linarith
        simp [this]
    simpa [Degree.L,hsq] using (hv y ht)
  · intro y ht hs
    exact (hp hr he y (hb y ht).1 (hb y ht).2.1).2 (hs.symm ▸ (hb y ht).2.2)

end Sextic
