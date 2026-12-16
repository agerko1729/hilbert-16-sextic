import Sextic.PassageReady
import Extras.AvoidTurnCore
import Extras.AvoidTurnEnergy

/-!
# The two turns outside the rectangle

When the turn abscissa lies outside the unit interval, the entire strip
and both tails stay outside the rectangle. Their energy derivative
is the same as for the reference turn.
-/

noncomputable section
open Set Filter Topology Hilbert16
namespace Sextic.Avoid
open Passage

/-- Local traversal of each sufficiently short crossing strip. -/
def TurnReady (g : ℝ → ℝ) (A : Degree.Data) (s t z f : ℝ) : Prop :=
  ∀ c : SectionChart g A.R t z s, ∀ᶠ H in 𝓝[>] (0 : ℝ),
    Journey A s f (c.atZ (z - crossDir A t * H)) (c.atZ (z + crossDir A t * H))

variable {g : ℝ → ℝ} {A : Degree.Data} {s t z : ℝ} {K : ℕ}

private theorem ready_of_strip (hA : A.regular) (hg : ContDiff ℝ ⊤ g)
    (hd : ∀ x, deriv g x = Degree.gPrime A x) (ht : 1 < |t|) (hn : Degree.gPrime A t ≠ 0)
    (hz : z = 0 ∨ z = -2*A.R) {F : Transition} {f : ℝ} (hj : Transition.Jet F t f)
    (hl : ∀ᶠ p in 𝓝 (Transition.base t), 0 < p.1.1 →
      Leg (perturbed A p.1.1 p.1.2) (-2*A.R)
        ![p.2,z - crossDir A t*p.1.1^2] ![F p,z + crossDir A t*p.1.1^2]) :
    TurnReady g A s t z (Degree.gPrime A t * f) := by
  intro c
  let b := crossDir A t
  let U := fun r : ℝ => z - b*r^2
  let V := fun r : ℝ => z + b*r^2
  have hU : ContDiff ℝ ⊤ U := contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))
  have hV : ContDiff ℝ ⊤ V := contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  have hu : U 0 = z := by simp [U]
  have hv : V 0 = z := by simp [V]
  have hm := Gates.strip_move_avoid c hg hU hV hu hv hj hl
  have hb : b^2 = 1 := by simp [b,crossDir]
  have htail := Gates.tail_move_avoid c hA hg hd ht (crossDir_positive hn)
  have h₁ : Tendsto (fun H : ℝ => (z-b*H,z)) (𝓝[>] 0) (𝓝 (z,z)) := by
    have h : Continuous (fun H : ℝ => (z-b*H,z)) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun H : ℝ => (z,z+b*H)) (𝓝[>] 0) (𝓝 (z,z)) := by
    have h : Continuous (fun H : ℝ => (z,z+b*H)) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [h₁.eventually htail,h₂.eventually htail,Tail.bands A hA.2.2.1 hz hb]
    with H hleft hright hband
  have hin := hleft (fun _ => z-b*H) U contDiff_const hU (by rw [hu])
    (hband.mono fun _ hr h => (hr h).1)
  have hout := hright V (fun _ => z+b*H) hV contDiff_const (by rw [hv])
    (hband.mono fun _ hr h => (hr h).2)
  have hne := abs_pos.mp (zero_lt_one.trans ht)
  have h := (hin.join hm (Gates.gate_continuous c hU.continuous hu) (Gates.gate_away c hne hu)).join
    hout (Gates.gate_continuous c hV.continuous hv) (Gates.gate_away c hne hv)
  rw [zero_add,add_zero,hd] at h
  exact h

theorem outer_ready (hA : A.regular) (hk : (K:ℝ) = A.K)
    (hg : ContDiff ℝ ⊤ g) (hd : ∀ x, deriv g x = Degree.gPrime A x)
    (ht : 1 < |t|) (hn : Degree.gPrime A t ≠ 0) :
    TurnReady g A s t (-2*A.R)
      (-Real.pi / (2 * K) * direction (Degree.gPrime A t) * A.S.eval t) := by
  obtain ⟨F,hj,hl⟩ := outer_transition_avoid A K t hA.2.2.1 hA.2.1 hk hA.2.2.2 ht hn
  have h := ready_of_strip (s := s) hA hg hd ht hn (Or.inr rfl) hj hl
  rw [mul_div_cancel₀ _ hn] at h
  exact h

private theorem turn_gates (c : SectionChart g A.R t z s)
    (ht : t ≠ 0) (hg : ContDiff ℝ ⊤ g) (hd : ∀ x, deriv g x = Degree.gPrime A x)
    (hn : deriv g t ≠ 0) {B : Set ℝ} (hB : B ∈ 𝓝 t) (d : ℝ) :
    ∀ᶠ H in 𝓝[>] (0 : ℝ),
      Degree.Section g A s 1 (c.atZ (z - d * H)) ∧
      Degree.Section g A s 1 (c.atZ (z + d * H)) ∧
      (c.atZ (z - d * H) s) 0 ∈ B ∧ (c.atZ (z + d * H) s) 0 ∈ B := by
  have hc : Continuous (Degree.gPrime A) := by
    rw [← funext hd]
    exact hg.continuous_deriv le_top
  have hsec := c.sections ht hc ((hd t).symm.trans_ne hn)
  have hnear := c.atZ_near.eventually hB
  have h₁ : Tendsto (fun H : ℝ => z - d * H) (𝓝[>] 0) (𝓝 z) := by
    have h : Continuous (fun H : ℝ => z - d * H) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun H : ℝ => z + d * H) (𝓝[>] 0) (𝓝 z) := by
    have h : Continuous (fun H : ℝ => z + d * H) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  exact (h₁.eventually hsec).and ((h₂.eventually hsec).and
    ((h₁.eventually hnear).and (h₂.eventually hnear)))

/-- The two turning gates lie on opposite graphs. The horizontal
coordinates of both remain close to the turning point. -/
theorem turn {B : Set ℝ} (hA : A.regular) (hk : (K:ℝ) = A.K)
    (ht : 1 < |t|) (hg : ContDiff ℝ ⊤ g) (hR : 0 < A.R)
    (hd : ∀ x, deriv g x = Degree.gPrime A x)
    (hn : deriv g t ≠ 0) (hs : g t = A.R + s) (hB : B ∈ 𝓝 t) :
    ∃ X Y : ℝ → Plane, Degree.Section g A s 1 X ∧ Degree.Section g A s 1 Y ∧
      X s 0 ∈ B ∧ Y s 0 ∈ B ∧
      crossDir A t * (X s 1 + 2 * A.R) < 0 ∧ 0 < crossDir A t * (Y s 1 + 2 * A.R) ∧
      Journey A s (-Real.pi / (2 * K) * Passage.direction (Degree.gPrime A t) * A.S.eval t) X Y := by
  have hr := outer_ready (s := s) hA hk hg hd ht ((hd t).symm.trans_ne hn)
  have he : g t + (-2 * A.R) + (-2 * A.R) ^ 2 / (4 * A.R) = s := by
    rw [hs]
    field_simp
    ring
  obtain ⟨c⟩ := SectionChart.exists_chart hg.contDiffAt hn he
  have hl := turn_gates c (abs_pos.mp (zero_lt_one.trans ht)) hg hd hn hB (crossDir A t)
  obtain ⟨H, hJ, h₁, hpos⟩ := ((hr c).and (hl.and self_mem_nhdsWithin)).exists
  have hd' : crossDir A t = 1 ∨ crossDir A t = -1 := by
    unfold crossDir Passage.direction
    split_ifs <;> simp
  refine ⟨_, _, h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2, ?_, ?_, hJ⟩
  · change crossDir A t * (-2 * A.R - crossDir A t * H + 2 * A.R) < 0
    rcases hd' with h | h <;> rw [h] <;> linarith [show 0 < H from hpos]
  · change 0 < crossDir A t * (-2 * A.R + crossDir A t * H + 2 * A.R)
    rcases hd' with h | h <;> rw [h] <;> linarith [show 0 < H from hpos]

end Sextic.Avoid
