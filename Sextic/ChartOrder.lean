module

public import Sextic.Journey
public import Sextic.ReferenceGraph
public import Sextic.PassageImpulse

@[expose] public section

/-! Direction and order of the two section gates at a strip crossing. -/

noncomputable section
open Set Filter Topology Hilbert16
namespace Sextic

def crossDir (A : Degree.Data) (t : ℝ) := -Passage.direction (Degree.gPrime A t)

/-- Local traversal of each sufficiently short crossing strip. -/
def CrossReady (g : ℝ → ℝ) (A : Degree.Data) (s t z f : ℝ) : Prop :=
  ∀ c : SectionChart g A.R t z s, ∀ᶠ H in 𝓝[>] (0 : ℝ),
    Journey A s f (c.atZ (z - crossDir A t * H)) (c.atZ (z + crossDir A t * H))

variable {g : ℝ → ℝ} {A : Degree.Data} {s t z f : ℝ}

theorem SectionChart.sections (c : SectionChart g A.R t z s) (ht : t ≠ 0)
    (hc : Continuous (Degree.gPrime A)) (hn : Degree.gPrime A t ≠ 0) :
    ∀ᶠ y in 𝓝 z, Degree.Section g A s 1 (c.atZ y) := by
  have hi : Tendsto (fun y => (y, s)) (𝓝 z) (𝓝 (z, s)) :=
    (continuous_id.prodMk continuous_const).tendsto z
  have hx : Tendsto c.x (𝓝 (z, s)) (𝓝 t) := by
    simpa only [c.base] using c.smooth.continuousAt.tendsto
  filter_upwards [hi.eventually (c.smooth.eventually (by simp)),
    hi.eventually (eventually_eventually_nhds.mpr c.energy),
    (hx.comp hi).eventually (eventually_ne_nhds ht),
    (hx.comp hi).eventually (hc.continuousAt.eventually_ne hn)] with y hy he hy₀ hd
  have hs : ContDiff ℝ ⊤ (fun b : ℝ => (y, b)) := contDiff_const.prodMk contDiff_id
  refine ⟨?_, .of_forall fun _ => rfl, (hs.continuous.tendsto s).eventually he,
    neg_ne_zero.mpr hd, Or.inl (Or.inl hy₀)⟩
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hy.comp (f := fun b : ℝ => (y, b)) s hs.contDiffAt
  · exact contDiffAt_const

theorem Degree.Section.one_away {X : ℝ → Plane} (h : Degree.Section g A s 1 X) :
    Degree.Away (-2 * A.R) (X s) := by
  rcases h.safe with h | ⟨h, _⟩
  · exact h
  · norm_num at h

theorem SectionChart.atZ_near (c : SectionChart g A.R t z s) :
    Tendsto (fun y => (c.atZ y s) 0) (𝓝 z) (𝓝 t) := by
  have hx : Tendsto c.x (𝓝 (z, s)) (𝓝 t) := by
    simpa only [c.base] using c.smooth.continuousAt.tendsto
  exact hx.comp ((continuous_id.prodMk continuous_const).tendsto z)

private lemma directed_slope (h : Degree.gPrime A t ≠ 0) :
    0 < -crossDir A t * Degree.gPrime A t := by
  unfold crossDir Passage.direction
  split_ifs with hs
  · simpa using hs
  · simpa using lt_of_le_of_ne (le_of_not_gt hs) h

private lemma near_increasing {g : ℝ → ℝ} {t : ℝ} (hc : Continuous (deriv g))
    (hg : Continuous g) (hd : 0 < deriv g t) :
    ∀ᶠ x in 𝓝 t, (g x < g t → x < t) ∧ (g t < g x → t < x) := by
  obtain ⟨a, b, ht, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hd))
  have hm := strictMonoOn_of_deriv_pos (convex_Ioo a b) hg.continuousOn
    (fun _ hx => hsub (interior_subset hx))
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact ⟨(hm.lt_iff_lt hx ht).mp, (hm.lt_iff_lt ht hx).mp⟩

private theorem central_order (c : SectionChart g A.R t 0 s)
    (hg : ContDiff ℝ ⊤ g) (hR : 0 < A.R)
    (hd : ∀ x, deriv g x = Degree.gPrime A x) (hn : Degree.gPrime A t ≠ 0) :
    ∀ᶠ H in 𝓝[>] (0 : ℝ),
      (c.atZ (0 - crossDir A t * H) s) 0 < t ∧
      t < (c.atZ (0 + crossDir A t * H) s) 0 := by
  let d := crossDir A t
  let v := fun x => -d * g x
  have hv : ContDiff ℝ ⊤ v := contDiff_const.mul hg
  have hdv : 0 < deriv v t := by
    rw [show deriv v t = -d * deriv g t from
      ((hg.differentiable (by simp) t).hasDerivAt.const_mul (-d)).deriv, hd]
    exact directed_slope hn
  have he : g t = s := by simpa [c.base] using c.energy.self_of_nhds
  let X := fun y => (c.atZ y s) 0
  have hmon : ∀ᶠ y in 𝓝 (0 : ℝ), (v (X y) < v t → X y < t) ∧
      (v t < v (X y) → t < X y) :=
    c.atZ_near.eventually (near_increasing (hv.continuous_deriv (by simp)) hv.continuous hdv)
  have hen : ∀ᶠ y in 𝓝 (0 : ℝ), g (X y) + y + y ^ 2 / (4 * A.R) = s :=
    ((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).eventually c.energy
  have hdir : d = 1 ∨ d = -1 := by unfold d crossDir Passage.direction; split_ifs <;> simp
  have hnear : ∀ᶠ y in 𝓝 (0 : ℝ), (d * y < 0 → X y < t) ∧ (0 < d * y → t < X y) := by
    filter_upwards [hmon, hen, lt_mem_nhds (by linarith : -4 * A.R < 0)] with y hm heq hsmall
    have hfac : 0 < 1 + y / (4 * A.R) := by
      have h : -1 < y / (4 * A.R) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have hdiff : v (X y) - v t = d * y * (1 + y / (4 * A.R)) := by
      unfold v
      rw [he]
      linear_combination -d * heq
    exact ⟨fun h => hm.1 (sub_neg.mp (hdiff.symm ▸ mul_neg_of_neg_of_pos h hfac)),
      fun h => hm.2 (sub_pos.mp (hdiff.symm ▸ mul_pos h hfac))⟩
  have h₁ : Tendsto (fun H : ℝ => 0 - d * H) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun H : ℝ => 0 - d * H) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun H : ℝ => 0 + d * H) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun H : ℝ => 0 + d * H) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [h₁.eventually hnear, h₂.eventually hnear, self_mem_nhdsWithin] with H h₁ h₂ hH
  refine ⟨h₁.1 ?_, h₂.2 ?_⟩ <;> rcases hdir with h | h <;> simp [h] <;> exact hH

private theorem SectionChart.gate_sections (c : SectionChart g A.R t z s)
    (ht : t ≠ 0) (hg : ContDiff ℝ ⊤ g) (hd : ∀ x, deriv g x = Degree.gPrime A x)
    (hn : deriv g t ≠ 0) {B : Set ℝ} (hB : B ∈ 𝓝 t) (d : ℝ) :
    ∀ᶠ H in 𝓝[>] (0 : ℝ),
      Degree.Section g A s 1 (c.atZ (z - d * H)) ∧
      Degree.Section g A s 1 (c.atZ (z + d * H)) ∧
      (c.atZ (z - d * H) s) 0 ∈ B ∧ (c.atZ (z + d * H) s) 0 ∈ B := by
  have hc : Continuous (Degree.gPrime A) := by
    rw [← funext hd]
    exact hg.continuous_deriv (by simp)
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

/-- Central gates straddle the real root in the order of increasing
horizontal coordinate. They may be chosen within any neighborhood. -/
theorem CrossReady.central {B : Set ℝ} (hr : CrossReady g A s t 0 f)
    (ht : t ≠ 0) (hg : ContDiff ℝ ⊤ g) (hR : 0 < A.R)
    (hd : ∀ x, deriv g x = Degree.gPrime A x)
    (hn : deriv g t ≠ 0) (hs : g t = s) (hB : B ∈ 𝓝 t) :
    ∃ X Y : ℝ → Plane, Degree.Section g A s 1 X ∧ Degree.Section g A s 1 Y ∧
      X s 0 ∈ B ∧ Y s 0 ∈ B ∧ X s 0 < t ∧ t < Y s 0 ∧
      -2 * A.R < X s 1 ∧ -2 * A.R < Y s 1 ∧ Journey A s f X Y := by
  obtain ⟨c⟩ := SectionChart.exists_chart (R := A.R) (z := 0) (s := s)
    hg.contDiffAt hn (by simpa)
  have ho := central_order c hg hR hd ((hd t).symm.trans_ne hn)
  have hl := c.gate_sections ht hg hd hn hB (crossDir A t)
  have hc : ∀ᶠ H in 𝓝[>] (0 : ℝ),
      -2 * A.R < 0 - crossDir A t * H ∧ -2 * A.R < 0 + crossDir A t * H := by
    have hm : Continuous (fun H => 0 - crossDir A t * H) := by fun_prop
    have hp : Continuous (fun H => 0 + crossDir A t * H) := by fun_prop
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact (continuousAt_const.eventually_lt hm.continuousAt (by simpa)).and
      (continuousAt_const.eventually_lt hp.continuousAt (by simpa))
  obtain ⟨H, hJ, h₁, h₂, h₃⟩ := ((hr c).and (hl.and (ho.and hc))).exists
  exact ⟨_, _, h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2, h₂.1, h₂.2, h₃.1, h₃.2, hJ⟩

/-- The two turning gates lie on opposite graphs. The horizontal
coordinates of both remain close to the turning point. -/
theorem CrossReady.turn {B : Set ℝ} (hr : CrossReady g A s t (-2 * A.R) f)
    (ht : t ≠ 0) (hg : ContDiff ℝ ⊤ g) (_hR : 0 < A.R)
    (hd : ∀ x, deriv g x = Degree.gPrime A x)
    (hn : deriv g t ≠ 0) (hs : g t = A.R + s) (hB : B ∈ 𝓝 t) :
    ∃ X Y : ℝ → Plane, Degree.Section g A s 1 X ∧ Degree.Section g A s 1 Y ∧
      X s 0 ∈ B ∧ Y s 0 ∈ B ∧
      crossDir A t * (X s 1 + 2 * A.R) < 0 ∧ 0 < crossDir A t * (Y s 1 + 2 * A.R) ∧
      Journey A s f X Y := by
  have he : g t + (-2 * A.R) + (-2 * A.R) ^ 2 / (4 * A.R) = s := by
    rw [hs]
    field_simp
    ring
  obtain ⟨c⟩ := SectionChart.exists_chart hg.contDiffAt hn he
  have hl := c.gate_sections ht hg hd hn hB (crossDir A t)
  obtain ⟨H, hJ, h₁, hpos⟩ := ((hr c).and (hl.and self_mem_nhdsWithin)).exists
  have hd' : crossDir A t = 1 ∨ crossDir A t = -1 := by
    unfold crossDir Passage.direction
    split_ifs <;> simp
  refine ⟨_, _, h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2, ?_, ?_, hJ⟩
  · change crossDir A t * (-2 * A.R - crossDir A t * H + 2 * A.R) < 0
    rcases hd' with h | h <;> rw [h] <;> linarith [show 0 < H from hpos]
  · change 0 < crossDir A t * (-2 * A.R + crossDir A t * H + 2 * A.R)
    rcases hd' with h | h <;> rw [h] <;> linarith [show 0 < H from hpos]

end Sextic
