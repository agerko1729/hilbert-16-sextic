module

public import Sextic.ChartOrder
public import Sextic.FarGeometry
public import Sextic.DegreeBottom

@[expose] public section

/-!
# Traversal of the reference oval

Begin on the lower graph at zero abscissa. After the left turn,
visit the real roots of the selected energy in increasing order.
After the right turn, travel to zero on the lower graph. The two
lower legs meet the bottom section only at their respective endpoints.
-/

noncomputable section
open Set Filter Topology Hilbert16
namespace Sextic

def OrdinaryReady (g : ℝ → ℝ) (A : Degree.Data) (s : ℝ) : Prop :=
  ∀ {i j : Fin 2} {X Y : ℝ → Plane}, Degree.Section g A s i X → Degree.Section g A s j Y →
    Degree.ReferenceLeg A (-2 * A.R) (X s) (Y s) → Journey A s 0 X Y

variable {g : ℝ → ℝ} {A : Degree.Data} {s : ℝ} {f : ℝ → ℝ}

/-- Order all upper crossings by abscissa. The next pair of gates fits
between the current section and every remaining crossing. -/
theorem upper_journey (hg : ContDiff ℝ ⊤ g) (hd : ∀ t, deriv g t = Degree.gPrime A t)
    (hR : 0 < A.R) (hord : OrdinaryReady g A s)
    (hcross : ∀ t, g t = s → t ≠ 0 ∧ deriv g t ≠ 0 ∧ CrossReady g A s t 0 (f t))
    (B : Finset ℝ) :
    ∀ {X Y : ℝ → Plane}, Degree.Section g A s 1 X → Degree.Section g A s 1 Y →
      -2 * A.R < X s 1 → -2 * A.R < Y s 1 → X s 0 < Y s 0 →
      (∀ t ∈ Icc (X s 0) (Y s 0), g t < A.R + s) →
      (∀ t ∈ B, t ∈ Ioo (X s 0) (Y s 0) ∧ g t = s) →
      (∀ t ∈ Icc (X s 0) (Y s 0), g t = s → t ∈ B) →
      Journey A s (∑ t ∈ B, f t) X Y := by
  classical
  have hder (t : ℝ) : HasDerivAt g (Degree.gPrime A t) t := by
    rw [← hd]
    exact (hg.differentiable (by simp) t).hasDerivAt
  induction B using Finset.induction_on_min with
  | empty =>
    intro X Y hX hY hx hy hxy hlow _ hall
    rw [Finset.sum_empty]
    exact hord hX hY (Degree.upper_leg hR hder hxy hX.label.self_of_nhds hx
      hY.label.self_of_nhds hy hlow (fun t ht he => Finset.notMem_empty t (hall t ht he)))
  | insert a B hmin ih =>
    intro X Y hX hY hx hy hxy hlow hB hall
    obtain ⟨hpos, he⟩ := hB a (Finset.mem_insert_self _ _)
    obtain ⟨hne, hdn, hr⟩ := hcross a he
    have haB : a ∉ B := fun h => lt_irrefl _ (hmin a h)
    let N := {u : ℝ | u ∈ Ioo (X s 0) (Y s 0) ∧ ∀ t ∈ B, u < t}
    have hn : N ∈ 𝓝 a := by
      have h : ∀ᶠ u in 𝓝 a, ∀ t ∈ B, u < t :=
        (Filter.eventually_all_finite B.finite_toSet).mpr fun t ht => gt_mem_nhds (hmin t ht)
      exact inter_mem (Ioo_mem_nhds hpos.1 hpos.2) h
    obtain ⟨L, R, hL, hS, hlN, hrN, hla, har, hl, hr', hJ⟩ :=
      hr.central hne hg hR hd hdn he hn
    have hlowL : ∀ t ∈ Icc (X s 0) (L s 0), g t < A.R + s :=
      fun t ht => hlow t ⟨ht.1, ht.2.trans hlN.1.2.le⟩
    have hclear : ∀ t ∈ Icc (X s 0) (L s 0), g t ≠ s := by
      intro t ht heq
      rcases Finset.mem_insert.mp (hall t ⟨ht.1, ht.2.trans hlN.1.2.le⟩ heq) with h | h
      · exact (ht.2.trans_lt hla).ne h
      · exact (not_lt_of_ge ht.2) (hlN.2 t h)
    have hfirst := hord hX hL (Degree.upper_leg hR hder hlN.1.1 hX.label.self_of_nhds hx
      hL.label.self_of_nhds hl hlowL hclear)
    have hrest : Journey A s (∑ t ∈ B, f t) R Y := by
      apply ih hS hY hr' hy hrN.1.2
      · exact fun t ht => hlow t ⟨hrN.1.1.le.trans ht.1, ht.2⟩
      · intro t ht
        obtain ⟨ht', he'⟩ := hB t (Finset.mem_insert_of_mem ht)
        exact ⟨⟨hrN.2 t ht, ht'.2⟩, he'⟩
      · intro t ht he'
        exact (Finset.mem_insert.mp (hall t ⟨hrN.1.1.le.trans ht.1, ht.2⟩ he')).resolve_left
          (har.trans_le ht.1).ne'
    rw [Finset.sum_insert haB]
    simpa using (hfirst.join hJ hL.smooth.continuousAt hL.one_away).join
      hrest hS.smooth.continuousAt hS.one_away

variable {m K : ℕ}

theorem Scales.gReal_zero {u : Scales m} (hp : ∀ j, 0 < u.p2 j) : u.gReal 0 = m := by
  simp [Scales.gReal, fun j => (hp j).ne']

theorem Scales.gReal_smooth {u : Scales m} (hp : ∀ j, 0 < u.p2 j) : ContDiff ℝ ⊤ u.gReal := by
  rw [funext (u.gReal_eq_div hp)]
  exact (Turning.smoothPoly u.N).div (Turning.smoothPoly u.E) (fun t => (u.E_pos hp t).ne')

theorem Turning.Geometry.sublevel {u : Scales m} {v : Turning.Far u} {h t : ℝ}
    (hr : Turning.Geometry v h s) (ht : u.gReal t < Turning.radius u h + s) :
    t ∈ Ioo (v.minus.t h s) (v.plus.t h s) := by
  have hi : t ∈ Icc (v.minus.t h s) (v.plus.t h s) :=
    by_contra fun hn => (not_lt_of_ge ht.le) (hr.outside t hn)
  exact ⟨lt_of_le_of_ne hi.1 (fun he => ht.ne (he ▸ hr.left_eq)),
    lt_of_le_of_ne hi.2 (fun he => ht.ne (he.symm ▸ hr.right_eq))⟩

/-- One complete circuit. Each central contribution is counted once,
and the two turning contributions enter with their actual orientation. -/
theorem reference_circuit (a : Spectrum m K) (v : Turning.Far a.u) {h l r : ℝ}
    (hR : (m : ℝ) < A.R) (hR' : A.R = Turning.radius a.u h)
    (hd : ∀ t, deriv a.u.gReal t = Degree.gPrime A t) (hgeom : Turning.Geometry v h s)
    {i : Fin (m - 1)} {θ : ℝ} (hθ : θ ∈ window K) (hs : s = phaseEnergy a.e i θ)
    (hord : OrdinaryReady a.u.gReal A s)
    (hleft : CrossReady a.u.gReal A s (v.minus.t h s) (-2 * A.R) l)
    (hright : CrossReady a.u.gReal A s (v.plus.t h s) (-2 * A.R) r)
    (hmid : ∀ t, a.u.gReal t = s → CrossReady a.u.gReal A s t 0 (f t)) :
    Journey A s (l + ((a.u.realRoots s).map f).sum + r) (bottom m A.R) (bottom m A.R) := by
  have hpos : 0 < A.R := (Nat.cast_nonneg m).trans_lt hR
  have hspos : 0 < s := hs.symm ▸ (phaseEnergy_bounds (a.small i) θ).1
  have hg := Scales.gReal_smooth a.ppos
  have hder (t : ℝ) : HasDerivAt a.u.gReal (Degree.gPrime A t) t := by
    rw [← hd]
    exact (hg.differentiable (by simp) t).hasDerivAt
  have ho := a.oriented i θ hθ
  have hroots := a.roots i θ hθ
  rw [← hs] at ho hroots
  have hcross (t : ℝ) (ht : a.u.gReal t = s) : t ≠ 0 ∧ deriv a.u.gReal t ≠ 0 ∧
      CrossReady a.u.gReal A s t 0 (f t) := by
    have hv := (ho t ht).2.2 t left_mem_uIcc
    exact ⟨(ho t ht).1, neg_ne_zero.mp (left_ne_zero_of_mul hv.ne'), hmid t ht⟩
  have hl : crossDir A (v.minus.t h s) = 1 := by
    simp [crossDir, Passage.direction, ← hd, not_lt_of_ge hgeom.left_slope.le]
  have hr : crossDir A (v.plus.t h s) = -1 := by
    simp [crossDir, Passage.direction, ← hd, hgeom.right_slope]
  obtain ⟨L, X, hL, hX, hl₀, hx₀, hl₁, hx₁, hleft'⟩ :=
    hleft.turn (by linarith [hgeom.left]) hg hpos hd hgeom.left_slope.ne
      (by rw [hR']; exact hgeom.left_eq) (Iio_mem_nhds hgeom.left)
  obtain ⟨Y, Z, hY, hZ, hy₀, hz₀, hy₁, hz₁, hright'⟩ :=
    hright.turn (by linarith [hgeom.right]) hg hpos hd hgeom.right_slope.ne'
      (by rw [hR']; exact hgeom.right_eq) (Ioi_mem_nhds hgeom.right)
  rw [hl, one_mul] at hl₁ hx₁
  rw [hr, neg_one_mul] at hy₁ hz₁
  change L s 0 < -1 at hl₀
  change X s 0 < -1 at hx₀
  change 1 < Y s 0 at hy₀
  change 1 < Z s 0 at hz₀
  have hlow (b c : Plane) (hb : Degree.energy a.u.gReal A.R b = s) (hbn : b 1 ≠ -2 * A.R)
      (hc : Degree.energy a.u.gReal A.R c = s) (hcn : c 1 ≠ -2 * A.R) :
      ∀ t ∈ Icc (b 0) (c 0), a.u.gReal t < A.R + s := by
    have hbi := Degree.energy_sublevel hpos hb hbn
    have hci := Degree.energy_sublevel hpos hc hcn
    rw [hR'] at hbi hci ⊢
    exact fun t ht => hgeom.inside t
      ⟨(hgeom.sublevel hbi).1.trans_le ht.1, ht.2.trans_lt (hgeom.sublevel hci).2⟩
  have hbot := Degree.section_bottom (Scales.gReal_zero a.ppos) hR hspos
  have hb₁ : bottom m A.R s 1 < -2 * A.R := ordinate_below hR hspos
  have hb₀ : bottom m A.R s 0 = 0 := rfl
  have hbegin : Journey A s 0 (bottom m A.R) L := by
    apply hord hbot hL
    apply Degree.lower_leg hpos hder (by linarith) hbot.label.self_of_nhds hb₁ hL.label.self_of_nhds
      (by linarith) _ (Or.inl hb₀.le)
    exact hlow _ _ hL.label.self_of_nhds (by linarith) hbot.label.self_of_nhds hb₁.ne
  have hend : Journey A s 0 Z (bottom m A.R) := by
    apply hord hZ hbot
    apply Degree.lower_leg hpos hder (by linarith) hZ.label.self_of_nhds (by linarith)
      hbot.label.self_of_nhds hb₁ _ (Or.inr hb₀.ge)
    exact hlow _ _ hbot.label.self_of_nhds hb₁.ne hZ.label.self_of_nhds (by linarith)
  let B : Finset ℝ := ⟨a.u.realRoots s, hroots.1⟩
  have hupper : Journey A s ((a.u.realRoots s).map f).sum X Y := by
    change Journey A s (∑ t ∈ B, f t) X Y
    apply upper_journey hg hd hpos hord hcross B hX hY (by linarith) (by linarith) (by linarith)
    · exact hlow _ _ hX.label.self_of_nhds (by linarith) hY.label.self_of_nhds (by linarith)
    · intro t ht
      have he := (hroots.2 t).mp ht
      have ht' := abs_lt.mp (ho t he).2.1
      exact ⟨⟨hx₀.trans ht'.1, ht'.2.trans hy₀⟩, he⟩
    · exact fun t _ he => (hroots.2 t).mpr he
  have h₁ := hbegin.join hleft' hL.smooth.continuousAt hL.one_away
  have h₂ := h₁.join hupper hX.smooth.continuousAt hX.one_away
  have h₃ := h₂.join hright' hY.smooth.continuousAt hY.one_away
  simpa only [zero_add, add_zero] using h₃.join hend hZ.smooth.continuousAt hZ.one_away

end Sextic
