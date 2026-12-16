module

public import Sextic.Corrected

@[expose] public section

/-! The high level has exactly two simple roots, enclosing its strict sublevel. -/

noncomputable section
open Set Filter Topology
namespace Sextic.Turning

variable {m K : ℕ} {u : Scales m}

structure Geometry (v : Far u) (h s : ℝ) : Prop where
  left : v.minus.t h s < -1
  right : 1 < v.plus.t h s
  left_eq : u.gReal (v.minus.t h s) = radius u h + s
  right_eq : u.gReal (v.plus.t h s) = radius u h + s
  left_slope : deriv u.gReal (v.minus.t h s) < 0
  right_slope : 0 < deriv u.gReal (v.plus.t h s)
  inside : ∀ t ∈ Ioo (v.minus.t h s) (v.plus.t h s), u.gReal t < radius u h + s
  outside : ∀ t ∉ Icc (v.minus.t h s) (v.plus.t h s), radius u h + s < u.gReal t

theorem Geometry.roots {v : Far u} {h s : ℝ} (hg : Geometry v h s) (t : ℝ) :
    u.gReal t = radius u h + s ↔ t = v.minus.t h s ∨ t = v.plus.t h s := by
  constructor
  · intro he
    by_contra! hn
    by_cases ht : t ∈ Icc (v.minus.t h s) (v.plus.t h s)
    · exact (hg.inside t ⟨lt_of_le_of_ne ht.1 hn.1.symm, lt_of_le_of_ne ht.2 hn.2⟩).ne he
    · exact (hg.outside t ht).ne' he
  · rintro (rfl | rfl)
    · exact hg.left_eq
    · exact hg.right_eq

private theorem positive_on {f : ℝ → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hc : ContinuousOn f s) (hne : ∀ t ∈ s, f t ≠ 0)
    {x : ℝ} (hx : x ∈ s) (hp : 0 < f x) : ∀ t ∈ s, 0 < f t := by
  intro t ht
  by_contra! hn
  obtain ⟨y, hy, hz⟩ := hs.intermediate_value ht hx hc (show 0 ∈ Icc (f t) (f x) from ⟨hn, hp.le⟩)
  exact hne y hy hz

private theorem critical_bound (hp : ∀ j, 0 < u.p2 j) :
    ∃ B > 1, ∀ a, deriv u.gReal a ≠ 0 → ∀ t, B ≤ |t| → deriv u.gReal t ≠ 0 := by
  obtain ⟨M, hM⟩ := (u.U.roots.toFinset.finite_toSet.image abs).bddAbove
  refine ⟨max M 1 + 1, by linarith [le_max_right M 1], ?_⟩
  intro a ha t ht hz
  have hU : u.U ≠ 0 := by
    intro he
    exact ha (by rw [(u.gReal_hasDerivAt hp a).deriv, he, Polynomial.eval_zero, zero_div])
  rw [(u.gReal_hasDerivAt hp t).deriv] at hz
  have habs : |t| ≤ M := by
    apply hM
    refine ⟨t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hU).mpr ?_), rfl⟩
    exact (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ (u.E_pos hp t).ne')
  linarith [le_max_left M 1]

private theorem EndBranch.beyond {a : ℝ} (r : EndBranch u a) (ha : 0 < a * a)
    (hl : ∀ j, u.L j ≠ 0) (hp : ∀ j, 0 < u.p2 j) (hc : 0 < leading u) (B : ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc 0 (m : ℝ), B < a * r.t h s ∧
      u.gReal (r.t h s) = radius u h + s ∧ 0 < a * deriv u.gReal (r.t h s) := by
  have he : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ s ∈ Icc 0 (m : ℝ), 0 < h → B < a * r.t h s ∧
      u.gReal (r.t h s) = radius u h + s ∧ 0 < a * deriv u.gReal (r.t h s) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s _
    have hsmall : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, s), B * p.1 < a * r.root p :=
      (continuousAt_const.mul continuousAt_fst).eventually_lt
        (continuousAt_const.mul (r.smooth s).continuousAt) (by simpa [r.value] using ha)
    filter_upwards [hsmall, r.properties s] with p hsmall hr hh
    exact ⟨by rw [EndBranch.t, ← mul_div_assoc]; exact (lt_div_iff₀ hh).mpr hsmall,
      r.true_root hh hl hp hc hr.1 hr.2.1⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h he hh s hs
  exact he s hs hh

/-- These turning-point estimates hold for one common choice of a
sufficiently large radius for all the reserved energies. -/
theorem far_geometry (c : Spectrum m K) (hm : 0 < m) (he : Even m) (v : Far c.u) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc 0 (m : ℝ), Geometry v h s := by
  let g := c.u.gReal
  have hg : Continuous g :=
    continuous_iff_continuousAt.mpr fun t => (c.u.gReal_hasDerivAt c.ppos t).continuousAt
  have hd : Continuous (deriv g) := by
    rw [show deriv g = _ from funext fun t => (c.u.gReal_hasDerivAt c.ppos t).deriv]
    exact c.u.U.continuous.div (c.u.E.continuous.pow 2)
      (fun t => pow_ne_zero _ (c.u.E_pos c.ppos t).ne')
  have hc := leading_pos c.u he c.Lpos
  have hl (j : Fin m) := (c.Lpos j).ne'
  obtain ⟨B, hB, hcrit⟩ := critical_bound c.ppos
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -B) (b := B)).bddAbove_image hg.continuousOn
  filter_upwards [radius_large hc hm M, v.plus.beyond (by norm_num) hl c.ppos hc B,
    v.minus.beyond (by norm_num) hl c.ppos hc B] with h hbig hp hn s hs
  obtain ⟨hr, hre, hrd⟩ := hp s hs
  obtain ⟨hl, hle, hld⟩ := hn s hs
  simp only [one_mul, neg_one_mul, neg_pos] at hr hrd hl hld
  have hl' : v.minus.t h s < -B := by linarith
  have hne := hcrit _ hrd.ne'
  have hp' : ∀ t ∈ Ici B, 0 < deriv g t :=
    positive_on isPreconnected_Ici hd.continuousOn
      (fun t ht => hne t (ht.trans (le_abs_self t))) hr.le hrd
  have hn' : ∀ t ∈ Iic (-B), 0 < -deriv g t :=
    positive_on isPreconnected_Iic hd.neg.continuousOn
      (fun t ht => neg_ne_zero.mpr (hne t (le_trans (by linarith [show t ≤ -B from ht])
        (neg_le_abs t)))) hl'.le (neg_pos.mpr hld)
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici B) hg.continuousOn
    (fun t ht => hp' t (interior_subset ht))
  have hanti := strictAntiOn_of_deriv_neg (convex_Iic (-B)) hg.continuousOn
    (fun t ht => neg_pos.mp (hn' t (interior_subset ht)))
  refine ⟨by linarith, hB.trans hr, hle, hre, hld, hrd, ?_, ?_⟩
  · intro t ht
    rcases le_total t (-B) with ht' | ht'
    · exact (hanti hl'.le ht' ht.1).trans_eq hle
    rcases le_total B t with ht'' | ht''
    · exact (hmono ht'' hr.le ht.2).trans_eq hre
    exact ((hM ⟨t, ⟨ht', ht''⟩, rfl⟩).trans_lt hbig).trans_le (le_add_of_nonneg_right hs.1)
  · intro t ht
    rcases lt_or_ge t (v.minus.t h s) with h₁ | h₁
    · exact hle.symm.trans_lt (hanti (h₁.trans hl').le hl'.le h₁)
    have h₂ : v.plus.t h s < t := lt_of_not_ge (fun h₂ => ht ⟨h₁, h₂⟩)
    exact hre.symm.trans_lt (hmono hr.le (hr.trans h₂).le h₂)

end Sextic.Turning
