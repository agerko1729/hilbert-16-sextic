import Sextic.Nesting.Global

/-! A planar intermediate value theorem. Collapse the lower semicircle
of directions to a point and lift to the line. On three successive
sides the lift changes by one in total. On the bottom it is constant.
-/
open Set Filter Topology
noncomputable section
namespace Sextic.Lower

private abbrev E := ℝ × ℝ

private lemma winds {X Y : E → ℝ} (hX : Continuous X) (hY : Continuous Y)
    (hne : ∀ p, X p = 0 → Y p ≠ 0)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hl : ∀ y ∈ Icc c d, X (a,y) < 0)
    (hr : ∀ y ∈ Icc c d, 0 < X (b,y))
    (hb : ∀ x ∈ Icc a b, Y (x,c) < 0)
    (ht : ∀ x ∈ Icc a b, 0 < Y (x,d)) : False := by
  let den := fun p => |X p| + max (Y p) 0
  let u := fun p => (1 + X p / den p) / 2
  let q : ℝ → AddCircle (1:ℝ) := (↑)
  let F := fun p => if Y p < 0 then q 0 else q (u p)
  have hq : Continuous q := AddCircle.continuous_mk' _
  have qone : q 1 = q 0 := by
    have := AddCircle.coe_add_period (1:ℝ) 0
    rw [zero_add] at this
    exact this
  have hc : Continuous den := hX.abs.add (hY.max continuous_const)
  have hu (p) (he : den p ≠ 0) : ContinuousAt u p :=
    (continuousAt_const.add (hX.continuousAt.div hc.continuousAt he)).div_const 2
  have hul (p) (hx : X p < 0) (hy : Y p < 0) : u p = 0 := by
    simp [u,den,abs_of_neg hx, max_eq_right hy.le,div_neg,hx.ne]
  have hur (p) (hx : 0 < X p) (hy : Y p < 0) : u p = 1 := by
    simp [u,den,abs_of_pos hx,max_eq_right hy.le,hx.ne']
  have heq (p) (he : den p ≠ 0) : F p = q (u p) := by
    unfold F
    split_ifs with hy
    · rcases lt_trichotomy (X p) 0 with h|h|h
      · rw [hul p h hy]
      · exact (he (by simp [den,h,max_eq_right hy.le])).elim
      · rw [hur p h hy,qone]
    · rfl
  have hden (p) (he : X p ≠ 0 ∨ 0 < Y p) : den p ≠ 0 := by
    rcases he with he | he
    · exact (add_pos_of_pos_of_nonneg (abs_pos.mpr he) (le_max_right _ _)).ne'
    · exact (add_pos_of_nonneg_of_pos (abs_nonneg _) (he.trans_le (le_max_left _ _))).ne'
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun p => by
    by_cases hy : Y p < 0
    · refine (continuousAt_const (y := q 0)).congr_of_eventuallyEq ?_
      filter_upwards [hY.continuousAt.eventually_lt continuousAt_const hy] with z hz
      exact if_pos hz
    · have he : den p ≠ 0 := by
        apply hden
        by_cases hx : X p = 0
        · exact Or.inr (lt_of_le_of_ne (le_of_not_gt hy) (hne p hx).symm)
        · exact Or.inl hx
      refine (hq.continuousAt.comp (hu p he)).congr_of_eventuallyEq ?_
      filter_upwards [hc.continuousAt.eventually_ne he] with z hz
      exact heq z hz
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hbb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hd : d ∈ Icc c d := right_mem_Icc.mpr hcd
  have hcc : c ∈ Icc c d := left_mem_Icc.mpr hcd
  have bot (x) (hx : x ∈ Icc a b) : F (x,c) = q 0 := if_pos (hb x hx)
  have cov := Hilbert16.Crossing.covering 1
  obtain ⟨g, ⟨_,hg⟩, _⟩ := cov.existsUnique_continuousMap_lifts ⟨F, hF⟩ (a,c) 0 (bot a ha).symm
  have qg (z) : q (g z) = F z := congrFun hg z
  let f := fun z => g z - u z
  have edge (p : ℝ → E) (hp : Continuous p) {l r : ℝ} (hlr : l ≤ r)
      (he : ∀ t ∈ Icc l r, X (p t) ≠ 0 ∨ 0 < Y (p t)) : f (p l) = f (p r) := by
    have hz (t) (h : t ∈ Icc l r) : q (f (p t)) = 0 := by
      change ((g (p t) - u (p t) : ℝ) : AddCircle (1:ℝ)) = 0
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact (qg _).trans (heq _ (hden _ (he t h)))
    have hfc : ContinuousOn (f ∘ p) (Icc l r) := fun t h =>
      ((g.continuous.continuousAt.sub (hu _ (hden _ (he t h)))).comp hp.continuousAt).continuousWithinAt
    exact cov.constOn_of_comp isPreconnected_Icc hfc (fun x hx y hy => (hz x hx).trans (hz y hy).symm)
      (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr)
  have h₁ := edge (fun t => (a,t)) (continuous_const.prodMk continuous_id) hcd
    (fun t h => Or.inl (hl t h).ne)
  have h₂ := edge (fun t => (t,d)) (continuous_id.prodMk continuous_const) hab
    (fun t h => Or.inr (ht t h))
  have h₃ := edge (fun t => (b,t)) (continuous_const.prodMk continuous_id) hcd
    (fun t h => Or.inl (hr t h).ne')
  have h₄ : g (a,c) = g (b,c) := by
    have hgv : Continuous (fun t : ℝ => g (t,c)) :=
      g.continuous.comp (continuous_id.prodMk continuous_const)
    exact cov.constOn_of_comp isPreconnected_Icc hgv.continuousOn
      (fun x hx y hy => ((qg _).trans (bot x hx)).trans ((qg _).trans (bot y hy)).symm) ha hbb
  have e := (h₁.trans h₂).trans h₃.symm
  change g (a,c) - u (a,c) = g (b,c) - u (b,c) at e
  rw [h₄, hul _ (hl c hcc) (hb a ha), hur _ (hr c hcc) (hb b hbb)] at e
  linarith

theorem rectangle {X Y : ℝ × ℝ → ℝ} (hX : Continuous X) (hY : Continuous Y)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hl : ∀ y ∈ Icc c d, X (a,y) < 0)
    (hr : ∀ y ∈ Icc c d, 0 < X (b,y))
    (hb : ∀ x ∈ Icc a b, Y (x,c) < 0)
    (ht : ∀ x ∈ Icc a b, 0 < Y (x,d)) :
    ∃ x ∈ Ioo a b, ∃ y ∈ Ioo c d, X (x,y) = 0 ∧ Y (x,y) = 0 := by
  let p := fun z : E => (max a (min b z.1),max c (min d z.2))
  have hp : Continuous p := by unfold p; fun_prop
  have hm (z : E) : (p z).1 ∈ Icc a b ∧ (p z).2 ∈ Icc c d :=
    ⟨⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩,
      ⟨le_max_left _ _,max_le hcd (min_le_left _ _)⟩⟩
  have he {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) : p (x,y) = (x,y) := by
    simp [p,min_eq_right hx.2,min_eq_right hy.2,max_eq_right hx.1,max_eq_right hy.1]
  by_contra! h
  have ne (z : E) (hu : X (p z) = 0) (hv : Y (p z) = 0) : False := by
    obtain ⟨hx,hy⟩ := hm z
    generalize p z = v at *
    rcases v with ⟨x,y⟩
    obtain ⟨hxl,hxr⟩ := hx
    obtain ⟨hyl,hyr⟩ := hy
    have hl' : a < x := hxl.lt_of_ne fun e => (hl y ⟨hyl,hyr⟩).ne (e.symm ▸ hu)
    have hr' : x < b := hxr.lt_of_ne fun e => (hr y ⟨hyl,hyr⟩).ne' (e ▸ hu)
    have hb' : c < y := hyl.lt_of_ne fun e => (hb x ⟨hxl,hxr⟩).ne (e.symm ▸ hv)
    have ht' : y < d := hyr.lt_of_ne fun e => (ht x ⟨hxl,hxr⟩).ne' (e ▸ hv)
    exact h x ⟨hl',hr'⟩ y ⟨hb',ht'⟩ hu hv
  refine winds (hX.comp hp) (hY.comp hp) ne hab hcd ?_ ?_ ?_ ?_
  · intro y hy
    simpa only [Function.comp_apply,he (left_mem_Icc.mpr hab) hy] using hl y hy
  · intro y hy
    simpa only [Function.comp_apply,he (right_mem_Icc.mpr hab) hy] using hr y hy
  · intro x hx
    simpa only [Function.comp_apply,he hx (left_mem_Icc.mpr hcd)] using hb x hx
  · intro x hx
    simpa only [Function.comp_apply,he hx (right_mem_Icc.mpr hcd)] using ht x hx

end Sextic.Lower
