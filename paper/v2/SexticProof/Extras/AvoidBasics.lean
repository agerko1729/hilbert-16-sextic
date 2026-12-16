import Sextic.Journey

/-!
# Solution arcs avoiding a fixed rectangle

Retain the exclusion of the rectangle when concatenating arcs and
changing the time variable, including both endpoints of each arc. These
arguments adapt those in `Sextic.DegreeLeg` and `Sextic.Journey`.
-/
noncomputable section
open Filter Set Topology Hilbert16
namespace Sextic.Avoid
open Degree

def box (R : ℝ) : Set Plane := {p | |p 0| ≤ 1 ∧ |p 1 + 2*R| ≤ 1}

theorem closed_box (R : ℝ) : IsClosed (box R) :=
  (isClosed_le (continuous_apply 0).abs continuous_const).inter
    (isClosed_le ((continuous_apply 1).add continuous_const).abs continuous_const)

def Arc (v : Plane → Plane) (cut R : ℝ) (x y : Plane) : Prop :=
  ∃ T > 0, ∃ z : ℝ → Plane, z 0 = x ∧ z T = y ∧
    (∀ t ∈ Icc 0 T, HasDerivAt z (v (z t)) t) ∧
    (∀ t ∈ Ioo 0 T, Away cut (z t)) ∧
    (∀ t ∈ Icc 0 T, z t ∉ box R)

theorem Arc.join {v : Plane → Plane} {cut R : ℝ} {x y z : Plane} (h : Arc v cut R x y)
    (k : Arc v cut R y z) (hy : Away cut y) : Arc v cut R x z := by
  obtain ⟨T,hT,f,h₀,h₁,hf,hf',hu⟩ := h
  obtain ⟨S,hS,g,h₂,h₃,hg,hg',hv⟩ := k
  let G := fun t => g (t-T)
  let F := fun t => if t ≤ T then f t else G t
  have hTG : G T = y := by simpa [G] using h₂
  have hTF : F T = y := by simpa [F] using h₁
  have hfG (t : ℝ) (ht : t ∈ Icc T (T+S)) : HasDerivAt G (v (G t)) t :=
    (hg (t-T) ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩).comp_sub_const t T
  refine ⟨T+S,add_pos hT hS,F,by simpa [F,hT.le] using h₀,
    by simpa [F,G,not_le.mpr (lt_add_of_pos_right T hS)] using h₃,?_,?_,?_⟩
  · intro t ht
    rcases lt_trichotomy t T with hl|rfl|hr
    · have he : F =ᶠ[𝓝 t] f := (gt_mem_nhds hl).mono fun _ hx => if_pos hx.le
      rw [he.self_of_nhds]
      exact (hf t ⟨ht.1,hl.le⟩).congr_of_eventuallyEq he
    · rw [hTF]
      have he : EqOn F f (Iic t) := fun _ hx => if_pos hx
      have he' : EqOn F G (Ici t) := by
        intro s hs
        change t ≤ s at hs
        rcases hs.eq_or_lt with rfl | hs
        · exact hTF.trans hTG.symm
        · exact if_neg hs.not_le
      have l := (hf t ⟨hT.le,le_rfl⟩).hasDerivWithinAt.congr_of_mem he (le_refl t)
      have r := (hfG t ⟨le_rfl,ht.2⟩).hasDerivWithinAt.congr_of_mem he' (le_refl t)
      rw [h₁] at l
      rw [hTG] at r
      apply (l.union r).hasDerivAt
      simp
    · have he : F =ᶠ[𝓝 t] G := (lt_mem_nhds hr).mono fun _ hx => if_neg hx.not_le
      rw [he.self_of_nhds]
      exact (hfG t ⟨hr.le,ht.2⟩).congr_of_eventuallyEq he
  · intro t ht
    rcases lt_trichotomy t T with hl|rfl|hr
    · simpa only [F, if_pos hl.le] using hf' t ⟨ht.1,hl⟩
    · rwa [hTF]
    · simpa only [F, if_neg hr.not_le, G] using hg' (t-T) ⟨sub_pos.mpr hr,by linarith [ht.2]⟩
  · intro t ht
    by_cases hh : t ≤ T
    · simpa only [F, if_pos hh] using hu t ⟨ht.1,hh⟩
    · simpa only [F, if_neg hh, G] using hv (t-T) ⟨by linarith,by linarith [ht.2]⟩

def Leg (a : Data) (cut : ℝ) (x y : Plane) : Prop :=
  Arc (rational a) cut a.R x y

theorem Leg.join {a : Data} {cut : ℝ} {x y z : Plane} (h : Leg a cut x y)
    (k : Leg a cut y z) (hy : Away cut y) : Leg a cut x z :=
  Arc.join h k hy

theorem Leg.reparam {a : Data} (ha : a.regular) {cut l r : ℝ} (hlr : l < r)
    {f : ℝ → Plane} {c : ℝ → ℝ} (hf : ContinuousOn f (Icc l r))
    (hc : ContinuousOn c (Icc l r)) (hp : ∀ t ∈ Icc l r, 0 < c t)
    (hd : ∀ t ∈ Ioo l r, HasDerivAt f (c t • rational a (f t)) t)
    (haway : ∀ t ∈ Ioo l r, Away cut (f t)) (hbox : ∀ t ∈ Icc l r, f t ∉ box a.R) :
    Leg a cut (f l) (f r) := by
  have hvel : ContinuousOn (fun t => c t • rational a (f t)) (Icc l r) :=
    hc.smul ((rational_continuous ha).comp_continuousOn hf)
  obtain ⟨z,he,hd'⟩ := extend_arc hlr.le hf hvel hd
  have hz (t : ℝ) (ht : t ∈ Icc l r) : HasDerivAt z (c t • rational a (z t)) t := by
    rw [he ht]
    exact hd' t ht
  obtain ⟨T,hT,e,h₀,h₁,h⟩ := reparam_arc hlr hc hp hz
  refine ⟨T,hT,z ∘ e,?_,?_,h,?_,?_⟩
  · rw [Function.comp_apply,h₀,he ⟨le_rfl,hlr.le⟩]
  · rw [Function.comp_apply,h₁,he ⟨hlr.le,le_rfl⟩]
  · intro t ht
    have ht' : e t ∈ Ioo l r := ⟨h₀ ▸ e.strictMono ht.1,h₁ ▸ e.strictMono ht.2⟩
    rw [Function.comp_apply, he ⟨ht'.1.le,ht'.2.le⟩]
    exact haway _ ht'
  · intro t ht
    have ht' : e t ∈ Icc l r := ⟨h₀ ▸ e.monotone ht.1,h₁ ▸ e.monotone ht.2⟩
    rw [Function.comp_apply, he ht']
    exact hbox _ ht'

theorem Leg.graph {a : Data} (ha : a.regular) {cut l r z₀ s : ℝ} (hlr : l < r)
    {t : ℝ → ℝ} (hc : ContinuousOn t (Icc l r))
    (hp : ∀ v ∈ Icc l r, 0 < s * rational a ![t v,z₀+s*v] 1)
    (hd : ∀ v ∈ Ioo l r, HasDerivAt t
      (s * (rational a ![t v,z₀+s*v] 0 / rational a ![t v,z₀+s*v] 1)) v)
    (haway : ∀ v ∈ Ioo l r, Away cut ![t v,z₀+s*v])
    (hbox : ∀ v ∈ Icc l r, ![t v,z₀+s*v] ∉ box a.R) :
    Leg a cut ![t l,z₀+s*l] ![t r,z₀+s*r] := by
  let f := fun v => ![t v,z₀+s*v]
  let c := fun v => s / rational a (f v) 1
  have hf : ContinuousOn f (Icc l r) := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact hc
    · exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hn (v : ℝ) (hv : v ∈ Icc l r) : rational a (f v) 1 ≠ 0 :=
    right_ne_zero_of_mul (hp v hv).ne'
  have hc' : ContinuousOn c (Icc l r) :=
    continuousOn_const.div ((continuous_apply 1).comp_continuousOn
      ((rational_continuous ha).comp_continuousOn hf)) hn
  have hp' (v : ℝ) (hv : v ∈ Icc l r) : 0 < c v := div_pos_iff.mpr (mul_pos_iff.mp (hp v hv))
  refine Leg.reparam ha hlr hf hc' hp' ?_ haway hbox
  intro v hv
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt t (s / rational a (f v) 1 * rational a (f v) 0) v
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact hd v hv
  · change HasDerivAt (fun u => z₀ + s*u) (s / rational a (f v) 1 * rational a (f v) 1) v
    rw [div_mul_cancel₀ _ (hn v ⟨hv.1.le,hv.2.le⟩)]
    simpa using ((hasDerivAt_id' v).const_mul s).const_add z₀

def Journey (A : Degree.Data) (s f : ℝ) (X Y : ℝ → Plane) : Prop :=
  ∃ M : Transition, M.Jet s f ∧ ∀ᶠ p in 𝓝 (Transition.base s),
    0 < p.1.1 → Leg (Passage.perturbed A p.1.1 p.1.2) (-2*A.R) (X p.2) (Y (M p))

def Move (A : Degree.Data) (s f : ℝ) (X Y : ℝ × ℝ → Plane) : Prop :=
  ∃ M : Transition, M.Jet s f ∧ ∀ᶠ p in 𝓝 (Transition.base s), 0 < p.1.1 →
    Leg (Passage.perturbed A p.1.1 p.1.2) (-2*A.R) (X (p.1.1,p.2)) (Y (p.1.1,M p))

lemma Move.join {A : Degree.Data} {s f g : ℝ} {X Y Z : ℝ × ℝ → Plane}
    (h : Move A s f X Y) (k : Move A s g Y Z)
    (hY : ContinuousAt Y (0,s)) (hy : Degree.Away (-2*A.R) (Y (0,s))) :
    Move A s (f+g) X Z := by
  obtain ⟨F,hf,h₁⟩ := h
  obtain ⟨G,hg,h₂⟩ := k
  refine ⟨G.comp F,hf.comp hg,?_⟩
  have hF := hf.1.1.self_of_nhds.1
  have ht : Tendsto (Transition.advance F) (𝓝 (Transition.base s)) (𝓝 (Transition.base s)) := by
    have he := (continuousAt_fst.prodMk hF).tendsto
    rw [hf.value] at he
    exact he
  have ht' : Tendsto (fun q : Params => (q.1.1,F q)) (𝓝 (Transition.base s)) (𝓝 (0,s)) := by
    have he := (continuousAt_fst.fst.prodMk hF).tendsto
    rw [hf.value] at he
    exact he
  filter_upwards [h₁,ht.eventually h₂, (hY.tendsto.comp ht').eventually hy.eventually] with p h k hy hp
  exact (h hp).join (k hp) hy

lemma Journey.join {A : Degree.Data} {s f g : ℝ} {X Y Z : ℝ → Plane}
    (h : Journey A s f X Y) (k : Journey A s g Y Z)
    (hY : ContinuousAt Y s) (hy : Degree.Away (-2*A.R) (Y s)) :
    Journey A s (f+g) X Z :=
  Move.join (X:=fun p => X p.2) (Y:=fun p => Y p.2) (Z:=fun p => Z p.2)
    h k (hY.comp_of_eq continuousAt_snd rfl) hy
end Sextic.Avoid
