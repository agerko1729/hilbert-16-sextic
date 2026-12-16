import Sextic.GapBetween
import Extras.AvoidBasics

/-!
# Matching two arcs outside the rectangle

As in `Sextic.GapArc` we clear the denominator with an increasing
time change. Uniqueness on the upper section then matches two
rectangle-avoiding arcs with the endpoints of a given strict return.
-/
noncomputable section
open Hilbert16 Set Filter Topology
namespace Sextic.Avoid

def Run (V : Field) (R : ℝ) (x y : Plane) : Prop :=
  Arc (velocity V) (-2*R) R x y

variable {V : Field} {R r s T : ℝ} {x y : Plane} {z : ℝ → Plane}

theorem Run.join {u : Plane} (h : Run V R x y) (k : Run V R y u)
    (hy : Degree.Away (-2*R) y) : Run V R x u :=
  Arc.join h k hy

theorem Run.toRun (h : Run V R x y) : Gap.Run V (-2*R) x y := by
  obtain ⟨T,hT,z,h₀,h₁,hz,ho,_⟩ := h
  exact ⟨T,hT,z,h₀,h₁,hz,ho⟩

theorem Run.reverse (h : Run V R x y) : Run (-V) R y x := by
  obtain ⟨T,hT,z,h₀,h₁,hz,ho,hb⟩ := h
  refine ⟨T,hT,fun t => z (T-t), by simpa using h₁, by simpa using h₀, ?_,?_,?_⟩
  · intro t ht
    rw [Gap.neg_velocity]
    exact (hz (T-t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩).comp_const_sub T t
  · exact fun t ht => ho (T-t) ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
  · exact fun t ht => hb (T-t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

theorem cleared {A : Degree.Data} (ha : A.regular) (h : Leg A (-2*A.R) x y) :
    Run (Degree.clearedField A) A.R x y := by
  obtain ⟨T,hT,z,h₀,h₁,hz,ho,hb⟩ := h
  let c := fun t => (MvPolynomial.eval (z t) (Degree.denominator A))⁻¹
  have hc : ContinuousOn c (Icc 0 T) :=
    ((Degree.denominator A).continuous_eval.comp_continuousOn
      (fun t ht => (hz t ht).continuousAt.continuousWithinAt)).inv₀
        (fun t _ => (Degree.denominator_pos ha (z t)).ne')
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt z (c t • velocity (Degree.clearedField A) (z t)) t := by
    rw [Degree.cleared_velocity ha,smul_smul,show c t * _ = 1 from
      inv_mul_cancel₀ (Degree.denominator_pos ha (z t)).ne',one_smul]
    exact hz t ht
  obtain ⟨U,hU,e,hl,hr,he⟩ := Degree.reparam_arc hT hc
    (fun t _ => inv_pos.mpr (Degree.denominator_pos ha (z t))) hd
  exact ⟨U,hU,z ∘ e,by simpa [hl] using h₀,by simpa [hr] using h₁,he,
    fun t ht => ho _ ⟨hl ▸ e.strictMono ht.1,hr ▸ e.strictMono ht.2⟩,
    fun t ht => hb _ ⟨hl ▸ e.monotone ht.1, hr ▸ e.monotone ht.2⟩⟩

theorem Run.strict (h : Run V R (point r) (point s))
    (hr : r < -2*R) (hs : s < -2*R)
    (hx : velocity V (point r) 0 ≠ 0) (hy : velocity V (point s) 0 ≠ 0) :
    ∃ T z, Degree.StrictHit V (-2*R) r s T z ∧ ∀ t ∈ Icc 0 T, z t ∉ box R := by
  obtain ⟨T,hT,z,h₀,h₁,hz,ho,hb⟩ := h
  refine ⟨T,z,⟨⟨hr,hs,hx,hT,h₀,h₁,hz,?_⟩,hy,ho⟩,hb⟩
  intro t ht v hv eq
  rcases ho t ht with hn | hp
  · exact hn (congrFun eq 0)
  · rw [eq] at hp
    exact (not_lt_of_ge hv.le) hp

theorem Run.matching (h : Degree.StrictHit V (-2*R) r s T z)
    (hv : Gap.Signs V (-2*R)) {u v : ℝ} (hu : -2*R < u) (hw : -2*R < v)
    (hl : Run V R (point r) (point u)) (hr : Run V R (point v) (point s)) :
    ∃ S w, Degree.StrictHit V (-2*R) r s S w ∧ ∀ t ∈ Icc 0 S, w t ∉ box R := by
  have h₁ := (hl.toRun.across hv (Or.inr hu)).after hv hu h
  have h₂ := hr.toRun.across hv (Or.inl hw)
  have he := h₁.reverse.unique h₂.reverse
  rw [← he] at hr
  exact (hl.join hr (Or.inr hu)).strict h.incoming h.outgoing h.transverse h.finalTransverse

end Sextic.Avoid
