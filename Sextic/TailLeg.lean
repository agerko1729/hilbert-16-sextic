module

public import Sextic.TailFlow
public import Sextic.SectionChart

@[expose] public section

/-! Actual arcs outside the strips and exact conservation of energy at zero width. -/
noncomputable section
open Set Filter Topology Hilbert16
namespace Sextic.Tail
open Degree Passage
variable {A : Data} {b e : ℝ} {p : Space}

def outsideBand (A : Data) (b r : ℝ) (y : Pair) : Prop :=
  0 < b * step y ∧ ∀ z ∈ uIcc y.1 y.2, r^2 ≤ |z| ∧ r^2 ≤ |z+2*A.R|

theorem Curve.leg (c : Curve A b p e) (h : A.regular) (hr : 0 < p.1.1.1)
    (hband : outsideBand A b p.1.1.1 p.1.2) :
    Leg (perturbed A p.1.1.1 p.1.1.2) (-2*A.R) ![p.2,p.1.2.1] ![e,p.1.2.2] := by
  let r := p.1.1.1
  let ε := p.1.1.2
  let y := p.1.2
  let V := perturbed A r ε
  have hv : V.regular := ⟨pow_pos hr _,h.2⟩
  have hy : 0 < b * step y := hband.1
  have hs (v : ℝ) (hx : v ∈ Icc (-1) 1) :
      0 < step y * rational V ![c.t v, height y v] 1 ∧
      Passage.slope V (c.t v) (height y v) =
        slow A (r,height y v) (c.t v) + ε*fast A (r,height y v) (c.t v) := by
    obtain ⟨h₁,h₂⟩ := hband.2 _ (height_between y hx)
    have hpos := (c.sign v hx).1
    refine ⟨?_,slope_exact A ε _ hr h₁ h₂ (right_ne_zero_of_mul hpos.ne')⟩
    change 0 < step y * Degree.Z (perturbed A p.1.1.1 ε) (c.t v) (height y v)
    rw [← (outside A ε _ hr h₁ h₂).1]
    rcases mul_pos_iff.mp hy with h | h
    · exact mul_pos h.2 ((mul_pos_iff_of_pos_left h.1).mp hpos)
    · exact mul_pos_of_neg_of_neg h.2 (neg_of_mul_pos_right hpos h.1.le)
  have hd (v : ℝ) (hx : v ∈ Ioo (-1) 1) :
      HasDerivAt c.t (step y * Passage.slope V (c.t v) (height y v)) v := by
    rw [(hs v ⟨hx.1.le,hx.2.le⟩).2]
    exact c.ode v hx
  have he := Leg.graph (cut:=-2*A.R) (z₀:=mid y) (s:=step y) hv (by norm_num : (-1:ℝ)<1)
    c.cont.continuousOn (fun v hx => (hs v hx).1) hd
    (fun v hx => Or.inl (c.sign v ⟨hx.1.le,hx.2.le⟩).2)
  change Leg V _ ![c.t (-1),height y (-1)] ![c.t 1,height y 1] at he
  rwa [height_start,height_finish,c.left,c.right] at he

def E (g : ℝ → ℝ) (R t z : ℝ) := g t + z + z^2/(4*R)

theorem Curve.preserve (c : Curve A b p e) {g : ℝ → ℝ} (hR : A.R ≠ 0)
    (hg : ∀ t, HasDerivAt g (gPrime A t) t) (hr : p.1.1.1 = 0) :
    E g A.R e p.1.2.2 = E g A.R p.2 p.1.2.1 := by
  let y := p.1.2
  let f := fun v => E g A.R (c.t v) (height y v)
  have hg' : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)
  have hz : Continuous (height y) := by unfold height; fun_prop
  have hf : Continuous f := ((hg'.comp c.cont).add hz).add ((hz.pow 2).div_const _)
  have hd (v : ℝ) (hv : v ∈ interior (Icc (-1:ℝ) 1)) : HasDerivAt f 0 v := by
    rw [interior_Icc] at hv
    have hn := right_ne_zero_of_mul (c.sign v ⟨hv.1.le,hv.2.le⟩).1.ne'
    rw [hr,(zero A _ _).1,neg_ne_zero] at hn
    have ht := c.ode v hv
    rw [hr,(zero A _ _).2.1,(zero A _ _).2.2,mul_zero,add_zero] at ht
    have hdz : HasDerivAt (height y) (step y) v := by
      simpa only [mul_one] using! ((hasDerivAt_id' v).const_mul (step y)).const_add (mid y)
    have he := (((hg _).comp v ht).add hdz).add ((hdz.pow 2).div_const (4*A.R))
    have hk : gPrime A (c.t v) * (step y * ((1+height y v/(2*A.R)) / -gPrime A (c.t v)))
        + step y + 2*height y v*step y/(4*A.R) = 0 := by field_simp; ring
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at he
    rw [hk] at he
    exact he
  have h₁ := monotoneOn_of_deriv_nonneg (convex_Icc (-1:ℝ) 1) hf.continuousOn
    (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt) (fun v hv => (hd v hv).deriv.ge)
  have h₂ := antitoneOn_of_deriv_nonpos (convex_Icc (-1:ℝ) 1) hf.continuousOn
    (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt) (fun v hv => (hd v hv).deriv.le)
  have he : f 1 = f (-1) := le_antisymm (h₂ (by norm_num) (by norm_num) (by norm_num))
    (h₁ (by norm_num) (by norm_num) (by norm_num))
  simpa only [f,height_start,height_finish,c.left,c.right] using he
end Sextic.Tail
