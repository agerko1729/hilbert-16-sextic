import Extras.ProjectiveChart

/-!
# Changing the projective chart

The product of the two linear denominators is nonzero on the
overlap. Its powers account for the change of the local polynomial.
-/
noncomputable section
namespace Sextic.Residue.Projective
open MvPolynomial

def denominator (A : Frames) : Equation :=
  linear A.1.c A.1.d 0 * linear A.2.c A.2.d 1

def transfer (A : Frames) (p : Pair) : Pair :=
  (ratio (A.1.act (p.1,1)),ratio (A.2.act (p.2,1)))

theorem eval_denominator (A : Frames) (p : Pair) :
    eval (xy p) (denominator A) = (A.1.act (p.1,1)).2 * (A.2.act (p.2,1)).2 := by
  simp [denominator,linear,Frame.act,xy]

theorem eval_transfer {F : Equation} {d : ℕ} (hf : Bidegree F d)
    (A : Frames) (p : Pair) (hn : eval (xy p) (denominator A) ≠ 0) :
    eval (xy p) (transform F d A) =
      eval (xy p) (denominator A)^d * eval (xy (transfer A p)) F := by
  rw [eval_denominator] at hn
  rw [eval_transform,eval_denominator,← value_affine F d,← value_scale hf]
  unfold transfer
  rw [represent (left_ne_zero_of_mul hn), represent (right_ne_zero_of_mul hn)]

def changeFrame (a b : Line) := (into b).comp (out a)

def change (a b : Surface) : Frames := (changeFrame a.1 b.1,changeFrame a.2 b.2)

private theorem represent_change (a b : Line) (u : ℂ)
    (hn : ((changeFrame a b).act (u,1)).2 ≠ 0) :
    scale ((changeFrame a b).act (u,1)).2
      ((out b).act (ratio ((changeFrame a b).act (u,1)),1)) = (out a).act (u,1) := by
  rw [← Frame.act_scale,represent hn,changeFrame,Frame.act_comp,out_into]

theorem eval_change {F : Equation} {d : ℕ} (hf : Bidegree F d)
    (a b : Surface) (p : Pair) (hn : eval (xy p) (denominator (change a b)) ≠ 0) :
    eval (xy p) (localPoly F d a) = eval (xy p) (denominator (change a b))^d *
      eval (xy (transfer (change a b) p)) (localPoly F d b) := by
  rw [eval_denominator] at hn
  rw [localPoly,localPoly,eval_transform,eval_transform,eval_denominator,← value_scale hf]
  unfold transfer change frames
  rw [represent_change _ _ _ (left_ne_zero_of_mul hn),
    represent_change _ _ _ (right_ne_zero_of_mul hn)]

private theorem over_axis {a b p : Line} (ha : p ≠ a) (hb : p ≠ b) :
    let x := (changeFrame a b).act (ratio (raw a p),1)
    x.2 ≠ 0 ∧ ratio x = ratio (raw b p) := by
  let x := (changeFrame a b).act (ratio (raw a p),1)
  have he : scale (raw a p).2 x = raw b p := by
    unfold x changeFrame
    rw [Frame.act_comp,← Frame.act_scale,vector_of_chart ha]
    rfl
  have hh : (raw a p).2 * x.2 ≠ 0 := by
    change (scale (raw a p).2 x).2 ≠ 0
    rw [he]
    exact raw_valid hb
  exact ⟨right_ne_zero_of_mul hh,(ratio_scale (raw_valid ha)).symm.trans (congrArg ratio he)⟩

theorem transfer_chart {a b p : Surface} (ha : Contains a p) (hb : Contains b p) :
    eval (xy (chart a p)) (denominator (change a b)) ≠ 0 ∧
    transfer (change a b) (chart a p) = chart b p := by
  have h₁ := over_axis ha.1 hb.1
  have h₂ := over_axis ha.2 hb.2
  rw [eval_denominator]
  exact ⟨mul_ne_zero h₁.1 h₂.1,Prod.ext h₁.2 h₂.2⟩

end Sextic.Residue.Projective
