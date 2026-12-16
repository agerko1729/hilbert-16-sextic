import Extras.ProjectiveValue
import Extras.Coprime

/-!
# Charts on the product of two complex projective lines

The omitted point labels the chart. Omitting infinity uses the
ordinary affine coordinate, and omitting a finite point a uses
1/(w-a), with infinity sent to zero. The two omissions are independent.
-/
noncomputable section
namespace Sextic.Residue.Projective
open MvPolynomial

abbrev Line := Option ℂ
abbrev Surface := Line × Line

def vector : Line → Pair
  | none => (1,0)
  | some z => (z,1)

def affine (p : Pair) : Surface := (some p.1, some p.2)

def homogeneous (F : Equation) (d : ℕ) (p : Surface) : ℂ :=
  value F d (vector p.1) (vector p.2)

def into : Line → Frame
  | none => ⟨1,0,0,1⟩
  | some a => ⟨0,1,1,-a⟩

def out : Line → Frame
  | none => ⟨1,0,0,1⟩
  | some a => ⟨a,1,1,0⟩

theorem out_into (c : Line) (x : Pair) : (out c).act ((into c).act x) = x := by
  cases c <;> apply Prod.ext <;> simp [out,into,Frame.act]

def raw (c p : Line) : Pair := (into c).act (vector p)

def ratio (x : Pair) : ℂ := x.1/x.2

theorem ratio_scale {x : Pair} {a : ℂ} (h : a ≠ 0) : ratio (scale a x) = ratio x := by
  exact mul_div_mul_left _ _ h

theorem represent {x : Pair} (h : x.2 ≠ 0) : scale x.2 (ratio x,1) = x := by
  apply Prod.ext
  · change x.2 * (x.1/x.2) = x.1
    field_simp
  · exact mul_one _

theorem raw_valid {c p : Line} (hp : p ≠ c) : (raw c p).2 ≠ 0 := by
  cases c <;> cases p <;> simp_all [raw,into,vector,Frame.act,← sub_eq_add_neg,sub_ne_zero]

theorem vector_of_chart {c p : Line} (hp : p ≠ c) :
    scale (raw c p).2 ((out c).act (ratio (raw c p),1)) = vector p := by
  rw [← Frame.act_scale,represent (raw_valid hp),raw,out_into]

private theorem ratio_inj {c p q : Line} (hp : p ≠ c) (hq : q ≠ c)
    (he : ratio (raw c p) = ratio (raw c q)) : p = q := by
  cases c <;> cases p <;> cases q <;>
    simp_all [raw,ratio,into,vector,Frame.act,← sub_eq_add_neg,sub_eq_zero]
  exact hq (sub_eq_zero.mp he.symm)

def Contains (c p : Surface) : Prop := p.1 ≠ c.1 ∧ p.2 ≠ c.2

def chart (c p : Surface) : Pair := (ratio (raw c.1 p.1),ratio (raw c.2 p.2))

def frames (c : Surface) : Frames := (out c.1,out c.2)

/-- Polynomial obtained by substituting the inverse chart into the two
homogeneous pairs. For a reciprocal chart these are (1+a·u, u). -/
def localPoly (F : Equation) (d : ℕ) (c : Surface) := transform F d (frames c)

theorem chart_inj (c : Surface) : Set.InjOn (chart c) {p | Contains c p} :=
  fun _ hp _ hq he => Prod.ext (ratio_inj hp.1 hq.1 (congrArg Prod.fst he))
    (ratio_inj hp.2 hq.2 (congrArg Prod.snd he))

theorem homogeneous_formula {F : Equation} {d : ℕ} (hf : Bidegree F d)
    {c p : Surface} (hp : Contains c p) :
    homogeneous F d p = ((raw c.1 p.1).2 * (raw c.2 p.2).2)^d *
      eval (xy (chart c p)) (localPoly F d c) := by
  rw [localPoly,eval_transform,← value_scale hf]
  unfold homogeneous frames chart
  rw [vector_of_chart hp.1, vector_of_chart hp.2]

theorem homogeneous_zero {F : Equation} {d : ℕ} (hf : Bidegree F d)
    {c p : Surface} (hp : Contains c p) :
    homogeneous F d p = 0 ↔ eval (xy (chart c p)) (localPoly F d c) = 0 := by
  rw [homogeneous_formula hf hp,mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ (mul_ne_zero (raw_valid hp.1) (raw_valid hp.2)))

theorem affine_chart (p : Pair) : chart (none,none) (affine p) = p := by
  simp [chart,affine,ratio,raw,into,Frame.act,vector]

theorem local_affine (F : Equation) (d : ℕ) : localPoly F d (none,none) = F := by
  apply poly_ext
  intro p
  rw [localPoly,eval_transform,← value_affine F d]
  simp [frames,out,Frame.act]

/-- Common zeros of the two bihomogeneous forms lying on no common curve
component. In a chart this excludes the zero set of every common factor. -/
def OffCommon (F G : Equation) (d e : ℕ) (p : Surface) : Prop :=
  homogeneous F d p = 0 ∧ homogeneous G e p = 0 ∧
    ∀ c, Contains c p → ∀ H : Equation, H ∣ localPoly F d c → H ∣ localPoly G e c →
      eval (xy (chart c p)) H ≠ 0

theorem OffCommon.in_chart {F G : Equation} {d e : ℕ}
    (hf : Bidegree F d) (hg : Bidegree G e) {p c : Surface} (hz : OffCommon F G d e p)
    (hc : Contains c p) :
    Residue.OffCommon (localPoly F d c) (localPoly G e c) (chart c p) :=
  ⟨Prod.ext ((homogeneous_zero hf hc).mp hz.1) ((homogeneous_zero hg hc).mp hz.2.1),
    hz.2.2 c hc⟩

end Sextic.Residue.Projective
