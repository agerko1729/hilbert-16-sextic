import Extras.ResidueRectangle
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Bihomogenizing the two equations

Each support exponent is at most the chosen degree on its own axis.
Independent linear substitutions in the two homogeneous pairs preserve
this bound after dehomogenization.
-/
noncomputable section
namespace Sextic.Residue.Projective
open MvPolynomial

def scale (c : ℂ) (x : Pair) : Pair := (c*x.1,c*x.2)

def mon (d j : ℕ) (x : Pair) : ℂ := x.1^j * x.2^(d-j)

/-- Value of the bihomogeneous form of bidegree (d,d). -/
def value (F : Equation) (d : ℕ) (x y : Pair) : ℂ :=
  ∑ j ∈ F.support, coeff j F * (mon d (j 0) x * mon d (j 1) y)

theorem value_affine (F : Equation) (d : ℕ) (p : Pair) :
    value F d (p.1,1) (p.2,1) = eval (xy p) F := by
  simp only [eval_eq', value, mon, Fin.prod_univ_two, xy, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, mul_one]

private theorem mon_scale {d j : ℕ} (hj : j ≤ d) (c : ℂ) (x : Pair) :
    mon d j (scale c x) = c^d * mon d j x := by
  have he : c^j * c^(d-j) = c^d := by rw [← pow_add, show j+(d-j)=d by omega]
  simp only [mon,scale,mul_pow,← he]
  ring

theorem value_scale {F : Equation} {d : ℕ} (hf : Bidegree F d)
    (a b : ℂ) (x y : Pair) :
    value F d (scale a x) (scale b y) = (a*b)^d * value F d x y := by
  unfold value
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mon_scale ((monomial_le_degreeOf 0 hj).trans (hf 0)),
    mon_scale ((monomial_le_degreeOf 1 hj).trans (hf 1)),mul_pow]
  ring

/-- Linear substitution on a pair of homogeneous coordinates. -/
structure Frame where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

def Frame.act (A : Frame) (x : Pair) : Pair :=
  (A.a*x.1+A.b*x.2, A.c*x.1+A.d*x.2)

def Frame.comp (A B : Frame) : Frame :=
  ⟨A.a*B.a+A.b*B.c, A.a*B.b+A.b*B.d, A.c*B.a+A.d*B.c, A.c*B.b+A.d*B.d⟩

theorem Frame.act_comp (A B : Frame) (x : Pair) :
    (A.comp B).act x = A.act (B.act x) := by
  apply Prod.ext <;> simp only [act,comp] <;> ring

theorem Frame.act_scale (A : Frame) (c : ℂ) (x : Pair) :
    A.act (scale c x) = scale c (A.act x) := by
  apply Prod.ext <;> simp only [act,scale] <;> ring

def linear (a b : ℂ) (i : Fin 2) : Equation := C a * X i + C b

def Frame.term (A : Frame) (i : Fin 2) (d k : ℕ) : Equation :=
  linear A.a A.b i ^ k * linear A.c A.d i ^ (d-k)

abbrev Frames := Frame × Frame

def transform (F : Equation) (d : ℕ) (A : Frames) : Equation :=
  ∑ j ∈ F.support, C (coeff j F) * (A.1.term 0 d (j 0) * A.2.term 1 d (j 1))

theorem eval_transform (F : Equation) (d : ℕ) (A : Frames) (p : Pair) :
    eval (xy p) (transform F d A) = value F d (A.1.act (p.1,1)) (A.2.act (p.2,1)) := by
  simp [transform,value,Frame.term,linear,Frame.act,mon,xy]

private theorem degree_linear (a b : ℂ) (i k : Fin 2) :
    (linear a b i).degreeOf k ≤ if k = i then 1 else 0 := by
  apply (degreeOf_add_le ..).trans
  refine max_le ((degreeOf_C_mul_le _ k _).trans ?_) ?_
  · rw [degreeOf_X]
  · rw [degreeOf_C]; exact Nat.zero_le _

private theorem degree_term (A : Frame) (i k : Fin 2) {d j : ℕ} (hj : j ≤ d) :
    (A.term i d j).degreeOf k ≤ if k = i then d else 0 := by
  apply (degreeOf_mul_le ..).trans
  apply (add_le_add ((degreeOf_pow_le ..).trans
    (Nat.mul_le_mul_left j (degree_linear A.a A.b i k))) ((degreeOf_pow_le ..).trans
    (Nat.mul_le_mul_left (d-j) (degree_linear A.c A.d i k)))).trans
  split_ifs <;> omega

theorem transform_degree {F : Equation} {d : ℕ} (hf : Bidegree F d) (A : Frames) :
    Bidegree (transform F d A) d := by
  intro k
  apply (degreeOf_sum_le ..).trans
  refine Finset.sup_le fun j hj => ?_
  apply (degreeOf_C_mul_le _ k _).trans
  apply (degreeOf_mul_le ..).trans
  apply (add_le_add (degree_term A.1 0 k ((monomial_le_degreeOf 0 hj).trans (hf 0)))
    (degree_term A.2 1 k ((monomial_le_degreeOf 1 hj).trans (hf 1)))).trans
  fin_cases k <;> simp

theorem poly_ext {F G : Equation} (h : ∀ p, eval (xy p) F = eval (xy p) G) : F = G := by
  apply MvPolynomial.funext
  intro x
  have he : xy (x 0,x 1) = x := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact h _

end Sextic.Residue.Projective
