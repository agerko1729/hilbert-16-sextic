module

public import Sextic.PassageOuter
public import Mathlib.Tactic

@[expose] public section

/-! Continuous coefficients for crossing from fixed transverse sections
to the edges of the shrinking strips. Off both strips, r³/z and
r³/(z+2R) have modulus at most |r|. The clipped extension below has
this bound even inside a strip. -/
noncomputable section
open Filter Set Topology
namespace Sextic.Tail
open Degree Passage
abbrev Pair := ℝ × ℝ

def ratio (r z : ℝ) := r^3*z / max (r^4) (z^2)

lemma ratio_bound (r z : ℝ) : |ratio r z| ≤ |r| := by
  by_cases hr : r = 0
  · simp [ratio,hr]
  have hk : 0 < max (r^4) (z^2) := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h : r^2*|z| ≤ max (r^4) (z^2) := by
    nlinarith [sq_nonneg (r^2 - |z|),sq_abs z,le_max_left (r^4) (z^2),le_max_right (r^4) (z^2)]
  rw [ratio,abs_div,abs_mul,abs_pow,abs_of_pos hk,div_le_iff₀ hk,
    show |r|^3 = |r| * r^2 by rw [pow_succ',sq_abs],mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma ratio_exact {r z : ℝ} (hr : 0 < r) (hz : r^2 ≤ |z|) : ratio r z = r^3/z := by
  have he : r^4 ≤ z^2 := by nlinarith [sq_abs z]
  have hn : z ≠ 0 := abs_pos.mp ((pow_pos hr 2).trans_le hz)
  rw [ratio,max_eq_right he]
  field_simp

lemma ratio_cont : Continuous (fun p : Pair => ratio p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : p.1 = 0
  · have hc : Tendsto (fun q : Pair => |q.1|) (𝓝 p) (𝓝 0) := by
      simpa [h] using (continuous_fst.abs.tendsto p)
    have hp : ratio p.1 p.2 = 0 := by simp [ratio,h]
    change Tendsto (fun q : Pair => ratio q.1 q.2) (𝓝 p) (𝓝 (ratio p.1 p.2))
    rw [hp]
    exact squeeze_zero_norm (fun q => ratio_bound _ _) hc
  have he : max (p.1^4) (p.2^2) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  unfold ratio
  fun_prop (disch := assumption)

def T (k l : ℕ) (b : ℝ) (p : Pair) : ℝ := p.1^k * ratio p.1 (p.2+b)^l
lemma continuous_T (k l : ℕ) (b : ℝ) : Continuous (T k l b) :=
  (continuous_fst.pow _).mul ((ratio_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).pow _)

variable (A : Data)

def Z (p : Pair) (t : ℝ) := (-gPrime A t + T 10 2 0 p * A.W.eval t) / (1 + T 10 2 0 p)
def L (p : Pair) (t : ℝ) := 2*T 23 3 0 p * t * (1-t^2) /
  ((1+T 26 2 0 p)*(A.c + (A.c-2)*T 26 2 0 p*t^2 + T 42 2 0 p))
def J (p : Pair) (t : ℝ) := T 26 2 0 p * (A.W.eval t)^2*t^2 /
  (1+ T 58 2 0 p * (A.W.eval t)^2 + T 122 2 0 p)
def B (p : Pair) (t : ℝ) := T 2 2 (2*A.R) p * A.S.eval t /
  (2*A.K*(1+T 10 2 (2*A.R) p))
def slow (p : Pair) (t : ℝ) := (1+p.2/(2*A.R))/(Z A p t) + L A p t
def fast (p : Pair) (t : ℝ) := (J A p t - B A p t)/(Z A p t)

lemma zero (z t : ℝ) : Z A (0,z) t = -gPrime A t ∧
    slow A (0,z) t = (1+z/(2*A.R))/(-gPrime A t) ∧ fast A (0,z) t = 0 := by
  simp [Z,slow,fast,J,B,L,T]

lemma outside (ε t : ℝ) {r z : ℝ} (hr : 0 < r) (hz : r^2 ≤ |z|) (hw : r^2 ≤ |z+2*A.R|) :
    Z A (r,z) t = Degree.Z (perturbed A r ε) t z ∧
    L A (r,z) t = Degree.L (perturbed A r ε) t z ∧
    J A (r,z) t = Degree.J (perturbed A r ε) t z ∧
    B A (r,z) t = Degree.B (perturbed A r ε) t z := by
  have hn : z ≠ 0 := abs_pos.mp ((pow_pos hr 2).trans_le hz)
  have hh : z+2*A.R ≠ 0 := abs_pos.mp ((pow_pos hr 2).trans_le hw)
  have hZ := ratio_exact hr hz
  have hW := ratio_exact hr hw
  have hg : gPrime (perturbed A r ε) t = gPrime A t := rfl
  have hc : (perturbed A r ε).c = A.c := rfl
  simp only [Z,L,J,B,T,add_zero,hZ,hW,Degree.Z,Degree.L,Degree.J,Degree.B,hg,hc]
  simp only [Data.ρ,Data.μ,perturbed,atWidth]
  have eqn (x y u v D : ℝ) (hd : D ≠ 0) (he : x*D=u) (hf : y*D=v) : x/y = u/v := by
    rw [← he,← hf,mul_div_mul_right _ _ hd]
  refine ⟨eqn _ _ _ _ (z^2) (pow_ne_zero _ hn) ?_ ?_,
    eqn _ _ _ _ (z^4) (pow_ne_zero _ hn) ?_ ?_,
    eqn _ _ _ _ (z^2) (pow_ne_zero _ hn) ?_ ?_,
    eqn _ _ _ _ ((z+2*A.R)^2) (pow_ne_zero _ hh) ?_ ?_⟩ <;> field_simp

lemma slope_exact (ε t : ℝ) {r z : ℝ} (hr : 0 < r) (hz : r^2 ≤ |z|) (hw : r^2 ≤ |z+2*A.R|)
    (hn : Z A (r,z) t ≠ 0) :
    slope (perturbed A r ε) t z = slow A (r,z) t + ε * fast A (r,z) t := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := outside A ε t hr hz hw
  unfold Passage.slope slow fast
  rw [← h₁,← h₂,← h₃,← h₄]
  change (1+z/(2*A.R) + _ + ε*_ - ε*_) / _ = _
  generalize 1 + z / (2*A.R) = v
  field_simp; ring
end Sextic.Tail
