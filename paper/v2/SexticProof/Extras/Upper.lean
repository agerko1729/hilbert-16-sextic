import Sextic.Exact
import Extras.Triangular

/-!
# Generic equilibrium bound without a further perturbation

Write the equilibrium equations using the reciprocal shear parameter.
The second equation then specializes to a pure power at reciprocal zero.
This permits an interpolation argument for the actual family.
-/

noncomputable section
open Hilbert16 MvPolynomial Set Filter Topology
namespace Sextic.Upper
open Degree

abbrev ParamPoly := MvPolynomial (Fin 2) (Polynomial ℝ)

def param (b : ℕ) (p : Poly) : ParamPoly :=
  ∑ i ∈ p.support, C (Polynomial.C (p.coeff i)) * X 0 ^ (i 0 % b) *
    X 1 ^ (i 0 / b) * ((X 1 - X 0 ^ b) * C Polynomial.X) ^ (i 1)

abbrev spec (t : ℝ) : ParamPoly →+* Poly := MvPolynomial.map (Polynomial.evalRingHom t)

@[simp] theorem spec_param (b : ℕ) (p : Poly) (t : ℝ) :
    spec t (param b p) = compress b t⁻¹ p := by
  simp [spec,param,compress,Degree.vertical]

def paramG (b n : ℕ) (p : Poly) : ParamPoly := X 0 ^ n + C Polynomial.X * param b p

@[simp] theorem spec_g (b n : ℕ) (p : Poly) (t : ℝ) :
    spec t (paramG b n p) = X 0 ^ n + C t * compress b t⁻¹ p := by
  rw [paramG,map_add,map_mul,spec_param]
  simp [spec]

private theorem family_entry (L n d : ℕ) (f g : ParamPoly) (i j : Index L) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t = mat L n d (spec t f) (spec t g) i j := by
  let c : ParamPoly :=
    if n ≤ j.val 0 then g * monomial (j.val - Finsupp.single 0 n) 1
    else if sz j.val + d ≤ L then f * monomial j.val 1 else monomial j.val 1
  have he (t) : spec t c = col n d (spec t f) (spec t g) j := by
    unfold col c
    split_ifs <;> simp [spec]
  refine ⟨coeff i.val c, fun t => ?_⟩
  unfold mat
  rw [← he, spec, coeff_map]
  rfl

private theorem start (a : Data) (ha : a.regular) (hS : a.S.eval 0 = 0)
    (b : ℕ) (hb : b ≠ 0) : coeff 0 (spec 0 (param b (cleared a).1)) ≠ 0 := by
  let p := (cleared a).1
  have he : eval 0 (spec 0 (param b p)) = eval 0 p := by
    rw [spec_param,← eval_approx_zero b p 0]
    simp [compress,approx,Degree.vertical,hb]
  have hp := congrFun (cleared_velocity ha ![0,0]) 0
  rw [Pi.smul_apply,smul_eq_mul,bottom_section hS,zero_div,add_zero,mul_one] at hp
  have hz : (![0,0] : Plane) = 0 := by ext k; fin_cases k <;> rfl
  change eval ![0,0] p = _ at hp
  have hp' : eval 0 p ≠ 0 := by rw [← hz,hp]; exact (denominator_pos ha _).ne'
  rw [← he,eval_zero] at hp'
  exact hp'

theorem generic_upper (a : Data) {b n : ℕ} (hb : 2 ≤ b) (hbn : 29*b ≤ n)
    (ha : a.bounded (b^2)) (hr : a.regular) (hs : a.S.eval 0 = 0) :
    ∀ᶠ κ : ℝ in 𝓝[>] 0,
      {x : Plane | velocity (exactPhysical a b n κ) x = 0}.encard ≤ (↑(n*(27*b-1)) : ℕ∞) := by
  classical
  let d := 27*b-1
  let f := param b (cleared a).1
  let g := paramG b n (cleared a).2
  let M := fun t => mat (n*d) n d (spec t f) (spec t g)
  have hM : (M 0).det ≠ 0 := by
    have he : spec 0 g = X 0 ^ n := by simp [g]
    unfold M
    rw [he]
    exact det_start (n*d) n d (spec 0 f) (start a hr hs b (by omega))
  have he := Interpolation.det_eventually M (family_entry _ _ _ f g) hM
  have hi : Tendsto (fun κ : ℝ => κ⁻¹) (𝓝[>] 0) cofinite :=
    tendsto_inv_nhdsGT_zero.mono_right atTop_le_cofinite
  filter_upwards [hi.eventually he, self_mem_nhdsWithin] with κ hdet hκ
  have hk : κ ≠ 0 := ne_of_gt hκ
  have hm : 4 ≤ b^2 := by nlinarith
  obtain ⟨h₁, h₂⟩ := cleared_degree (by omega) a ha
  have hf : (spec κ⁻¹ f).totalDegree ≤ d := by
    rw [show f = _ from rfl,spec_param]
    apply (compress_degree (n:=26) (by omega) _ _ (by omega)).trans
    unfold d
    omega
  have hg : (spec κ⁻¹ g).totalDegree ≤ n := by
    unfold g
    rw [spec_g]
    apply (totalDegree_add _ _).trans
    apply max_le
    · exact (totalDegree_X_pow ..).le
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,zero_add]
      exact (compress_degree (by omega) _ _ h₂).trans (by omega)
  apply le_trans _ (count_bound hf hg hdet)
  apply Set.encard_le_encard
  intro x hx
  have e₁ := congrFun hx 0
  have e₂ := congrFun hx 1
  change eval x (compress b κ (cleared a).1) = 0 at e₁
  change eval x ((physical a b κ).2 + C (κ^2) * X 0 ^ n) = 0 at e₂
  simp only [physical,map_add,map_mul,eval_C,map_pow,eval_X,e₁,mul_zero,zero_add] at e₂
  change eval x (spec κ⁻¹ f) = 0 ∧ eval x (spec κ⁻¹ g) = 0
  unfold f g
  rw [spec_param,spec_g,inv_inv]
  refine ⟨e₁,?_⟩
  simp only [map_add,map_pow,eval_X,map_mul,eval_C]
  have h : eval x (compress b κ (cleared a).2) + κ * (x 0)^n = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hk
    linear_combination e₂
  rw [eq_neg_of_add_eq_zero_left h,mul_neg,← mul_assoc,inv_mul_cancel₀ hk,one_mul,add_neg_cancel]

end Sextic.Upper
