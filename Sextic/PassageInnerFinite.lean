module

public import Sextic.PassageInnerField

@[expose] public section

/-! Verify that the central chart pulls back to the finite-width rational slope. -/

noncomputable section

open Set Filter
open scoped Topology

namespace Sextic.Passage

open Strip Family
namespace Inner

theorem Z_mix (A : Degree.Data) (hd : A.d ≠ 0) (q t : ℝ) :
    Degree.Z A t (A.d*q) = zMix A t (mix q) := by
  unfold Degree.Z zMix
  rw [mix_sub, weight, mix, mul_pow,
    show A.d ^ 2 * q ^ 2 + A.d ^ 2 = A.d ^ 2 * (1 + q ^ 2) by ring]
  field_simp
  ring

theorem J_mix (A : Degree.Data) (hm : A.μ ≠ 0) {s : ℝ} (hs : s ^ 2 = 1) (v t : ℝ) :
    A.μ * Degree.J A t (s * A.μ * v) = A.W.eval t ^ 2 * t ^ 2 /
      (v ^ 2 + A.W.eval t ^ 2 + A.μ ^ 2) := by
  unfold Degree.J
  rw [mul_pow, mul_pow, hs, one_mul,
    show A.μ ^ 2 * v ^ 2 + A.μ ^ 2 * A.W.eval t ^ 2 + A.μ ^ 4 =
      A.μ ^ 2 * (v ^ 2 + A.W.eval t ^ 2 + A.μ ^ 2) by ring]
  field_simp

theorem L_mix (A : Degree.Data) (hρ : 0 < A.ρ) (hc : 2 < A.c) (q t : ℝ) :
    Degree.L A t (A.ρ * q) = rate q / A.ρ * speed A.c A.ρ t (mix q) := by
  have h₁ : den A.c t (mix q) + A.ρ * (1 - mix q) =
      (A.c * q ^ 2 + (A.c - 2) * t ^ 2 + A.ρ) / (1 + q ^ 2) := by
    unfold den
    rw [mix_sub, weight, mix]
    ring
  have h₂ : 0 < A.c * q ^ 2 + (A.c - 2) * t ^ 2 + A.ρ := by
    have hp : 0 < A.c := by linarith
    have hp' : 0 < A.c - 2 := sub_pos.mpr hc
    positivity
  unfold Degree.L speed rate
  rw [h₁, mul_pow, show A.ρ ^ 2 * q ^ 2 + A.ρ ^ 2 = A.ρ ^ 2 * (1 + q ^ 2) by ring,
    show A.c * (A.ρ ^ 2 * q ^ 2) + (A.c-2) * A.ρ ^ 2 * t ^ 2 + A.ρ ^ 3 =
      A.ρ ^ 2 * (A.c * q ^ 2 + (A.c-2) * t ^ 2 + A.ρ) by ring]
  field_simp

theorem speed_diff {c ρ t u : ℝ} (hc : 2 < c) (hr : 0 < ρ) (ht : t ≠ 0)
    (hu : u ∈ Icc 0 1) :
    speed c ρ t u - speed c 0 t u =
      -ρ * (t * (1-t^2) * (1-u) / (den c t u * (den c t u + ρ * (1-u)))) := by
  have hn := den_pos hc ht hu
  have h : 0 < den c t u + ρ * (1-u) :=
    add_pos_of_pos_of_nonneg hn (mul_nonneg hr.le (sub_nonneg.mpr hu.2))
  simp only [speed,zero_mul,add_zero]
  field_simp
  ring

variable (A : Degree.Data) (K : ℕ) (s r v x : ℝ)

theorem Z_inside (hr : 0 < r) :
    Z A K (params s r v) x = Degree.Z (atWidth A r) (T K (params s r v) x) (s * r ^ 32 * v) := by
  have he : s * r ^ 32 * v = (atWidth A r).d * (r ^ 8 * (s * r ^ 16 * v)) := by
    change _ = r ^ 8 * _; ring
  rw [he,Z_mix _ (pow_ne_zero _ hr.ne')]
  rfl

theorem F_inside (hr : 0 < r) (hs : s ^ 2 = 1) :
    F A K s (params s r v) x * weight v =
      s * factor A K (params s r v) x * r ^ 32 *
        Degree.J (atWidth A r) (T K (params s r v) x) (s * r ^ 32 * v) /
          Z A K (params s r v) x := by
  let p := params s r v
  have hm : (atWidth A r).μ = r ^ 32 := by unfold Degree.Data.μ atWidth; ring
  have hj := J_mix (atWidth A r) (by rw [hm]; positivity) hs v (T K p x)
  rw [hm, show (r ^ 32) ^ 2 = r ^ 64 by ring] at hj
  change r ^ 32 * _ = W A K p x ^ 2 * T K p x ^ 2 / (v^2 + W A K p x ^ 2 + r^64) at hj
  rw [F,impulseDen_eq]
  change s * factor A K p x * W A K p x ^ 2 * T K p x ^ 2 /
    (Z A K p x * ((v^2 + W A K p x ^ 2 + r^64) * weight v)) * weight v = _
  rw [mul_assoc (s * factor A K p x) (r^32), hj]
  change _ = _ / Z A K p x
  by_cases hz : Z A K p x = 0
  · simp [hz]
  field_simp [(weight_pos v).ne']

theorem defect_eq (hr : 0 < r) (hc : 2 < A.c)
    (ht : T K (params s r v) x ≠ 0) :
    let p := params s r v
    let t := T K p x
    speed A.c 0 t p.u * (s * r ^ 16 * p.j) - s * r ^ 32 * defect A K p x =
      s * r ^ 32 * Degree.L (atWidth A r) t (s * r ^ 32 * v) := by
  let p := params s r v
  let t := T K p x
  let q := s * r ^ 16 * v
  have hm : (atWidth A r).ρ = r ^ 16 := by unfold Degree.Data.ρ atWidth; ring
  have hl := L_mix (atWidth A r) (by rw [hm]; positivity) hc q t
  rw [hm, show r ^ 16 * q = s * r ^ 32 * v by unfold q; ring] at hl
  change Degree.L (atWidth A r) t (s * r ^ 32 * v) = p.j / r^16 * speed A.c (r^16) t p.u at hl
  have hd := speed_diff hc (pow_pos hr 16) ht (mix_mem q)
  let e := t * (1-t^2) * (1-p.u) / (N A K p x * (N A K p x + r^16 * (1-p.u)))
  change speed A.c (r^16) t p.u - speed A.c 0 t p.u = -(r^16) * e at hd
  have he : defect A K p x = p.j * e := by
    unfold defect e
    change p.j * t * (1-t^2) * (1-p.u) / (N A K p x * (N A K p x + r^16 * (1-p.u))) = _
    ring
  change speed A.c 0 t p.u * (s*r^16*p.j) - s*r^32 * defect A K p x =
    s*r^32 * Degree.L (atWidth A r) t (s*r^32*v)
  rw [hl,he,sub_eq_iff_eq_add.mp hd]
  field_simp
  ring

end Inner

namespace Inner

variable {A : Degree.Data} {K : ℕ} {s r v x ε : ℝ}

theorem finite_eq (hK : 1 < K) (hc : (K : ℝ) = A.K) (ho : Odd K)
    (hr : 0 < r) (hs : |s| = 1) (hsq : s ^ 2 = 1) (hx : x ≠ 0)
    (hv : v ∈ region (r ^ 30)) (hz : Z A K (params s r v) x ≠ 0) :
    let p := params s r v
    let t := T K p x
    (ε * (F A K s p x * weight v + G A K s p x * (r * r^30)) +
      r * (H A K s p x * (r * r^30))) / xiT (coeff K) t p.u +
        speed (coeff K) 0 t p.u * (s * r^16 * p.j) =
      s * r^32 * slope (perturbed A r ε) t (s * r^32 * v) := by
  let p := params s r v
  let t := T K p x
  let z := s * r^32 * v
  have hu : p.u ∈ Icc 0 1 := mix_mem _
  have ht : t ≠ 0 := path_ne_zero hK ho hx hu
  have he := factor_eq A K hK hc ho hx hu
  have hh : factor A K p x ≠ 0 := he.symm ▸ (xiT_pos (two_lt_coeff hK) ht hu).ne'
  have h₁ : p.z = z := offset_inside hs hr.le hv
  have h₂ := defect_eq A K s r v x hr (by rw [c_eq A K hc]; exact two_lt_coeff hK) ht
  change speed A.c 0 t p.u * (s * r ^ 16 * p.j) - s * r ^ 32 * defect A K p x = _ at h₂
  change (ε * (F A K s p x * weight v + G A K s p x * (r * r^30)) +
    r * (H A K s p x * (r * r^30))) / xiT (coeff K) t p.u +
      speed (coeff K) 0 t p.u * (s * r^16 * p.j) = s * r^32 * slope (perturbed A r ε) t z
  rw [← he, ← c_eq A K hc, sub_eq_iff_eq_add.mp h₂, F_inside A K s r v x hr hsq, G, H, h₁]
  let V := atWidth A r
  let n := 1 + z / (2 * A.R)
  change (ε * (s * factor A K p x * r ^ 32 * Degree.J V t z / Z A K p x +
      (-s * r * factor A K p x * Degree.B V t z / Z A K p x) * (r*r^30)) +
      r * (s * factor A K p x * (n / Z A K p x - defect A K p x) * (r*r^30))) / factor A K p x +
      (s * r^32 * Degree.L V t z + s * r^32 * defect A K p x) =
    s * r^32 * ((n + Degree.Z V t z * Degree.L V t z + ε * Degree.J V t z -
      ε * Degree.B V t z) / Degree.Z V t z)
  have h₃ : Degree.Z V t z = Z A K p x := (Z_inside A K s r v x hr).symm
  change Z A K p x ≠ 0 at hz
  rw [h₃]
  field_simp
  ring

def edgeU (r : ℝ) := 1 / (1+r^28)

theorem edgeU_mem (r : ℝ) : edgeU r ∈ Icc 0 1 := by
  constructor
  · unfold edgeU; positivity
  · rw [edgeU, div_le_one (by positivity)]
    exact le_add_of_nonneg_right (by positivity)

@[simp] theorem edgeU_zero : edgeU 0 = 1 := by simp [edgeU]

theorem edge_eq (hr : 0 < r) (hs : s ^ 2 = 1) :
    (params s r (r^30)⁻¹).u = edgeU r ∧ (params s r (-(r^30)⁻¹)).u = edgeU r := by
  have h : (s * r ^ 16 * (r ^ 30)⁻¹) ^ 2 = 1 / r ^ 28 := by
    rw [mul_pow, mul_pow, hs]
    field_simp
  have he : mix (s * r ^ 16 * (r ^ 30)⁻¹) = edgeU r := by
    rw [mix, h, edgeU]
    field_simp
    ring
  refine ⟨he, ?_⟩
  change mix (s * r ^ 16 * (-(r ^ 30)⁻¹)) = _
  simpa only [mix, mul_neg, neg_sq] using he

theorem U_derivative (s r v : ℝ) :
    HasDerivAt (fun z => (params s r z).u) (s*r^16*(params s r v).j) v := by
  have hh := (hasDerivAt_id' v).const_mul (s*r^16)
  have h := (mix_derivative (s*r^16*v)).comp v hh
  rw [mul_one, mul_comm (rate _) (s*r^16)] at h
  exact h

theorem T_continuous (hK : 1 < K) (ho : Odd K) {f : ℝ → ℝ}
    (hf : Continuous f) (hn : ∀ v, f v ≠ 0) (s r : ℝ) :
    Continuous (fun v => T K (params s r v) (f v)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  let u := fun v => (params s r v).u
  have hu : ∀ v, u v ∈ Icc 0 1 := fun v => mix_mem _
  have h := (path_smooth hK ho (hn v) (hu v)).continuousWithinAt
  rw [← continuousWithinAt_univ]
  exact h.comp (f := fun x => (f x,u x))
    (hf.continuousAt.prodMk (U_derivative s r v).continuousAt).continuousWithinAt
    (fun x _ => hu x)

end Inner

namespace Inner

variable {A : Degree.Data} {K : ℕ} {s r v x ε : ℝ}

/-- The nonvanishing state in the transformed chart gives a genuine graph
of the finite-width field. Travel is in the direction s. -/
theorem pullback (hK : 1 < K) (hc : (K : ℝ) = A.K) (ho : Odd K)
    (hr : 0 < r) (hs : |s| = 1) (hsq : s ^ 2 = 1) {f : ℝ → ℝ}
    (hn : ∀ v, f v ≠ 0) (hZ : ∀ v, 0 < s * Z A K (params s r v) (f v))
    (hd : ∀ v, r ^ 30 * |v| < 1 → HasDerivAt f
      (ε * (F A K s (params s r v) (f v) * weight v +
        G A K s (params s r v) (f v) * (r * r^30)) +
        r * (H A K s (params s r v) (f v) * (r * r^30))) v) :
    let t := fun v => T K (params s r v) (f v)
    let V := perturbed A r ε
    (∀ v, t v ≠ 0 ∧ 0 < s * Degree.Z V (t v) (s*r^32*v)) ∧
    ∀ v, r ^ 30 * |v| < 1 → HasDerivAt t (s*r^32 * slope V (t v) (s*r^32*v)) v := by
  constructor
  · intro v
    refine ⟨path_ne_zero hK ho (hn v) (mix_mem _), ?_⟩
    have h := hZ v
    rw [Z_inside A K s r v _ hr] at h
    exact h
  · intro v hv
    have hu : ∀ᶠ y in 𝓝 v, (params s r y).u ∈ Icc 0 1 := Eventually.of_forall fun _ => mix_mem _
    have h := path_chain hK ho (hn v) hu (hd v hv) (U_derivative s r v)
    have he := finite_eq (ε := ε) hK hc ho hr hs hsq (hn v) hv.le
      (right_ne_zero_of_mul (hZ v).ne')
    exact he ▸ h

end Inner

end Sextic.Passage
