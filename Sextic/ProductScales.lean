module

public import Sextic.RealScales

@[expose] public section

/-! Simple real branches at the scales of the polynomial part. -/

noncomputable section
open Set Filter Topology
namespace Sextic.PowerScales

variable {m : ℕ} (d : PowerScales m) (j : Fin m)

theorem L_split : d.PoleSplit m (d.L j) 0 where
  small k _ := (d.La k j).le
  large _ h := by omega

/-- The positive reciprocal magnitude of the large prefactor. -/
def outerGain (x : ℝ) : ℝ := ∏ k, x ^ (d.L k - d.L j)

def outerFactor (k : Fin m) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ (d.L k - d.L j) - p.1 ^ (d.L j - d.L k) * p.2

def outer (p : ℝ × ℝ) : ℝ :=
  d.outerGain j p.1 * ((∑ k, d.poleTerm m (d.L j) 0 k p) - 1) +
    ∏ k, d.outerFactor j k p

theorem outerGain_pos {x : ℝ} (hx : 0 < x) : 0 < d.outerGain j x :=
  Finset.prod_pos fun _ _ => pow_pos hx _

theorem outerGain_smooth : ContDiff ℝ ⊤ (d.outerGain j) :=
  contDiff_prod (fun _ _ => contDiff_id.pow _)

theorem outer_smooth {u : ℝ} (hu : u ≠ 0) : ContDiffAt ℝ ⊤ (d.outer j) (0, u) := by
  have h₁ : ContDiffAt ℝ ⊤ (Prod.fst : ℝ × ℝ → ℝ) (0, u) := contDiffAt_fst
  have h₂ : ContDiffAt ℝ ⊤ (Prod.snd : ℝ × ℝ → ℝ) (0, u) := contDiffAt_snd
  have hp : ∀ k, ContDiffAt ℝ ⊤ (d.poleTerm m (d.L j) 0 k) (0, u) := by
    intro k
    have hk : d.den m (d.L j) k (0, u) ≠ 0 := by
      rw [d.den_zero (d.L_split j), ite_eq_left k.isLt]
      exact pow_ne_zero _ hu
    unfold poleTerm den at *
    simp only [ite_eq_left k.isLt] at hk ⊢
    exact ((h₁.pow _).mul ((h₁.pow _).add h₂)).div ((h₂.pow 2).add (h₁.pow _)) hk
  have hf : ∀ k, ContDiffAt ℝ ⊤ (d.outerFactor j k) (0, u) := fun _ =>
    (h₁.pow _).sub ((h₁.pow _).mul h₂)
  exact (((d.outerGain_smooth j).comp contDiff_fst).contDiffAt.mul
    ((ContDiffAt.sum fun k _ => hp k).sub contDiffAt_const)).add (contDiffAt_prod fun k _ => hf k)

theorem outer_eq {x : ℝ} (hx : 0 < x) (u : ℝ) :
    d.outer j (x, u) = d.outerGain j x * d.g x (x ^ d.L j * u) := by
  have hp (k : Fin m) : d.poleTerm m (d.L j) 0 k (x, u) =
      (x ^ (d.l k + d.a k) + x ^ d.a k * (x ^ d.L j * u)) /
        ((x ^ d.L j * u) ^ 2 + x ^ (d.l k + d.a k)) := by
    simpa [k.isLt] using d.poleTerm_mul (d.L_split j) k hx.ne' (d.den_pos m _ k hx u).ne'
  have hf (k : Fin m) : d.outerFactor j k (x, u) =
      x ^ (d.L k - d.L j) * (1 - x ^ d.L j * u / x ^ d.L k) := by
    unfold outerFactor
    rcases le_total (d.L j) (d.L k) with h | h
    · rw [Nat.sub_eq_zero_of_le h, pow_zero, one_mul, pow_sub₀ x hx.ne' h]
      field_simp
    · rw [Nat.sub_eq_zero_of_le h, pow_zero, one_mul, pow_sub₀ x hx.ne' h, div_eq_mul_inv]
      ring
  simp_rw [outer, g, hp, hf, Finset.prod_mul_distrib, outerGain]
  ring

theorem outer_deriv {x : ℝ} (hx : 0 < x) (u : ℝ) :
    vertical (d.outer j) (x, u) = d.outerGain j x * (deriv (d.g x) (x ^ d.L j * u) * x ^ d.L j) := by
  have hd : DifferentiableAt ℝ (d.g x) (x ^ d.L j * u) :=
    (d.g_contDiffAt (fun _ => by positivity)).differentiableAt (by simp)
  have h := ((hd.hasDerivAt.comp u ((hasDerivAt_id' u).const_mul (x ^ d.L j))).const_mul
    (d.outerGain j x)).deriv
  unfold vertical
  simp_rw [d.outer_eq j hx]
  simpa only [Function.comp_apply, mul_one] using h

theorem outerGain_zero : d.outerGain j 0 = if j.val = 0 then 1 else 0 := by
  unfold outerGain
  split_ifs with hj
  · apply Finset.prod_eq_one
    intro k _
    rw [Nat.sub_eq_zero_of_le (d.L_anti.antitone (show j ≤ k by omega)), pow_zero]
  · let k : Fin m := ⟨0, by omega⟩
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    exact zero_pow (Nat.sub_ne_zero_of_lt (d.L_anti (show k < j from Nat.pos_of_ne_zero hj)))

theorem outer_zero (u : ℝ) :
    d.outer j (0, u) = -(d.outerGain j 0) + (-u) ^ j.val * (1 - u) := by
  have hp (k : Fin m) : d.poleTerm m (d.L j) 0 k (0, u) = 0 := by
    rw [d.poleTerm_zero (d.L_split j)]
    simp [(d.La k j).ne', ((d.La k j).trans (d.al k)).ne']
  have hf (k : Fin m) : d.outerFactor j k (0, u) =
      (if k < j then -u else 1) * (if k = j then 1 - u else 1) := by
    rcases lt_trichotomy k j with h | h | h
    · simp [outerFactor, h, h.ne, Nat.sub_ne_zero_of_lt (d.L_anti h),
        Nat.sub_eq_zero_of_le (d.L_anti h).le]
    · simp [outerFactor, h]
    · simp [outerFactor, not_lt_of_ge h.le, h.ne', Nat.sub_ne_zero_of_lt (d.L_anti h),
        Nat.sub_eq_zero_of_le (d.L_anti h).le]
  have hlt : Finset.univ.filter (fun k => k < j) = Finset.Iio j := by ext; simp
  simp_rw [outer, hp, hf, Finset.prod_mul_distrib]
  rw [Finset.prod_ite]
  simp [hlt, Fin.card_Iio]

theorem outer_seed (i : Fin (m - 1)) :
    ∃ u : ℝ, InRange m u ∧ d.outer j (0, u) = d.outerGain j 0 * centre i ∧
      0 < -((-1 : ℝ) ^ j.val) * vertical (d.outer j) (0, u) := by
  by_cases hj : j.val = 0
  · have hu : InRange m (-centre i) := by
      rw [centre, neg_sub]
      exact range_difference (by omega) le_rfl (by omega)
    have hf : (fun u => d.outer j (0, u)) = fun u => -u := by
      funext u
      rw [d.outer_zero, d.outerGain_zero, ite_eq_left hj, hj, pow_zero]
      ring
    refine ⟨-centre i, hu, ?_, ?_⟩
    · rw [d.outer_zero, d.outerGain_zero, ite_eq_left hj, hj, pow_zero]
      ring
    · rw [vertical, hf, hj, pow_zero]
      simp
  · have hu : InRange m 1 := by
      simpa using (range_difference (m := m) (j := 1) (k := 0) (by omega) (by omega) (by omega))
    have hf : (fun u => d.outer j (0, u)) = fun u => (-u) ^ j.val * (1 - u) := by
      funext u
      simp [d.outer_zero, d.outerGain_zero, hj]
    refine ⟨1, hu, ?_, ?_⟩
    · simp [d.outer_zero, d.outerGain_zero, hj]
    · have h := (((hasDerivAt_id' (1 : ℝ)).neg.pow j.val).mul
        ((hasDerivAt_id' (1 : ℝ)).const_sub 1)).deriv
      have hv : vertical (d.outer j) (0, 1) = -((-1 : ℝ) ^ j.val) := by
        rw [vertical, hf]
        change deriv (fun u : ℝ => (-u) ^ j.val * (1 - u)) 1 = _ at h
        simpa using h
      rw [hv]
      exact mul_self_pos.mpr (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num)))

theorem L_root (i : Fin (m - 1)) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0, centre i), 0 < z.1 →
      d.RootAt (d.L j) (-((-1 : ℝ) ^ j.val)) z.1 z.2 := by
  obtain ⟨u, hu, hz, hd⟩ := d.outer_seed j i
  have hi := real_branch hu (d.outer_smooth j hu.ne_zero) hd
  rw [hz] at hi
  have hc : Continuous (fun z : ℝ × ℝ => (z.1, d.outerGain j z.1 * z.2)) :=
    continuous_fst.prodMk (((d.outerGain_smooth j).continuous.comp continuous_fst).mul continuous_snd)
  filter_upwards [(hc.tendsto (0, centre i)).eventually hi] with z hr hp
  obtain ⟨t, ht, hv, hsgn⟩ := hr
  change d.outer j (z.1, t) = d.outerGain j z.1 * z.2 at hv
  change 0 < -((-1 : ℝ) ^ j.val) * vertical (d.outer j) (z.1, t) at hsgn
  rw [d.outer_eq j hp] at hv
  have hg := d.outerGain_pos j hp
  refine ⟨t, ht, mul_left_cancel₀ hg.ne' hv, ?_⟩
  rw [d.outer_deriv j hp, mul_left_comm] at hsgn
  exact (mul_pos_iff_of_pos_right (pow_pos hp (d.L j))).mp (by
    rw [mul_assoc]
    exact (mul_pos_iff_of_pos_left hg).mp hsgn)

end Sextic.PowerScales
