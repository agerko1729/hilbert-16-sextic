module

public import Sextic.PairScale

@[expose] public section

/-! Simple real solutions on the two pole scales of equation (1). -/

noncomputable section
open Set Filter Topology
namespace Sextic.PowerScales

variable {m : ℕ} (d : PowerScales m)

def centre (i : Fin (m - 1)) : ℝ := (m : ℝ) - (i.val + 1 : ℕ)

def InRange (m : ℕ) (u : ℝ) : Prop := 1 / (2 * m) < |u| ∧ |u| < 2 * m

def RootAt (q : ℕ) (sign x s : ℝ) : Prop :=
  ∃ u, InRange m u ∧ d.g x (x ^ q * u) = s ∧ 0 < sign * deriv (d.g x) (x ^ q * u)

theorem den_pos (k q : ℕ) (j : Fin m) {x : ℝ} (hx : 0 < x) (u : ℝ) :
    0 < d.den k q j (x, u) := by
  unfold den
  split_ifs <;> positivity

/-- The local analytic branch persists with its derivative sign and both
strict scale bounds. The target is allowed to vary with the parameter. -/
theorem real_branch {F : ℝ × ℝ → ℝ} {u v : ℝ}
    (hu : InRange m u) (hf : ContDiffAt ℝ ⊤ F (0, u)) (hs : 0 < v * vertical F (0, u)) :
    ∀ᶠ z in 𝓝 (0, F (0, u)), ∃ t, InRange m t ∧ F (z.1, t) = z.2 ∧
      0 < v * vertical F (z.1, t) := by
  obtain ⟨H, hH, hval, he, _⟩ := local_branch hf (right_ne_zero_of_mul hs.ne')
  have hcont : ContinuousAt (fun p => v * vertical F p) (0, u) :=
    continuousAt_const.mul (vertical_contDiffAt hf).continuousAt
  have hin : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, u), InRange m q.2 :=
    (continuousAt_const.eventually_lt continuousAt_snd.abs hu.1).and
      (continuousAt_snd.abs.eventually_lt continuousAt_const hu.2)
  have hnear : Tendsto (fun q : ℝ × ℝ => (q.1, H q)) (𝓝 (0, F (0, u))) (𝓝 (0, u)) := by
    simpa only [hval] using (continuousAt_fst.prodMk hH.continuousAt).tendsto
  filter_upwards [he, hnear.eventually hin, hnear.eventually
    (continuousAt_const.eventually_lt hcont hs)] with z hz ht hv
  exact ⟨H z, ht, hz.1, hv⟩

theorem scaled_root {k q : ℕ} (h : d.Split k q 0) {u v s : ℝ}
    (hu : InRange m u) (hz : d.scaled k q 0 (0, u) = s - (m - k : ℕ))
    (hs : 0 < v * vertical (d.scaled k q 0) (0, u)) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0, s), 0 < z.1 → d.RootAt q v z.1 z.2 := by
  have hne : u ≠ 0 := abs_pos.mp ((by positivity : 0 ≤ 1 / (2 * (m : ℝ))).trans_lt hu.1)
  have hf := d.scaled_smooth (e := 0) (d.near_den_ne h hne).self_of_nhds
  have hi := real_branch hu hf hs
  rw [hz] at hi
  have hc : Continuous (fun z : ℝ × ℝ => (z.1, z.2 - (m - k : ℕ))) :=
    continuous_fst.prodMk (continuous_snd.sub continuous_const)
  filter_upwards [(hc.tendsto (0, s)).eventually hi] with z hr hp
  obtain ⟨t, ht, hv, hsgn⟩ := hr
  have hd (j : Fin m) := (d.den_pos k q j hp t).ne'
  have he := d.scaled_eq h hp.ne' hd
  have hder := d.scaled_deriv h hp.ne' hd
  simp only [pow_zero, one_mul] at he hder
  change d.scaled k q 0 (z.1, t) = z.2 - (m - k : ℕ) at hv
  refine ⟨t, ht, by linarith, (mul_pos_iff_of_pos_right (pow_pos hp q)).mp ?_⟩
  rw [mul_assoc, hder]
  exact hsgn

theorem a_ne_l (j k : Fin m) : d.a j ≠ d.l k := by
  rcases lt_or_ge j k with h | h
  · exact (d.la h).ne'
  · exact ((d.al j).trans_le (d.l_anti.antitone h)).ne

theorem ell_split (j : Fin m) : d.Split j.val (d.l j) 0 where
  small _ hk := (d.la hk).le
  large _ hk := d.l_anti.antitone hk
  far k := ((d.La j k).trans (d.al j)).le

theorem A_split (j : Fin m) : d.Split (j.val + 1) (d.a j) 0 where
  small k hk := d.a_anti.antitone (show k ≤ j by omega)
  large k hk := (d.la (show j < k by omega)).le
  far k := (d.La j k).le

theorem ell_zero (j : Fin m) (u : ℝ) : d.scaled j.val (d.l j) 0 (0, u) = u := by
  rw [d.scaled_zero (d.ell_split j) (fun k => (d.La j k).trans (d.al j))]
  simp [d.a_ne_l, d.l_anti.injective.eq_iff]

theorem A_zero (j : Fin m) (u : ℝ) : d.scaled (j.val + 1) (d.a j) 0 (0, u) = u⁻¹ := by
  rw [d.scaled_zero (d.A_split j) (d.La j)]
  simp [fun k => (d.a_ne_l j k).symm, d.a_anti.injective.eq_iff]

theorem range_difference {j k : ℕ} (hj : j ≤ m) (hk : k ≤ m) (hne : j ≠ k) :
    InRange m ((j : ℝ) - k) := by
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
  have h1 : 1 ≤ |(j : ℝ) - k| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast (show j + 1 ≤ k by omega)
      linarith [neg_le_abs ((j : ℝ) - k)]
    · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast (show k + 1 ≤ j by omega)
      linarith [le_abs_self ((j : ℝ) - k)]
  refine ⟨lt_of_lt_of_le ?_ h1, abs_lt.mpr ⟨?_, ?_⟩⟩
  · exact (div_lt_one (by positivity)).mpr (by linarith)
  · linarith [Nat.cast_nonneg (α := ℝ) j]
  · linarith [Nat.cast_nonneg (α := ℝ) k]

theorem InRange.ne_zero {u : ℝ} (hu : InRange m u) : u ≠ 0 :=
  abs_pos.mp ((by positivity : 0 ≤ 1 / (2 * (m : ℝ))).trans_lt hu.1)

theorem InRange.inv {u : ℝ} (hu : InRange m u) : InRange m u⁻¹ := by
  have hp := abs_pos.mpr hu.ne_zero
  have hm := hp.trans hu.2
  unfold InRange
  rw [abs_inv, one_div]
  exact ⟨(inv_lt_inv₀ hm hp).mpr hu.2, (inv_lt_comm₀ hp hm).mpr (by simpa using hu.1)⟩

theorem ell_root (i : Fin (m - 1)) (j : Fin m) (hne : j.val ≠ i.val + 1) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0, centre i), 0 < z.1 → d.RootAt (d.l j) 1 z.1 z.2 := by
  have hu := range_difference j.isLt.le (by omega : i.val + 1 ≤ m) hne
  apply d.scaled_root (d.ell_split j) hu
  · rw [d.ell_zero, centre, Nat.cast_sub j.isLt.le]
    ring
  · unfold vertical
    simp [d.ell_zero]

theorem A_root (i : Fin (m - 1)) (j : Fin m) (hne : j.val ≠ i.val) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0, centre i), 0 < z.1 → d.RootAt (d.a j) (-1) z.1 z.2 := by
  have hu := range_difference j.isLt.le (by omega : i.val ≤ m) hne
  apply d.scaled_root (d.A_split j) hu.inv
  · rw [d.A_zero, inv_inv, centre, Nat.cast_sub (by omega : j.val + 1 ≤ m)]
    push_cast
    ring
  · unfold vertical
    simp only [d.A_zero, deriv_inv, neg_mul, one_mul, neg_neg]
    exact inv_pos.mpr (sq_pos_of_ne_zero hu.inv.ne_zero)

end Sextic.PowerScales
