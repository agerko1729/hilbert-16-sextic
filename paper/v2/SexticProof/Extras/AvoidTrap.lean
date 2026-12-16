import Sextic.ClockTrap
import Extras.AvoidBasics

/-!
# Excluding the rectangle during the central passage

The inward-pointing argument from `Sextic.Trap` bounds the ordinate
at every time up to the first hit of the axis. The same trapezoids as
in `Sextic.ClockTrap` lie strictly above the rectangle.
-/
noncomputable section
open Set Filter Topology Hilbert16
namespace Sextic.Avoid

variable {σ M N : ℝ}

private theorem inward {f : ℝ → ℝ} {d t : ℝ}
    (hf : HasDerivAt f d t) (hp : 0 ≤ f t) (h : f t = 0 → 0 < d) :
    ∀ᶠ u in 𝓝[>] t, 0 ≤ f u := by
  rcases hp.eq_or_lt with he|hg
  · have hd : ∀ᶠ u in 𝓝[>] t, 0 < slope f t u :=
      ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp
        hf.hasDerivWithinAt) (Ioi_mem_nhds (h he.symm))
    filter_upwards [self_mem_nhdsWithin, hd] with u hu hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hu)] at hd
    linarith
  · exact ((hf.continuousAt.eventually (lt_mem_nhds hg)).filter_mono
      nhdsWithin_le_nhds).mono fun _ hu => hu.le

variable {V : Field} {z : ℝ → Plane} {T : ℝ}

private theorem trap_stays
    (hd : σ=1 ∨ σ= -1) (hN : 0 ≤ N)
    (hl : ∀ x ∈ trap σ M N, σ*x 0= -1 → 0 < velocity V x 0)
    (hs : ∀ x ∈ trap σ M N, |x 1|=M+N*(1+σ*x 0) → |velocity V x 1| < N*velocity V x 0)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (σ • velocity V (z t)) t)
    (h₀ : z 0 ∈ trap σ M N) (hneg : ∀ t ∈ Ico 0 T, σ*z t 0 < 0) :
    ∀ t ∈ Icc 0 T, z t ∈ trap σ M N := by
  have hc : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have hcl : IsClosed (z ⁻¹' trap σ M N ∩ Icc 0 T) := by
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc (compact_trap hd hN).isClosed
  apply hcl.Icc_subset_of_forall_exists_gt h₀
  rintro t ⟨hi,ht⟩ b hb
  change z t ∈ trap σ M N at hi
  let v := velocity V (z t)
  have h := hasDerivAt_pi.mp (hz t ⟨ht.1,ht.2.le⟩)
  have hx' : HasDerivAt (fun s => σ*z s 0) (v 0) t := by
    have hσ : σ*σ = 1 := by rcases hd with rfl|rfl <;> norm_num
    simpa only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, hσ, one_mul] using (h 0).const_mul σ
  have hy' : HasDerivAt (fun s => z s 1) (σ*v 1) t := h 1
  let B := fun s => M+N*(1+σ*z s 0)
  have hb' : HasDerivAt B (N*v 0) t := ((hx'.const_add 1).const_mul N).const_add M
  have hp : |z t 1| ≤ B t := hi.2
  have hv (he : |z t 1|=B t) : |σ*v 1| < N*v 0 := by
    have hd' : |σ| = 1 := by rcases hd with rfl|rfl <;> norm_num
    rw [abs_mul,hd',one_mul]
    exact hs _ hi he
  have hleft : ∀ᶠ s in 𝓝[>] t, 0 ≤ 1+σ*z s 0 := by
    apply inward (hx'.const_add 1) (by linarith [hi.1.1])
    intro he
    exact hl _ hi (by linarith)
  have hright : ∀ᶠ s in 𝓝[>] t, σ*z s 0 < 0 :=
    (hx'.continuousAt.eventually (gt_mem_nhds (hneg t ht))).filter_mono nhdsWithin_le_nhds
  have htop : ∀ᶠ s in 𝓝[>] t, 0 ≤ B s - z s 1 := by
    apply inward (hb'.sub hy') (by linarith [le_abs_self (z t 1)])
    intro he
    have hh := hv (by linarith [le_abs_self (z t 1)])
    linarith [le_abs_self (σ*v 1)]
  have hbot : ∀ᶠ s in 𝓝[>] t, 0 ≤ B s + z s 1 := by
    apply inward (hb'.add hy') (by linarith [neg_le_abs (z t 1)])
    intro he
    have hh := hv (by linarith [neg_le_abs (z t 1)])
    linarith [neg_le_abs (σ*v 1)]
  apply nonempty_of_mem (f := 𝓝[>] t)
  filter_upwards [hleft,hright,htop,hbot,Ioc_mem_nhdsGT hb] with s h₁ h₂ h₃ h₄ h₅
  refine ⟨⟨⟨by linarith,h₂.le⟩,?_⟩,h₅⟩
  change |z s 1| ≤ B s
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma trap_bounds {σ M N : ℝ} (hd : σ=1 ∨ σ= -1) (hN : 0 < N)
    {x : Plane} (hx : x ∈ trap σ M N) :
    |x 0| ≤ 1 ∧ |x 1| ≤ M+N ∧ M ≤ M+N*(1+σ*x 0) := by
  obtain ⟨⟨hl, hr⟩, hz⟩ := hx
  refine ⟨abs_le.mpr ?_, ?_, ?_⟩
  · rcases hd with rfl|rfl <;> constructor <;> linarith
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hN.le hr]
  · exact le_add_of_nonneg_right (mul_nonneg hN.le (by linarith))

theorem cleared_cross {A : Degree.Data} (ha : A.regular) {M N : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hR : M+N < A.R)
    (hbig : 1 < A.R) (hG : ∀ t, |t| ≤ 1 → |Degree.gPrime A t| < N/2) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), 0 < p.1 → 0 < p.2 →
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ x : Plane, σ*x 0= -1 → |x 1| ≤ M →
      ∃ T > 0, ∃ z : ℝ → Plane, z 0=x ∧ z T 0=0 ∧ |z T 1| ≤ M+N ∧
        (∀ t ∈ Icc 0 T, HasDerivAt z
          (σ • velocity (Degree.clearedField (Passage.perturbed A p.1 p.2)) (z t)) t) ∧
        (∀ t ∈ Ioo 0 T, σ*z t 0 < 0) ∧ ∀ t ∈ Icc 0 T, z t ∉ box A.R := by
  filter_upwards [Clock.estimates ha hM hN hR hG, Sextic.cleared_cross ha hM hN hR hG]
    with p hp hc hr he σ hd x hx hy
  let a := Passage.perturbed A p.1 p.2
  let V := Degree.clearedField a
  have hb (y : Plane) (ht : y ∈ trap σ M N) := trap_bounds hd hN ht
  have hl (y : Plane) (ht : y ∈ trap σ M N) (hs : σ*y 0 = -1) : 0 < velocity V y 0 := by
    have hsq : y 0^2 = 1 := by
      rcases hd with rfl|rfl
      · rw [one_mul] at hs
        norm_num [hs]
      · have : y 0 = 1 := by linarith
        simp [this]
    simpa [Degree.L,hsq] using (hp hr he y (hb y ht).1 (hb y ht).2.1).1
  have hs (y : Plane) (ht : y ∈ trap σ M N) (hs : |y 1| = M+N*(1+σ*y 0)) :
      |velocity V y 1| < N * velocity V y 0 :=
    (hp hr he y (hb y ht).1 (hb y ht).2.1).2 (hs.symm ▸ (hb y ht).2.2)
  obtain ⟨T,hT,z,h₀,h₁,h₂,hz,hneg⟩ := hc hr he σ hd x hx hy
  have hinit : z 0 ∈ trap σ M N := by simpa [trap,h₀,hx] using hy
  have hside (t : ℝ) (ht : t ∈ Ico 0 T) : σ*z t 0 < 0 := by
    rcases ht.1.eq_or_lt with rfl|ht'
    · rw [h₀,hx]; norm_num
    · exact hneg t ⟨ht',ht.2⟩
  have hstay := trap_stays hd hN.le hl hs hz hinit hside
  refine ⟨T,hT,z,h₀,h₁,h₂,hz,hneg,?_⟩
  intro t ht hm
  have hheight := (abs_le.mp (hb _ (hstay t ht)).2.1).1
  linarith [(abs_le.mp hm.2).2]

end Sextic.Avoid
