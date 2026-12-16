module

public import Sextic.DegreeLeg

@[expose] public section

/-!
# A horizontal progress function at positive width

The excursion can reverse the horizontal velocity. On a compact region where
the horizontal drift after subtraction of the excursion is positive, we
construct a scalar function increasing at a uniformly positive rate along
solution arcs. The regularization at the zeros of the excursion numerator
adds a multiple of the horizontal velocity with favorable sign there.
-/
noncomputable section
open Set Filter Topology Hilbert16
namespace Sextic
namespace Clock
open Degree

def N (t : ℝ) := t * (1 - t^2)
def N' (t : ℝ) := 1 - 3*t^2
def p (a : Data) (t : ℝ) := (a.c-2)*t^2+a.ρ
def u (a : Data) (z : ℝ) := z^2/(z^2+a.ρ^2)
def u' (a : Data) (z : ℝ) := 2*z*a.ρ^2/(z^2+a.ρ^2)^2
def den (a : Data) (t z : ℝ) := (1-u a z)*p a t+u a z*a.c
def E (a : Data) (t : ℝ) := N' t+a.c-p a t
def ν (δ t : ℝ) := δ/(N t^2+δ)

variable {a : Data} {δ : ℝ}

theorem N_deriv (t : ℝ) : HasDerivAt N (N' t) t := by
  convert! (hasDerivAt_id' t).mul (((hasDerivAt_id' t).fun_pow 2).const_sub 1) using 1
  unfold N'
  ring

theorem u_deriv (ha : a.regular) (z : ℝ) : HasDerivAt (u a) (u' a z) z := by
  have hr : 0 < a.ρ := pow_pos ha.1 _
  have h : 0 < z^2+a.ρ^2 := by positivity
  have hz := (hasDerivAt_id' z).fun_pow 2
  convert! hz.div (hz.add_const (a.ρ^2)) h.ne' using 1
  unfold u'
  ring

theorem u_mem (ha : a.regular) (z : ℝ) : u a z ∈ Ico 0 1 := by
  have hr : 0 < a.ρ := pow_pos ha.1 _
  have h : 0 < z^2+a.ρ^2 := by positivity
  exact ⟨div_nonneg (sq_nonneg _) h.le, (div_lt_one h).mpr (lt_add_of_pos_right _ (sq_pos_of_pos hr))⟩

theorem den_pos (ha : a.regular) (t z : ℝ) : 0 < den a t z := by
  have hr : 0 < a.ρ := pow_pos ha.1 _
  have hc := two_lt_c ha
  have hp : 0 < p a t := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hc.le) (sq_nonneg _)) hr
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (u_mem ha z).2) hp)
    (mul_nonneg (u_mem ha z).1 (by linarith))

theorem den_L (ha : a.regular) (t z : ℝ) : den a t z * L a t z = N t * u' a z := by
  have hr : 0 < a.ρ := pow_pos ha.1 _
  have hc : 0 < a.c := by linarith [two_lt_c ha]
  have hc' : 0 < a.c-2 := sub_pos.mpr (two_lt_c ha)
  have h : 0 < z^2+a.ρ^2 := by positivity
  have h' : 0 < a.c*z^2 + (a.c-2)*a.ρ^2*t^2 + a.ρ^3 := by positivity
  unfold den u p L N u'
  field_simp [h.ne', h'.ne']
  ring

def rate (a : Data) (δ t : ℝ) := -(E a t * N t)/(N t^2+δ)
def Q (a : Data) (δ t : ℝ) := Real.exp (∫ s in (0:ℝ)..t, rate a δ s)
def weight (a : Data) (δ t : ℝ) := Q a δ t * (p a t + ν δ t * (E a t ^ 2 + 1))
def H (a : Data) (δ : ℝ) (x : Plane) :=
  (∫ s in (0:ℝ)..x 0, weight a δ s) - Q a δ (x 0) * N (x 0) * u a (x 1)

private theorem primitive {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ s in (0:ℝ)..x, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem Q_deriv (hδ : 0 < δ) (t : ℝ) : HasDerivAt (Q a δ) (Q a δ t * rate a δ t) t := by
  have h : Continuous (rate a δ) := by
    unfold rate
    apply Continuous.div
    · unfold E N' p N
      fun_prop
    · unfold N
      fun_prop
    · intro x
      positivity
  exact (primitive h t).exp

theorem Q_continuous (hδ : 0 < δ) : Continuous (Q a δ) :=
  continuous_iff_continuousAt.mpr fun t => (Q_deriv hδ t).continuousAt

theorem ν_continuous (hδ : 0 < δ) : Continuous (ν δ) := by
  unfold ν
  apply Continuous.div continuous_const
  · unfold N
    fun_prop
  · intro t
    positivity

theorem weight_continuous (hδ : 0 < δ) : Continuous (weight a δ) := by
  have hQ := Q_continuous (a:=a) hδ
  have hν := ν_continuous hδ
  unfold weight E N' p
  fun_prop

theorem H_continuous (ha : a.regular) (hδ : 0 < δ) : Continuous (H a δ) := by
  have hi : Continuous (fun t : ℝ => ∫ s in (0:ℝ)..t, weight a δ s) :=
    continuous_iff_continuousAt.mpr fun t => (primitive (weight_continuous hδ) t).continuousAt
  have hQ := Q_continuous (a:=a) hδ
  have hu : Continuous (u a) := continuous_iff_continuousAt.mpr fun z => (u_deriv ha z).continuousAt
  unfold H
  apply (hi.comp (continuous_apply 0)).sub
  unfold N
  fun_prop

def base (a : Data) (V : Plane → Plane) (x : Plane) :=
  den a (x 0) (x 1) * V x 0 - N (x 0) * u' a (x 1) * V x 1
def gain (a : Data) (x : Plane) := E a (x 0)^2+1-E a (x 0)*u a (x 1)
def change (a : Data) (V : Plane → Plane) (δ : ℝ) (x : Plane) :=
  base a V x + ν δ (x 0) * gain a x * V x 0

variable {V : Plane → Plane}

theorem H_deriv (ha : a.regular) (hδ : 0 < δ) {γ : ℝ → Plane} {s : ℝ}
    (hγ : HasDerivAt γ (V (γ s)) s) :
    HasDerivAt (H a δ ∘ γ) (Q a δ (γ s 0) * change a V δ (γ s)) s := by
  have ht := hasDerivAt_pi.mp hγ 0
  have hz := hasDerivAt_pi.mp hγ 1
  have hI := (primitive (weight_continuous (a:=a) hδ) _).comp s ht
  have hQ := ((Q_deriv (a:=a) hδ _).mul (N_deriv _)).comp s ht
  have hu := (u_deriv ha _).comp s hz
  have he (t : ℝ) : rate a δ t * N t = (ν δ t - 1)*E a t := by
    have hn : 0 < N t^2 + δ := by positivity
    unfold rate ν
    field_simp [hn.ne']
    ring
  convert! hI.sub (hQ.mul hu) using 1
  change _ = weight a δ (γ s 0) * V (γ s) 0 -
    ((Q a δ (γ s 0) * rate a δ (γ s 0) * N (γ s 0) + Q a δ (γ s 0) * N' (γ s 0)) *
      V (γ s) 0 * u a (γ s 1) +
      Q a δ (γ s 0) * N (γ s 0) * (u' a (γ s 1) * V (γ s) 1))
  rw [mul_assoc (Q a δ _) (rate a δ _) (N _), he]
  unfold weight change base gain den E
  ring

theorem base_continuous (ha : a.regular) (hV : Continuous V) : Continuous (base a V) := by
  have hr : 0 < a.ρ := pow_pos ha.1 _
  have hu : Continuous (u a) := continuous_iff_continuousAt.mpr fun z => (u_deriv ha z).continuousAt
  have hu' : Continuous (u' a) := by
    unfold u'
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro z
      positivity
  unfold base den p N
  fun_prop

theorem gain_continuous (ha : a.regular) : Continuous (gain a) := by
  have hu : Continuous (u a) := continuous_iff_continuousAt.mpr fun z => (u_deriv ha z).continuousAt
  unfold gain E N' p
  fun_prop

theorem gain_pos (ha : a.regular) (x : Plane) : 0 < gain a x := by
  obtain ⟨h, h'⟩ := u_mem ha (x 1)
  unfold gain
  nlinarith [sq_nonneg (2*E a (x 0)-u a (x 1))]

theorem change_pos {x : Plane} (ha : a.regular) (hV : Continuous V)
    (hx : 0 < V x 0 - Degree.L a (x 0) (x 1) * V x 1) :
    ∀ᶠ q : ℝ × Plane in 𝓝 (0,x), 0 < q.1 → 0 < change a V q.1 q.2 := by
  have hb : 0 < base a V x := by
    unfold base
    rw [← den_L ha, mul_assoc, ← mul_sub]
    exact mul_pos (den_pos ha _ _) hx
  have hc : Continuous (fun q : ℝ × Plane => base a V q.2) :=
    (base_continuous ha hV).comp continuous_snd
  have hv : Continuous (fun q : ℝ × Plane => V q.2 0) := by fun_prop
  by_cases hn : N (x 0) = 0
  · have hv' : 0 < V x 0 := by
      unfold base at hb
      simp only [hn, zero_mul, sub_zero] at hb
      exact pos_of_mul_pos_right hb (den_pos ha _ _).le
    filter_upwards [(hc.tendsto (0,x)).eventually (lt_mem_nhds hb),
      (hv.tendsto (0,x)).eventually (lt_mem_nhds hv')] with q h1 h2 h3
    have hν : 0 < ν q.1 (q.2 0) := div_pos h3 (by positivity)
    exact add_pos h1 (mul_pos (mul_pos hν (gain_pos ha q.2)) h2)
  · have hN : Continuous (fun q : ℝ × Plane => N (q.2 0)) := by unfold N; fun_prop
    have hν : ContinuousAt (fun q : ℝ × Plane => ν q.1 (q.2 0)) (0,x) :=
      continuousAt_fst.div ((hN.continuousAt.pow 2).add continuousAt_fst)
        (by simpa using (pow_ne_zero 2 hn))
    have hg : ContinuousAt (fun q : ℝ × Plane => change a V q.1 q.2) (0,x) :=
      hc.continuousAt.add ((hν.mul ((gain_continuous ha).comp continuous_snd).continuousAt).mul hv.continuousAt)
    have hp : 0 < change a V 0 x := by simpa [change, ν] using hb
    exact (hg.eventually (lt_mem_nhds hp)).mono fun _ h _ => h

end Clock

/-- Positive drift after subtracting the excursion yields uniform progress on a compact set. -/
theorem horizontal_clock {a : Degree.Data} (ha : a.regular)
    {V : Plane → Plane} (hv : Continuous V) {S : Set Plane} (hS : IsCompact S)
    (hpos : ∀ x ∈ S, 0 < V x 0 - Degree.L a (x 0) (x 1) * V x 1) :
    ∃ H : Plane → ℝ, Continuous H ∧ ∃ c > 0, ∀ {γ : ℝ → Plane} {t : ℝ},
      γ t ∈ S → HasDerivAt γ (V (γ t)) t → ∃ d, c ≤ d ∧ HasDerivAt (H ∘ γ) d t := by
  have hnear : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ x ∈ S, 0 < δ → 0 < Clock.change a V δ x :=
    hS.eventually_forall_of_forall_eventually fun x hx => Clock.change_pos ha hv (hpos x hx)
  obtain ⟨δ, h, hδ⟩ := ((hnear.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))).and self_mem_nhdsWithin).exists
  let f := fun x : Plane => Clock.Q a δ (x 0) * Clock.change a V δ x
  have hcQ := Clock.Q_continuous (a:=a) hδ
  have hcν := Clock.ν_continuous hδ
  have hcb := Clock.base_continuous ha hv
  have hcg := Clock.gain_continuous ha
  have hc : Continuous f := by unfold f Clock.change; fun_prop
  have hp (x : Plane) (hx : x ∈ S) : 0 < f x :=
    mul_pos (Real.exp_pos _) (h x hx hδ)
  have hb : ∃ c > 0, ∀ x ∈ S, c ≤ f x := by
    rcases S.eq_empty_or_nonempty with he | he
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨x, hx, hm⟩ := hS.exists_isMinOn he hc.continuousOn
    exact ⟨f x, hp x hx, fun y hy => hm hy⟩
  obtain ⟨c, hc', hb⟩ := hb
  refine ⟨Clock.H a δ, Clock.H_continuous ha hδ, c, hc', ?_⟩
  intro γ t hmem hd
  exact ⟨f (γ t), hb _ hmem, Clock.H_deriv ha hδ hd⟩

end Sextic
