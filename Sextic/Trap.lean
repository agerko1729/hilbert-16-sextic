module

public import Sextic.Nesting.Nearest
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Passage to a central vertical section

In signed time the field points into a trapezoid along its entry face
and its sloping sides. Until the exit face is reached the solution
stays in this compact set. A scalar function with positive derivative
bounded away from zero precludes indefinite continuation in the trapezoid.
-/

noncomputable section
open Hilbert16 Set Filter Topology
namespace Sextic

def trap (σ M N : ℝ) : Set Plane :=
  {x | σ*x 0 ∈ Icc (-1) 0 ∧ |x 1| ≤ M+N*(1+σ*x 0)}

variable {σ M N : ℝ}

theorem compact_trap (hd : σ=1 ∨ σ= -1) (hN : 0 ≤ N) : IsCompact (trap σ M N) := by
  have h₀ : Continuous (fun x : Plane => σ*x 0) := continuous_const.mul (continuous_apply 0)
  have h₁ : Continuous (fun x : Plane => M+N*(1+σ*x 0)) :=
    continuous_const.add (continuous_const.mul (continuous_const.add h₀))
  have hc : IsClosed (trap σ M N) :=
    (isClosed_Icc.preimage h₀).inter (isClosed_le (continuous_apply 1).abs h₁)
  refine (isCompact_Icc (a := ![-1,-(M+N)]) (b := ![1,M+N])).of_isClosed_subset hc ?_
  rintro x ⟨⟨hL,hR⟩,hz⟩
  have hz' : |x 1| ≤ M+N := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hN hR]
  have hx' : -1 ≤ x 0 ∧ x 0 ≤ 1 := by
    rcases hd with rfl|rfl <;> constructor <;> linarith
  constructor
  · intro i
    fin_cases i
    · exact hx'.1
    · exact (abs_le.mp hz').1
  · intro i
    fin_cases i
    · exact hx'.2
    · exact (abs_le.mp hz').2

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
    apply inward (f := fun s => B s - z s 1) (hb'.sub hy') (by linarith [le_abs_self (z t 1)])
    intro he
    have hh := hv (by linarith [le_abs_self (z t 1)])
    linarith [le_abs_self (σ*v 1)]
  have hbot : ∀ᶠ s in 𝓝[>] t, 0 ≤ B s + z s 1 := by
    apply inward (f := fun s => B s + z s 1) (hb'.add hy') (by linarith [neg_le_abs (z t 1)])
    intro he
    have hh := hv (by linarith [neg_le_abs (z t 1)])
    linarith [neg_le_abs (σ*v 1)]
  apply nonempty_of_mem (f := 𝓝[>] t)
  filter_upwards [hleft,hright,htop,hbot,Ioc_mem_nhdsGT hb] with s h₁ h₂ h₃ h₄ h₅
  refine ⟨⟨⟨by linarith,h₂.le⟩,?_⟩,h₅⟩
  change |z s 1| ≤ B s
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Either the first exit to the right exists, or the entire arc remains trapped. -/
private theorem trap_until
    (hd : σ=1 ∨ σ= -1) (hN : 0 ≤ N)
    (hl : ∀ x ∈ trap σ M N, σ*x 0= -1 → 0 < velocity V x 0)
    (hs : ∀ x ∈ trap σ M N, |x 1|=M+N*(1+σ*x 0) → |velocity V x 1| < N*velocity V x 0)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (σ • velocity V (z t)) t)
    (h₀ : z 0 ∈ trap σ M N) (hneg : σ*z 0 0 < 0) :
    (∃ t ∈ Ioc 0 T, z t 0=0 ∧ |z t 1| ≤ M+N ∧ ∀ s ∈ Ioo 0 t, σ*z s 0 < 0) ∨
      ∀ t ∈ Icc 0 T, z t ∈ trap σ M N := by
  let x := fun t => σ*z t 0
  let A := Icc 0 T ∩ x ⁻¹' Ici 0
  by_cases ha : A.Nonempty
  · have hc : ContinuousOn x (Icc 0 T) := fun t ht =>
      ((hasDerivAt_pi.mp (hz t ht) 0).const_mul σ).continuousAt.continuousWithinAt
    have hk : IsCompact A := isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨t,⟨ht,ht'⟩,hmin⟩ := hk.exists_isLeast ha
    change 0 ≤ σ*z t 0 at ht'
    have hpos : 0 < t := ht.1.lt_of_ne (by rintro rfl; linarith)
    have hh : ∀ s ∈ Ico 0 t, σ*z s 0 < 0 := by
      intro s hs'
      exact lt_of_not_ge (fun he => not_le_of_gt hs'.2
        (hmin (show s ∈ A from ⟨⟨hs'.1,hs'.2.le.trans ht.2⟩,he⟩)))
    have he := trap_stays hd hN hl hs
      (fun s hs' => hz s ⟨hs'.1, hs'.2.trans ht.2⟩) h₀ hh t ⟨ht.1,le_rfl⟩
    have eq : σ*z t 0 = 0 := le_antisymm he.1.2 ht'
    have hn : σ ≠ 0 := by rcases hd with rfl|rfl <;> norm_num
    exact Or.inl ⟨t,⟨hpos,ht.2⟩,(mul_eq_zero.mp eq).resolve_left hn,by simpa [eq] using he.2,
      fun s hs' => hh s ⟨hs'.1.le,hs'.2⟩⟩
  · right
    apply trap_stays hd hN hl hs hz h₀
    intro t ht
    exact lt_of_not_ge (fun he => ha ⟨t,⟨ht.1,ht.2.le⟩,he⟩)

private theorem signed_clock (hd : σ=1 ∨ σ= -1) {H : Plane → ℝ} {c : ℝ}
    (h : ∀ {γ : ℝ → Plane} {t : ℝ}, γ t ∈ trap σ M N →
      HasDerivAt γ (velocity V (γ t)) t → ∃ d, c ≤ d ∧ HasDerivAt (H ∘ γ) d t)
    {t : ℝ} (hi : z t ∈ trap σ M N) (hz : HasDerivAt z (σ • velocity V (z t)) t) :
    ∃ d, c ≤ d ∧ HasDerivAt (fun u => σ * H (z u)) d t := by
  rcases hd with rfl|rfl
  · simpa only [one_mul,Function.comp_def] using h hi (by simpa using hz)
  · let f := fun s => z (-s)
    have hf : HasDerivAt f (velocity V (f (-t))) (-t) := by
      have hh : HasDerivAt z ((-1 : ℝ) • velocity V (z t)) (-(-t)) := by simpa using hz
      simpa [f,Function.comp_def] using hh.scomp (-t) (hasDerivAt_id' (-t)).neg
    obtain ⟨d,hc,hh⟩ := h (by simpa [f] using hi) hf
    exact ⟨d,hc,by simpa [f,Function.comp_def] using! (hh.comp t (hasDerivAt_id' t).neg).neg⟩

open Hilbert16.Continuation

/-- The sign specifies the side of the section and the direction of time. -/
theorem trap_cross
    (hd : σ=1 ∨ σ= -1) (hN : 0 ≤ N)
    (hl : ∀ x ∈ trap σ M N, σ*x 0= -1 → 0 < velocity V x 0)
    (hs : ∀ x ∈ trap σ M N, |x 1|=M+N*(1+σ*x 0) → |velocity V x 1| < N*velocity V x 0)
    (hc : ∃ H : Plane → ℝ, Continuous H ∧ ∃ c > 0, ∀ {γ : ℝ → Plane} {t : ℝ},
      γ t ∈ trap σ M N → HasDerivAt γ (velocity V (γ t)) t →
        ∃ d, c ≤ d ∧ HasDerivAt (H ∘ γ) d t)
    {x : Plane} (hx : σ*x 0= -1) (hy : |x 1| ≤ M) :
    ∃ T > 0, ∃ z : ℝ → Plane, z 0=x ∧ z T 0=0 ∧ |z T 1| ≤ M+N ∧
      (∀ t ∈ Icc 0 T, HasDerivAt z (σ • velocity V (z t)) t) ∧
      ∀ t ∈ Ioo 0 T, σ*z t 0 < 0 := by
  by_contra hn
  let W : Field := fun i => MvPolynomial.C σ * V i
  have hw (y : Plane) : velocity W y = σ • velocity V y := by
    funext i
    simp [W,velocity]
  let V' := fun _ : ℝ => W
  let q := (x,(0:ℝ))
  have hode {F : Evolution ℝ} {T : ℝ} (hf : Runs V' F q T) :
      ∀ t ∈ Icc 0 T, HasDerivAt (fun s => F (q,s)) (σ • velocity V (F (q,t))) t := by
    intro t ht
    rw [← hw]
    exact (hf.2 t ht).2.self_of_nhds
  have stay {F : Evolution ℝ} {T : ℝ} (hf : Runs V' F q T) :
      ∀ t ∈ Icc 0 T, F (q,t) ∈ trap σ M N := by
    have he : F (q,0)=x := hf.1.self_of_nhds
    have hx' : F (q,0) ∈ trap σ M N := by simpa [trap,he,hx] using hy
    have hx'' : σ*F (q,0) 0 < 0 := by rw [he,hx]; norm_num
    rcases trap_until hd hN hl hs (hode hf) hx' hx'' with ⟨t,ht,h₁,h₂,h₃⟩|he'
    · exact False.elim (hn ⟨t,ht.1,fun s => F (q,s),he,h₁,h₂,
        fun u hu => hode hf u ⟨hu.1, hu.2.trans ht.2⟩,h₃⟩)
    · exact he'
  have hk := compact_trap (M:=M) hd hN
  obtain ⟨δ,hδ,hstep⟩ := uniform_step (V:=V')
    (hk.prod (isCompact_singleton (x:=(0:ℝ)))) (fun b _ => constant_runs W b)
  have all (k : ℕ) : ∃ F, Runs V' F q ((k:ℝ)*δ) := by
    induction k with
    | zero => simpa only [Nat.cast_zero, zero_mul] using constant_runs W q
    | succ k ih =>
      obtain ⟨F,hf⟩ := ih
      have ht : 0 ≤ (k:ℝ)*δ := by positivity
      obtain ⟨G,hg⟩ := hstep (next F ((k:ℝ)*δ) q) ⟨stay hf _ ⟨ht,le_rfl⟩,rfl⟩
      simpa only [Nat.cast_succ,add_mul,one_mul] using hf.follow hg ht hδ.le
  obtain ⟨H,hH,c,hc',hder⟩ := hc
  obtain ⟨B,hB⟩ := hk.bddAbove_image ((show Continuous (fun y => σ*H y) from
    continuous_const.mul hH).continuousOn)
  obtain ⟨k,hk'⟩ := exists_nat_gt ((B-σ*H x)/(c*δ))
  let T := (k:ℝ)*δ
  have hT : 0 ≤ T := by unfold T; positivity
  obtain ⟨F,hF⟩ := all k
  let f := fun t => σ*H (F (q,t))
  have h (t : ℝ) (ht : t ∈ Icc 0 T) : ∃ d, c ≤ d ∧ HasDerivAt f d t :=
    signed_clock hd hder (stay hF t ht) (hode hF t ht)
  have hfc : ContinuousOn f (Icc 0 T) := fun t ht =>
    (h t ht).choose_spec.2.continuousAt.continuousWithinAt
  have hfd : DifferentiableOn ℝ f (interior (Icc 0 T)) := fun t ht =>
    (h t (interior_subset ht)).choose_spec.2.differentiableAt.differentiableWithinAt
  have hle (t : ℝ) (ht : t ∈ interior (Icc 0 T)) : c ≤ deriv f t := by
    obtain ⟨d,hcd,hh⟩ := h t (interior_subset ht)
    rw [hh.deriv]
    exact hcd
  have ha := (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv hfc hfd hle
    0 ⟨le_rfl,hT⟩ T ⟨hT,le_rfl⟩ hT
  have hu : f T ≤ B := hB ⟨F (q,T),stay hF T ⟨hT,le_rfl⟩,rfl⟩
  have hv : f 0 = σ*H x := congrArg (fun y => σ * H y) hF.1.self_of_nhds
  rw [hv,sub_zero] at ha
  have hh : B-σ*H x < c*T := by
    unfold T
    rw [mul_left_comm]
    exact (div_lt_iff₀ (mul_pos hc' hδ)).mp hk'
  linarith

end Sextic
