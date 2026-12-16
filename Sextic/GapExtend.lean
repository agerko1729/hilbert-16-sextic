module

public import Sextic.GapInterval
public import Sextic.GapBetween
public import Sextic.DegreeBottom
public import Sextic.DegreeOrdinaryFlow

@[expose] public section

/-!
# Filling the interval spanned by the return windows

The two endpoint returns need not be fixed. Their exit ordinates move with
the parameters, so backward half circuits are needed on a moving interval.
-/
noncomputable section
open Hilbert16 Set Filter Topology
namespace Sextic.Gap

theorem same_hit {V W : Field} (e : velocity V = velocity W)
    {c x y T : ℝ} {z : ℝ → Plane} (h : Degree.StrictHit V c x y T z) :
    Degree.StrictHit W c x y T z := by
  refine ⟨⟨h.incoming,h.outgoing,?_,h.positive,h.start,h.finish,?_,h.first⟩,?_,h.clearance⟩
  · rw [← e]; exact h.transverse
  · rw [← e]; exact h.ode
  · rw [← e]; exact h.finalTransverse

variable {A : Degree.Data} {ret : Transition} {l r f g : ℝ}

private theorem endpoint (ha : A.regular) (hl : LocalReturn A ret l f) :
    ∃ L : Pair → ℝ, ContinuousAt L (0,0) ∧ L (0,0) = l ∧
      ∀ᶠ q : Pair in 𝓝 (0,0), 0 < q.1 →
        ∃ T z, Degree.StrictHit (Degree.ordinaryField A q) (-2*A.R) l (L q) T z := by
  obtain ⟨F,hF,h⟩ := hl
  have hm : ContinuousAt (fun q : Pair => (q,l)) (0,0) :=
    continuousAt_id.prodMk continuousAt_const
  refine ⟨fun q => F (q,l),hF.1.1.self_of_nhds.1.comp_of_eq hm rfl,hF.value,?_⟩
  filter_upwards [hm.eventually h] with q h hw
  obtain ⟨_,_,hh⟩ := (h hw).2
  obtain ⟨T,z,hz⟩ := hh.cleared (Degree.perturbed_regular ha hw q.2) 2
  rw [(h hw).1] at hz
  exact ⟨T,z,same_hit (Degree.velocity_approx_zero _ 2) hz⟩

/-- Return throughout a fixed compact interval by forward and backward
travel to the upper section. -/
theorem extend (ha : A.regular) (hS : A.S.eval 0 = 0) (hlr : l ≤ r)
    (hl : LocalReturn A ret l f) (hr : LocalReturn A ret r g)
    (hh : ∀ y ∈ Icc l r, ∀ᶠ p in 𝓝 (Transition.base y), 0 < p.1.1 → 0 < p.1.2 →
      Half (Degree.ordinaryField A p.1) (-2*A.R) A.R p.2 ∧
      Half (-Degree.ordinaryField A p.1) (-2*A.R) A.R p.2) (b : ℕ) :
    ∀ᶠ q : Pair in 𝓝 (0,0), 0 < q.1 → 0 < q.2 → ∀ x ∈ Icc l r, ∃ y T z,
      Degree.StrictHit (Degree.approxField (Passage.perturbed A q.1 q.2) b 0)
        (-2*A.R) x y T z := by
  obtain ⟨L,hL,hL₀,hleft⟩ := endpoint ha hl
  obtain ⟨R,hR,hR₀,hright⟩ := endpoint ha hr
  have h₁ : ∀ᶠ q : Pair in 𝓝 (0,0), ∀ x ∈ Icc l r, 0 < q.1 → 0 < q.2 →
      Half (Degree.ordinaryField A q) (-2*A.R) A.R x :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun y hy =>
      (hh y hy).mono fun _ h hw he => (h hw he).1
  have h₂ := moving hlr hL hR hL₀ hR₀ hh
  filter_upwards [hleft,hright,h₁,h₂] with q hleft hright h₁ h₂ hw he x hx
  have hv : Signs (Degree.ordinaryField A q) (-2*A.R) :=
    cleared_signs (Degree.perturbed_regular ha hw q.2) hS
  obtain ⟨y,T,z,hz⟩ := between hv hlr (hleft hw) (hright hw)
    (fun t ht => h₁ t ht hw he) (fun t ht => (h₂ t ht hw he).2) x hx
  exact ⟨y,T,z,same_hit (Degree.velocity_approx_zero _ b).symm hz⟩

end Sextic.Gap
