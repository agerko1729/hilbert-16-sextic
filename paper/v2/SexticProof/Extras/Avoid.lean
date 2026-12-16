import Sextic.GapExtend
import Sextic.GapHull
import Extras.AvoidHalves
import Extras.AvoidSides

/-!
# Exclusion of the equilibrium rectangle on the selected returns

The local return fixes the terminal ordinate. The two half-circuits,
one through the initial ordinate and one through the moving terminal
ordinate, meet at the same upper crossing. Compactness gives a single
parameter neighbourhood for every selected window.
-/
noncomputable section
open Hilbert16 Set Filter Topology
namespace Sextic.Avoid

private theorem near {A : Degree.Data} {ret : Transition} {r f : ℝ}
    (ha : A.regular) (hS : A.S.eval 0 = 0) (hc : LocalReturn A ret r f)
    (hh : ∀ᶠ p in 𝓝 (Transition.base r), 0 < p.1.1 → 0 < p.1.2 →
      Halves (Degree.ordinaryField A p.1) A.R p.2) (b : ℕ) :
    ∀ᶠ p in 𝓝 (Transition.base r), 0 < p.1.1 → 0 < p.1.2 → ∃ y T z,
      Degree.StrictHit (Degree.approxField (Passage.perturbed A p.1.1 p.1.2) b 0)
        (-2*A.R) p.2 y T z ∧ ∀ t ∈ Icc 0 T, z t ∉ box A.R := by
  obtain ⟨F,hF,h⟩ := hc
  have hmove : Tendsto (Transition.advance F) (𝓝 (Transition.base r)) (𝓝 (Transition.base r)) := by
    have ht := (continuousAt_fst.prodMk hF.1.1.self_of_nhds.1).tendsto
    rw [hF.value] at ht
    exact ht
  filter_upwards [h,hh,hmove.eventually hh] with p h hi hf hw he
  obtain ⟨heq,_,_,hc⟩ := h hw
  have ha' := Degree.perturbed_regular ha hw p.1.2
  obtain ⟨T,z,hz⟩ := hc.cleared ha' b
  rw [heq] at hz
  have hv := Gap.cleared_signs ha' hS
  have eql := Degree.velocity_approx_zero (Passage.perturbed A p.1.1 p.1.2) b
  obtain ⟨u,hu,hl⟩ := (hi hw he).1
  obtain ⟨v,hv',hr⟩ := (hf hw he).2
  obtain ⟨S,w,hs,hbox⟩ := Run.matching (Gap.same_hit eql hz) hv hu hv' hl hr
  exact ⟨F p,S,w,Gap.same_hit eql.symm hs,hbox⟩

/-- The size and geometry hypotheses are those used in `whole_approximation`. -/
theorem selected {m K : ℕ} (a : Spectrum m K) (v : Turning.Far a.u) (P : Polynomial ℝ)
    {h M N : ℝ} (hm : 2 ≤ m) (hK : 3 ≤ K) (ho : Odd K)
    (hR : (m:ℝ) < Turning.radius a.u h)
    (hg : ∀ s ∈ Icc 0 (m:ℝ), Turning.Geometry v h s)
    (hM : 0 < M) (hN : 0 < N) (hsize : M+N < Turning.radius a.u h)
    (hgate : ∀ t : ℝ, |t| ≤ 1 → ∀ s ∈ Ioc 0 (m:ℝ), 2*|s-a.u.gReal t| < M)
    (hder : ∀ t : ℝ, |t| ≤ 1 → |deriv a.u.gReal t| < N/2) (b : ℕ) :
    let R := Turning.radius a.u h
    let A := a.data v P h
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), 0 < p.1 → 0 < p.2 →
      ∀ i θ, θ ∈ window K → ∃ y T z,
        Degree.StrictHit (Degree.approxField (Passage.perturbed A p.1 p.2) b 0)
          (-2*R) (phaseOrdinate R a.e i θ) y T z ∧ ∀ t ∈ Icc 0 T, z t ∉ box R := by
  let R := Turning.radius a.u h
  let A := a.data v P h
  have hbig : 1 < R := lt_trans (by exact_mod_cast (show 1 < m by omega)) hR
  have hr : A.regular := a.data_regular v P h ((Nat.cast_nonneg m).trans_lt hR) (by omega)
  obtain ⟨l,r,_,_,_,hwin,hhull⟩ := Gap.hull a v hm hK hR hg
  have hsides (x : ℝ) (hx : x ∈ Icc l r) :
      ∀ᶠ p in 𝓝 (Transition.base x), 0 < p.1.1 → 0 < p.1.2 →
        Halves (Degree.ordinaryField A p.1) A.R p.2 := by
    obtain ⟨s,hs,rfl,hclear⟩ := hhull x hx
    have hgeo := hg s ⟨hs.1.le,hs.2⟩
    have hbound (t : ℝ) (ht : |t| ≤ 1) : 2*|s-a.u.gReal t| < R :=
      (hgate t ht s hs).trans ((lt_add_of_pos_right M hN).trans hsize)
    obtain ⟨⟨f₁,h₁⟩,⟨f₂,h₂⟩⟩ := outer_legs a v P hR hK hs.1 hbig hbound hgeo hclear
    have hgt (t : ℝ) (ht : |t| ≤ 1) : |Gap.gate a.u.gReal R t s 1| < M := by
      have he := abs_le.mp ht
      have hlow := hgeo.inside t ⟨hgeo.left.trans_le he.1,he.2.trans_lt hgeo.right⟩
      exact (Gap.gate_bound ((Nat.cast_nonneg m).trans_lt hR) hlow).trans_lt (hgate t ht s hs)
    have hd (t : ℝ) (ht : |t| ≤ 1) : |Degree.gPrime A t| < N/2 := by
      rw [← a.data_prime v P h]
      exact hder t ht
    exact halves hr hbig hR hs.1 hM hN hsize hd
      (hgt (-1) (by norm_num)) (hgt 1 (by norm_num)) h₁ h₂
  let Good := fun (p : ℝ × ℝ) (x : ℝ) => 0 < p.1 → 0 < p.2 → ∃ y T z,
    Degree.StrictHit (Degree.approxField (Passage.perturbed A p.1 p.2) b 0)
      (-2*R) x y T z ∧ ∀ t ∈ Icc 0 T, z t ∉ box R
  have hsel (i : Fin (m-1)) :
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), ∀ θ ∈ window K, Good p (phaseOrdinate R a.e i θ) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro θ hθ
    have hs := phaseEnergy_bounds (a.small i) θ
    have hc := circuit_return a v P hR hK ho i θ hθ (hg _ ⟨hs.1.le,hs.2.le⟩)
    have ht : Tendsto (fun p : Params => (p.1,phaseOrdinate R a.e i p.2))
        (𝓝 (Transition.base θ)) (𝓝 (Transition.base (phaseOrdinate R a.e i θ))) :=
      (continuousAt_fst.prodMk
        ((phaseOrdinate_contDiffAt (a.small i) hR θ).continuousAt.comp_of_eq continuousAt_snd rfl)).tendsto
    exact ht.eventually (near hr (a.data_zero v P h) hc (hsides _ (hwin i θ hθ)) b)
  filter_upwards [eventually_all.mpr hsel] with p hp hw he i θ hθ
  exact hp i θ hθ hw he

end Sextic.Avoid
