import Extras.ProjectiveCommon
import Extras.AffineBound
import Extras.ResidueDegree

/-!
# A bound on distinct intersections in the product of projective lines

Every finite collection of points lies in one product chart. After
the two substitutions the bidegree bounds hold on both axes. The
affine dimension bound therefore counts points even at infinity
without a transversality hypothesis.
-/
noncomputable section
namespace Sextic.Residue.Projective
open Set

theorem finite_chart {S : Set Surface} (hs : S.Finite) :
    ∃ c : Surface, ∀ p ∈ S, Contains c p := by
  obtain ⟨u,hu⟩ := ((hs.image Prod.fst).union (hs.image Prod.snd)).exists_not_mem
  refine ⟨(u,u),fun p hp => ⟨?_,?_⟩⟩
  · exact fun he => hu (Or.inl ⟨p,hp,he⟩)
  · exact fun he => hu (Or.inr ⟨p,hp,he⟩)

theorem offCommon_bound {F G : Equation} {d e : ℕ}
    (hf : Bidegree F d) (hg : Bidegree G e) :
    {p | OffCommon F G d e p}.encard ≤ (2*d*e : ℕ) := by
  let n := 2*d*e
  by_contra! hh
  have ht : (↑(n+1) : ℕ∞) ≤ {p | OffCommon F G d e p}.encard := by
    rw [Nat.cast_add,Nat.cast_one,ENat.add_one_le_iff (by simp)]
    exact hh
  obtain ⟨S,hsub,he⟩ := exists_subset_encard_eq ht
  obtain ⟨c,hc⟩ := finite_chart (finite_of_encard_eq_coe he)
  have hm : MapsTo (chart c) S
      {p | Residue.OffCommon (localPoly F d c) (localPoly G e c) p} :=
    fun p hp => OffCommon.in_chart hf hg (hsub hp) (hc p hp)
  have hi : InjOn (chart c) S := (chart_inj c).mono hc
  have hb := (encard_le_encard_of_injOn hm hi).trans
    (Residue.offCommon_bound (transform_degree hf (frames c)) (transform_degree hg (frames c)))
  rw [he] at hb
  have : n+1 ≤ n := Nat.cast_le.mp hb
  omega

/-- The comparison for the energy equation and the sum of the two
moving terms, after bihomogenization to their stated bidegrees. -/
theorem two_equations {m : ℕ} (u : Scales m) (K : ℕ)
    (hm : 0 < m) (hl : ∀ i, u.L i ≠ 0) :
    {p | OffCommon (energy u) (moving u K) (3*m) (K+5*m) p}.encard ≤
      (6*m*(K+5*m) : ℕ) := by
  rw [show 6*m = 2*(3*m) by ring]
  exact offCommon_bound (energy_degree u hm hl) (moving_degree u K hm hl)

end Sextic.Residue.Projective
