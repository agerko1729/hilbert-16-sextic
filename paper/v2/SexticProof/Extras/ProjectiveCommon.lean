import Extras.ProjectiveChange

/-!
# Common factors on overlapping charts

A factor in one chart divides the transformed equation in another
after multiplication by a power of the denominator. This power is
nonvanishing on the overlap. Taking a gcd removes it from the test
for membership in a common component.
-/
noncomputable section
namespace Sextic.Residue.Projective
open MvPolynomial

private theorem total_bound (F : Equation) : Bidegree F F.totalDegree :=
  fun i => degreeOf_le_totalDegree F i

private theorem change_dvd {F H : Equation} {d : ℕ} (hf : Bidegree F d)
    (a b : Surface) (hd : H ∣ localPoly F d b) :
    ∃ k : ℕ, transform H H.totalDegree (change a b) ∣
      denominator (change a b)^k * localPoly F d a := by
  obtain ⟨K,hk⟩ := hd
  let T := change a b
  let D := denominator T
  refine ⟨H.totalDegree+K.totalDegree+1,D^(d+1)*transform K K.totalDegree T,?_⟩
  apply poly_ext
  intro p
  simp only [map_mul,map_pow]
  change eval (xy p) D ^ (H.totalDegree+K.totalDegree+1) * eval (xy p) (localPoly F d a) =
    eval (xy p) (transform H H.totalDegree T) *
      (eval (xy p) D ^ (d+1) * eval (xy p) (transform K K.totalDegree T))
  by_cases hn : eval (xy p) D = 0
  · simp [hn]
  rw [eval_change hf a b p hn,hk,map_mul,
    eval_transfer (total_bound H) T p hn,eval_transfer (total_bound K) T p hn]
  unfold D T
  rw [pow_add,pow_add,pow_add]
  ring

private theorem away_multiplied {p : Pair} {F G U V Q : Equation}
    (h : Residue.OffCommon F G p) (hu : eval (xy p) U ≠ 0) (hv : eval (xy p) V ≠ 0)
    (hf : Q ∣ U*F) (hg : Q ∣ V*G) : eval (xy p) Q ≠ 0 := by
  letI : GCDMonoid Equation := UniqueFactorizationMonoid.toGCDMonoid Equation
  have h₁ : Q ∣ (U*V)*F := by rw [mul_comm U V,mul_assoc]; exact dvd_mul_of_dvd_right hf V
  have h₂ : Q ∣ (U*V)*G := by rw [mul_assoc]; exact dvd_mul_of_dvd_right hg U
  have hd := (dvd_gcd h₁ h₂).trans (gcd_mul_left' (U*V) F G).dvd
  have hn := h.2 (gcd F G) (gcd_dvd_left F G) (gcd_dvd_right F G)
  obtain ⟨D,he⟩ := hd
  have he' := congrArg (eval (xy p)) he
  simp only [map_mul] at he'
  exact left_ne_zero_of_mul (he' ▸ mul_ne_zero (mul_ne_zero hu hv) hn)

theorem offCommon_iff_chart {F G : Equation} {d e : ℕ}
    (hf : Bidegree F d) (hg : Bidegree G e) {p a : Surface} (ha : Contains a p) :
    OffCommon F G d e p ↔ Residue.OffCommon (localPoly F d a) (localPoly G e a) (chart a p) := by
  refine ⟨fun h => OffCommon.in_chart hf hg h ha,?_⟩
  intro h
  refine ⟨(homogeneous_zero hf ha).mpr (congrArg Prod.fst h.1),
    (homogeneous_zero hg ha).mpr (congrArg Prod.snd h.1),?_⟩
  intro b hb H h₁ h₂
  obtain ⟨k,hk⟩ := change_dvd hf a b h₁
  obtain ⟨l,hl⟩ := change_dvd hg a b h₂
  obtain ⟨hn,he⟩ := transfer_chart ha hb
  have hp (j : ℕ) : eval (xy (chart a p)) (denominator (change a b)^j) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ hn
  have hh := away_multiplied h (hp k) (hp l) hk hl
  rw [eval_transfer (total_bound H) _ _ hn,he] at hh
  exact right_ne_zero_of_mul hh

theorem offCommon_iff_affine {F G : Equation} {d e : ℕ}
    (hf : Bidegree F d) (hg : Bidegree G e) (p : Pair) :
    OffCommon F G d e (affine p) ↔ Residue.OffCommon F G p := by
  have hc : Contains (none,none) (affine p) := by simp [Contains,affine]
  rw [offCommon_iff_chart hf hg hc,local_affine,local_affine,affine_chart]

end Sextic.Residue.Projective
