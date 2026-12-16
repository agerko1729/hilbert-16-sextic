module

public import Sextic.Exact
public import Sextic.Nested

@[expose] public section

/-!
# One polynomial field with nested cycles and a full interval of first returns

A strict first return on the entire compact segment of the auxiliary
section persists under the same parameter choice that gives the root
count. The positive shear rescales the ordinates and conjugates the
first-return functions. All assertions below use the same cycles,
ray, and function in the physical plane.
-/

open Set Filter Topology Hilbert16
noncomputable section
namespace Sextic

/-- The ordinary approximation, together with an interval of strict
returns covering all of the phase ordinates at positive width. -/
structure WholeApproximation (b : ℕ) (η : ℝ) where
  H : RationalApproximation b η
  l : ℝ
  r : ℝ
  in_range : ∀ i θ, θ ∈ window (orderAt b) → phaseOrdinate H.data.R H.e i θ ∈ Icc l r
  travel : ∀ x ∈ Icc l r, ∃ y T z,
    Degree.StrictHit (Degree.approxField H.data b 0) (-2 * H.data.R) x y T z

/-- The unique bounded complementary components are strictly nested.
The common return map is smooth and witnessed by positive-time first
returns at every ordinate between any two counted intersections. -/
def NestedCycles (V : Field) (N : ℕ) : Prop :=
  ∃ (cut : ℝ) (P : ℝ → ℝ) (C : Fin N → Set Plane) (r : Fin N → ℝ),
    Function.Injective C ∧ Function.Injective r ∧
    (∀ i,
      LimitCycle V (C i) ∧
      C i ∩ (point '' Iio cut) = {point (r i)} ∧
      velocity V (point (r i)) 0 ≠ 0 ∧
      (∃ T z, Hit V cut (r i) (r i) T z ∧ z '' Icc 0 T = C i) ∧
      HyperbolicAt V cut P (r i) ∧ 0 < deriv P (r i) ∧ deriv P (r i) ≠ 1) ∧
    (∃ x : Plane, ∀ i, x ∈ interiorOf (C i) ∧ connectedComponentIn (C i)ᶜ x = interiorOf (C i)) ∧
    (∀ i j, r i < r j → C j ∪ interiorOf (C j) ⊆ interiorOf (C i)) ∧
    (∀ i j x, r i ≤ x → x ≤ r j → ContDiffAt ℝ ⊤ P x ∧ ∃ T z, Hit V cut x (P x) T z)

theorem NestedCycles.shared {V : Field} {N : ℕ} (h : NestedCycles V N) : SharedCycles V N := by
  obtain ⟨cut,P,C,r,hi,hj,hc,_⟩ := h
  exact ⟨cut,P,C,r,hi,hj,hc⟩

namespace WholeApproximation

variable {b : ℕ} {η : ℝ} (W : WholeApproximation b η)

/-- Compactness gives one width-preserving coefficient perturbation
range valid over the whole section segment. -/
theorem persists {V : ℝ → Field} (hV : V 0 = Degree.approxField W.H.data b 0)
    (hflow : ∀ q, ∃ F, Continuation.Runs V F q 0) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc W.l W.r,
      ∃ T z, Degree.StrictHit (V κ) (-2 * W.H.data.R) x
        (Degree.returnMap (V κ) (-2 * W.H.data.R) x) T z := by
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hx
  obtain ⟨y,T,z,hz⟩ := W.travel x hx
  rw [←hV] at hz
  exact (hz.stable hflow).2

private theorem indices {V : Field} {m K : ℕ} (F : ReturnBands V m K) {S : Set ℝ}
    (hrange : ∀ i θ, θ ∈ window K → F.y i θ ∈ S)
    (hz : ∀ i, HasSimpleZeros (K-1) (Ioo (phaseLeft K) (phaseRight K)) (F.jump i)) :
    ∃ r : Fin ((m-1)*(K-1)) → ℝ, Function.Injective r ∧
      ∀ j, HyperbolicAt V F.cut F.P (r j) ∧ 0 < deriv F.P (r j) ∧ r j ∈ S := by
  classical
  choose z hinj hs using hz
  have hmem (i : Fin (m-1)) (j : Fin (K-1)) : z i j ∈ window K :=
    Ioo_subset_Icc_self (hs i j).1
  let r := fun j : Fin (m-1) × Fin (K-1) => F.y j.1 (z j.1 j.2)
  have hi : Function.Injective r := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    obtain ⟨rfl,hzz⟩ := F.separate i j _ _ (hmem i u) (hmem j v) he
    rw [hinj i hzz]
  have hp (j) : HyperbolicAt V F.cut F.P (r j) ∧ 0 < deriv F.P (r j) ∧ r j ∈ S := by
    rcases j with ⟨i,j⟩
    have h := F.multiplier i _ (hmem i j)
    exact ⟨simple_return (F.nonzero i) (F.charts i _ (hmem i j)) h
      (F.arcs i _ (hmem i j)) (hs i j).2.1 (hs i j).2.2,h,hrange i _ (hmem i j)⟩
  let E : Fin (m-1) × Fin (K-1) ≃ Fin ((m-1)*(K-1)) := finProdFinEquiv
  exact ⟨r ∘ E.symm, hi.comp E.symm.injective, fun j => hp (E.symm j)⟩

private theorem of_returns {V : Field} {cut : ℝ} {P : ℝ → ℝ} {N : ℕ}
    (r : Fin N → ℝ) (hr : Function.Injective r)
    (hp : ∀ i, HyperbolicAt V cut P (r i)) (hd : ∀ i, 0 < deriv P (r i))
    (hwhole : ∀ i j x, r i ≤ x → x ≤ r j →
      ContDiffAt ℝ ⊤ P x ∧ ∃ T z, Hit V cut x (P x) T z) : NestedCycles V N := by
  classical
  have hits (i : Fin N) : ∃ T z, Hit V cut (r i) (r i) T z := by
    have h := (hp i).2.choose_spec.2.2.self_of_nhds
    rwa [(hp i).1] at h
  choose T z hz using hits
  let C := fun i => z i '' Icc 0 (T i)
  have hi : Function.Injective C := by
    intro i j he
    apply hr
    have hm : point (r i) ∈ C i := (hz i).mem
    rw [he] at hm
    exact (hz j).only (hz i).incoming hm
  have hcut (i) : C i ∩ (point '' Iio cut) = {point (r i)} := by
    ext x
    constructor
    · rintro ⟨hc,u,hu,rfl⟩
      rw [(hz i).only hu hc]
      exact mem_singleton _
    · intro hx
      rw [mem_singleton_iff] at hx
      subst x
      exact ⟨(hz i).mem, r i,(hz i).incoming,rfl⟩
  obtain ⟨hcomp,hnest⟩ := nesting hi (fun i => (hz i).orbit) hcut (fun i => (hz i).transverse)
  refine ⟨cut,P,C,r,hi,hr,?_,hcomp,hnest,hwhole⟩
  intro i
  refine ⟨(hz i).limitCycle (hp i),hcut i,(hz i).transverse,
    ⟨T i,z i,hz i,rfl⟩,hp i,hd i,?_⟩
  obtain ⟨_,v,hv,hv',_⟩ := hp i
  rw [← hv.deriv,abs_of_pos (hd i)] at hv'
  exact hv'

theorem bands (hb : 2 ≤ b) {V : ℝ → Field}
    (hV : V 0 = Degree.approxField W.H.data b 0)
    (hflow : ∀ q, ∃ F, Continuation.Runs V F q 0) :
    ∃ κ > 0, ∃ B : ReturnBands (V κ) (b ^ 2) (orderAt b),
      B.close η ∧
      (∀ i θ, θ ∈ window (orderAt b) → B.y i θ ∈ Icc W.l W.r) ∧
      (∀ x ∈ Icc W.l W.r, ContDiffAt ℝ ⊤ B.P x ∧ ∃ T z, Hit (V κ) B.cut x (B.P x) T z) := by
  obtain ⟨κ,he,htrav,hκ⟩ :=
    ((W.H.works_all hV hflow).and ((W.persists hV hflow).and self_mem_nhdsWithin)).exists
  let H := W.H
  let B : ReturnBands (V κ) (b ^ 2) (orderAt b) :=
    ⟨-2 * H.data.R, Degree.returnMap (V κ) (-2 * H.data.R), phaseOrdinate H.data.R H.e,
      H.factor, H.factor_ne,
      fun i θ _ => (phaseOrdinate_contDiffAt (H.e_small i) H.R_large θ).differentiableAt (by simp),
      fun _ _ _ _ hx hy heq => phaseOrdinate_inj (orderAt_valid hb) H.e_small H.R_large hx hy heq,
      fun i θ hθ => (he i θ hθ).1, fun i θ hθ => (he i θ hθ).2.1⟩
  refine ⟨κ,hκ,B,fun i θ hθ => (he i θ hθ).2.2,W.in_range,fun x hx => ?_⟩
  obtain ⟨T,z,hz⟩ := htrav x hx
  have hl : ContDiffAt ℝ ⊤ (fun y : ℝ => (κ,y)) x := contDiffAt_const.prodMk contDiffAt_id
  exact ⟨(hz.stable hflow).1.comp x hl,T,z,hz.toHit⟩

end WholeApproximation

theorem exact_nested_of_whole
    (h : ∀ {b : ℕ}, 2 ≤ b → Even b → ∀ {η : ℝ}, 0 < η → Nonempty (WholeApproximation b η))
    {n : ℕ} (hn : 58 ≤ n) :
    ∃ V : Field, DegreeLE V n ∧ (V 1).totalDegree = n ∧ NestedCycles V (countAt n) := by
  let b := sizeAt n
  obtain ⟨hb,hbe⟩ := size_valid n hn
  obtain ⟨η,hη,hpersist⟩ := phase_persistence (orderAt_valid hb)
  obtain ⟨W⟩ := h hb hbe hη
  let A := W.H.data
  obtain ⟨κ,hκ,B,hB,hrange,hwhole⟩ :=
    W.bands hb (Degree.exactPullback_zero A b n) (Degree.exact_local A b n)
  obtain ⟨hd,heq⟩ := Degree.exactPhysical_degree hb W.H.bounded (size_bounds n).1 hκ.ne'
  refine ⟨Degree.exactPhysical A b n κ,hd,heq,?_⟩
  obtain ⟨r,hr,hret⟩ := WholeApproximation.indices B hrange (fun i => hpersist _ (hB i))
  have he (i) := Degree.exact_hyperbolic (show b ≠ 0 by omega) hκ (hret i).1
  have hi : Function.Injective (fun i => κ * r i) := fun _ _ eq => hr (mul_left_cancel₀ hκ.ne' eq)
  have hpos (i) : 0 < deriv (Shared.scaled κ B.P) (κ*r i) := by
    rw [(he i).2]
    exact (hret i).2.1
  have hseg (i j) (x : ℝ) (hx : κ*r i ≤ x) (hy : x ≤ κ*r j) :
      ContDiffAt ℝ ⊤ (Shared.scaled κ B.P) x ∧
        ∃ T z, Hit (Degree.exactPhysical A b n κ) (κ*B.cut) x (Shared.scaled κ B.P x) T z := by
    have hl : r i ≤ x / κ := (le_div_iff₀ hκ).mpr (by rwa [mul_comm])
    have hu : x / κ ≤ r j := (div_le_iff₀ hκ).mpr (by rwa [mul_comm])
    obtain ⟨hs,T,z,hz⟩ := hwhole (x/κ) ⟨(hret i).2.2.1.trans hl,hu.trans (hret j).2.2.2⟩
    have hc : ContDiffAt ℝ ⊤ (fun u : ℝ => u/κ) x := contDiffAt_id.div_const κ
    refine ⟨contDiffAt_const.mul (hs.comp x hc),T,Degree.shear b κ ∘ z,?_⟩
    simpa only [mul_div_cancel₀ _ hκ.ne',Shared.scaled] using
      Degree.exact_hit (show b ≠ 0 by omega) hκ hz
  simpa only [countAt,count,orderAt,Nat.add_sub_cancel,b] using
    WholeApproximation.of_returns (fun i => κ * r i) hi (fun i => (he i).1) hpos hseg

end Sextic
