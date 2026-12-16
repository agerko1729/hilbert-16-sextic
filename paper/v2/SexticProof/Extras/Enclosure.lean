import Extras.Persist
import Extras.AvoidBasics
import Extras.Upper

/-!
# The same nest encloses a set of equilibria

The argument selecting return ordinates and constructing their nested
periodic images extends Sextic.Full. We carry the exclusion of the
box through the perturbation and the shear.
-/
noncomputable section
open Set Filter Topology Hilbert16
namespace Sextic

/-- All the clauses of NestedCycles with the same witnesses,
plus enclosure of the specified set by every cycle. -/
def NestAround (V : Field) (N : ℕ) (E : Set Plane) : Prop :=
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
    (∀ i j x, r i ≤ x → x ≤ r j → ContDiffAt ℝ ⊤ P x ∧ ∃ T z, Hit V cut x (P x) T z) ∧
    (∀ i, E ⊆ interiorOf (C i))

theorem NestAround.forget {V : Field} {N : ℕ} {E : Set Plane} (h : NestAround V N E) :
    NestedCycles V N := by
  obtain ⟨cut,P,C,r,hc,hr,hi,hcomp,hnest,hwhole,_⟩ := h
  exact ⟨cut,P,C,r,hc,hr,hi,hcomp,hnest,hwhole⟩

namespace Enclosure
open Degree

def ready (n : ℕ) {b : ℕ} {η : ℝ} (W : WholeApproximation b η) : Prop :=
  W.H.data.S.eval 0 = 0 ∧
  (∀ i θ, θ ∈ window (orderAt b) → ∃ y T z, StrictHit (approxField W.H.data b 0)
    (-2*W.H.data.R) (phaseOrdinate W.H.data.R W.H.e i θ) y T z ∧
      ∀ u ∈ Icc 0 T, z u ∉ Avoid.box W.H.data.R) ∧
  (∀ᶠ κ : ℝ in 𝓝 0, ∃ Z : Fin (3*b^2-3) → Plane, Function.Injective Z ∧
    ∀ i, Z i ∈ Avoid.box W.H.data.R ∧ velocity (exactPullback W.H.data b n κ) (Z i) = 0)

private theorem connected_box (R : ℝ) : IsPreconnected (Avoid.box R) := by
  have he : Avoid.box R = Icc (![-1,-2*R-1] : Plane) ![1,-2*R+1] := by
    ext x
    change (|x 0| ≤ 1 ∧ |x 1 + 2*R| ≤ 1) ↔ _
    rw [abs_le,abs_le,mem_Icc]
    constructor
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
      constructor <;> intro i <;> fin_cases i <;> dsimp <;> linarith
    · rintro ⟨a,b⟩
      have ha := a 1
      have hb := b 1
      change -2*R-1 ≤ x 1 at ha
      change x 1 ≤ -2*R+1 at hb
      exact ⟨⟨a 0,b 0⟩,by constructor <;> linarith⟩
  rw [he]
  exact (convex_Icc _ _).isPreconnected

private theorem surrounds {V : Field} {b : ℕ} (hb : b ≠ 0) {κ R : ℝ} (hk : 0 < κ)
    {C : Set Plane} {r : ℝ} (hc : PeriodicOrbit V C)
    (hcut : C ∩ (point '' Iio (κ*(-2*R))) = {point r})
    (htr : velocity V (point r) 0 ≠ 0)
    (hd : shear b κ '' Avoid.box R ⊆ Cᶜ) : shear b κ '' Avoid.box R ⊆ interiorOf C := by
  obtain ⟨hr,hr'⟩ := Nesting.hit_data hcut
  let s := -2*R-1
  have hlow : r < κ*s := by
    by_contra! he
    have hx : point (r/κ) ∈ Avoid.box R := by
      change |(0:ℝ)| ≤ 1 ∧ |r/κ+2*R| ≤ 1
      have h₁ := (le_div_iff₀ hk).mpr (show s*κ ≤ r by rwa [mul_comm])
      have h₂ := (div_lt_iff₀ hk).mpr (show r < -2*R*κ by rwa [mul_comm])
      unfold s at h₁
      exact ⟨by simp,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    exact hd ⟨_,hx,by rw [Shared.shear_point hb,mul_div_cancel₀ _ hk.ne']⟩ hr
  have hy : point (κ*s) ∈ shear b κ '' Avoid.box R := by
    refine ⟨point s,?_,Shared.shear_point hb _ _⟩
    change |(0:ℝ)| ≤ 1 ∧ |s+2*R| ≤ 1
    unfold s
    exact ⟨by simp,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have hi := ray_inside hc hcut htr hlow (mul_lt_mul_of_pos_left (by unfold s; linarith) hk)
  rw [← inside_eq hc hcut hi]
  exact ((connected_box R).image _ (shear_smooth b κ).continuous.continuousOn).subset_connectedComponentIn hy hd

variable {n b : ℕ} {η : ℝ} (W : WholeApproximation b η)

private theorem keeps (h : ready n W) :
    ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ i θ, θ ∈ window (orderAt b) →
      let V := exactPullback W.H.data b n κ
      let cut := -2*W.H.data.R
      let r := phaseOrdinate W.H.data.R W.H.e i θ
      ∃ T z, Hit V cut r (returnMap V cut r) T z ∧ ∀ u ∈ Icc 0 T, z u ∉ Avoid.box W.H.data.R := by
  apply Eventually.filter_mono nhdsWithin_le_nhds
  apply eventually_all.mpr
  intro i
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro θ hθ
  obtain ⟨y,T,z,hz,hd⟩ := h.2.1 i θ hθ
  rw [← exactPullback_zero W.H.data b n] at hz
  have hm := persist (exact_local W.H.data b n) hz (Avoid.closed_box _) hd
  let A := fun p : ℝ × ℝ => (p.1,phaseOrdinate W.H.data.R W.H.e i p.2)
  have hc : ContinuousAt A (0,θ) := continuousAt_fst.prodMk
    ((phaseOrdinate_contDiffAt (W.H.e_small i) W.H.R_large θ).continuousAt.comp_of_eq continuousAt_snd rfl)
  exact hc.eventually hm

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

private theorem of_returns {V : Field} {κ R : ℝ} (hk : 0 < κ) (hb : b ≠ 0) {E : Set Plane}
    (hE : E ⊆ shear b κ '' Avoid.box R) {cut : ℝ} (hcut' : cut = κ*(-2*R)) {P : ℝ → ℝ} {N : ℕ}
    (r : Fin N → ℝ) (hr : Function.Injective r)
    (hp : ∀ i, HyperbolicAt V cut P (r i)) (hd : ∀ i, 0 < deriv P (r i))
    (hwhole : ∀ i j x, r i ≤ x → x ≤ r j →
      ContDiffAt ℝ ⊤ P x ∧ ∃ T z, Hit V cut x (P x) T z) 
    (hits : ∀ i, ∃ T z, Hit V cut (r i) (r i) T z ∧
      ∀ u ∈ Icc 0 T, z u ∉ shear b κ '' Avoid.box R) : NestAround V N E := by
  classical
  choose T z hz ha using hits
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
  have hin (i : Fin N) : E ⊆ interiorOf (C i) := by
    have hy : shear b κ '' Avoid.box R ⊆ (C i)ᶜ := by
      rintro x hx ⟨t,ht,rfl⟩
      exact ha i t ht hx
    exact hE.trans (surrounds hb hk (hz i).orbit (hcut' ▸ hcut i) (hz i).transverse hy)
  refine ⟨cut,P,C,r,hi,hr,?_,hcomp,hnest,hwhole,hin⟩
  intro i
  refine ⟨(hz i).limitCycle (hp i),hcut i,(hz i).transverse,
    ⟨T i,z i,hz i,rfl⟩,hp i,hd i,?_⟩
  obtain ⟨_,v,hv,hv',_⟩ := hp i
  rw [← hv.deriv,abs_of_pos (hd i)] at hv'
  exact hv'

/-- The degree, equilibria, periodic images and analytic return map
all refer to one value of the shear parameter. -/
theorem choose_field (hb : 2 ≤ b) (hbn : 29*b ≤ n) (h : ready n W)
    (hpersist : ∀ g, C1CloseOn (window (orderAt b)) (phaseProfile (orderAt b)) g η →
      HasSimpleZeros (orderAt b-1) (Ioo (phaseLeft (orderAt b)) (phaseRight (orderAt b))) g) :
    ∃ κ > 0, let V := exactPhysical W.H.data b n κ
      DegreeLE V n ∧ (V 1).totalDegree = n ∧
      {x : Plane | velocity V x = 0}.encard ≤ (↑(n*(27*b-1)) : ℕ∞) ∧
      ∃ q : Fin (3*b^2-3) → Plane, Function.Injective q ∧
        (∀ i, velocity V (q i) = 0) ∧ NestAround V (count b) (range q) := by
  let A := W.H.data
  let V := exactPullback A b n
  have hflow := exact_local A b n
  have hV := exactPullback_zero A b n
  have hu := Upper.generic_upper A hb hbn W.H.bounded W.H.regular h.1
  have hlo := h.2.2.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  obtain ⟨κ,he,htrav,hkeep,hupper,⟨Z,hzinj,hZ⟩,hκ⟩ := ((W.H.works_all hV hflow).and
    ((W.persists hV hflow).and ((keeps W h).and (hu.and (hlo.and self_mem_nhdsWithin))))).exists
  have hk : 0 < κ := hκ
  obtain ⟨hd,heq⟩ := exactPhysical_degree hb W.H.bounded hbn hk.ne'
  let e := shearHomeo b hk.ne'
  let q := shear b κ ∘ Z
  have hq (i) : velocity (exactPhysical A b n κ) (q i) = 0 := by
    rw [show q i = shear b κ (Z i) from rfl,exactPhysical_velocity hk.ne',(hZ i).2]
    ext j
    fin_cases j <;> simp [push]
  have hbox : range q ⊆ shear b κ '' Avoid.box A.R := by
    rintro _ ⟨i,rfl⟩
    exact ⟨Z i,(hZ i).1,rfl⟩
  refine ⟨κ,hk,hd,heq,hupper,q,e.injective.comp hzinj,hq,?_⟩
  let H := W.H
  let B : ReturnBands (V κ) (b ^ 2) (orderAt b) :=
    ⟨-2 * H.data.R, Degree.returnMap (V κ) (-2 * H.data.R), phaseOrdinate H.data.R H.e,
      H.factor, H.factor_ne,
      fun i θ _ => (phaseOrdinate_contDiffAt (H.e_small i) H.R_large θ).differentiableAt (by simp),
      fun _ _ _ _ hx hy heq => phaseOrdinate_inj (orderAt_valid hb) H.e_small H.R_large hx hy heq,
      fun i θ hθ => (he i θ hθ).1, fun i θ hθ => (he i θ hθ).2.1⟩
  have hB : B.close η := fun i θ hθ => (he i θ hθ).2.2
  have hwhole (x) (hx : x ∈ Icc W.l W.r) :
      ContDiffAt ℝ ⊤ B.P x ∧ ∃ T z, Hit (V κ) B.cut x (B.P x) T z := by
    obtain ⟨T,z,hz⟩ := htrav x hx
    have hl : ContDiffAt ℝ ⊤ (fun y : ℝ => (κ,y)) x := contDiffAt_const.prodMk contDiffAt_id
    exact ⟨(hz.stable hflow).1.comp x hl,T,z,hz.toHit⟩
  let S := {r ∈ Icc W.l W.r | ∃ T z, Hit (V κ) B.cut r (B.P r) T z ∧
      ∀ u ∈ Icc 0 T, z u ∉ Avoid.box A.R}
  have hrange : ∀ i θ, θ ∈ window (orderAt b) → B.y i θ ∈ S :=
    fun i θ hθ => ⟨W.in_range i θ hθ,hkeep i θ hθ⟩
  obtain ⟨r,hr,hret⟩ := indices B hrange (fun i => hpersist _ (hB i))
  have he (i) := Degree.exact_hyperbolic (show b ≠ 0 by omega) hk (hret i).1
  have hi : Function.Injective (fun i => κ * r i) := fun _ _ eq => hr (mul_left_cancel₀ hk.ne' eq)
  have hpos (i) : 0 < deriv (Shared.scaled κ B.P) (κ*r i) := by
    rw [(he i).2]
    exact (hret i).2.1
  have hseg (i j) (x : ℝ) (hx : κ*r i ≤ x) (hy : x ≤ κ*r j) :
      ContDiffAt ℝ ⊤ (Shared.scaled κ B.P) x ∧
        ∃ T z, Hit (Degree.exactPhysical A b n κ) (κ*B.cut) x (Shared.scaled κ B.P x) T z := by
    have hl : r i ≤ x / κ := (le_div_iff₀ hk).mpr (by rwa [mul_comm])
    have hu : x / κ ≤ r j := (div_le_iff₀ hk).mpr (by rwa [mul_comm])
    obtain ⟨hs,T,z,hz⟩ := hwhole (x/κ) ⟨(hret i).2.2.1.1.trans hl,hu.trans (hret j).2.2.1.2⟩
    have hc : ContDiffAt ℝ ⊤ (fun u : ℝ => u/κ) x := contDiffAt_id.div_const κ
    refine ⟨contDiffAt_const.mul (hs.comp x hc),T,Degree.shear b κ ∘ z,?_⟩
    simpa only [mul_div_cancel₀ _ hk.ne',Shared.scaled] using
      Degree.exact_hit (show b ≠ 0 by omega) hk hz
  have hits (i) : ∃ T z, Hit (exactPhysical A b n κ) (κ*B.cut) (κ*r i) (κ*r i) T z ∧
      ∀ u ∈ Icc 0 T, z u ∉ shear b κ '' Avoid.box A.R := by
    obtain ⟨T,z,hz,hav⟩ := (hret i).2.2.2
    rw [(hret i).1.1] at hz
    refine ⟨T,_,exact_hit (by omega) hk hz,?_⟩
    rintro u hu ⟨t,ht,he⟩
    have hy : t = z u := e.injective he
    exact hav u hu (hy ▸ ht)
  simpa only [count,orderAt,Nat.add_sub_cancel] using
    of_returns hk (by omega) hbox (show κ*B.cut = κ*(-2*A.R) from rfl)
      (fun i => κ*r i) hi (fun i => (he i).1) hpos hseg hits

end Enclosure
end Sextic
