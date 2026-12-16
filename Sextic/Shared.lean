module

public import Sextic.Conclusion

@[expose] public section

/-!
# Hyperbolic cycles on a common physical section

The physical shear multiplies the vertical section coordinate by κ>0.
It preserves travel times and conjugates the first-return function by a
linear change of coordinate. Thus the positive multipliers are unchanged.
Transversality is asserted at each intersection and on its return domain.
-/

noncomputable section

open Set Filter Hilbert16
open scoped Topology

namespace Sextic

/-- A family of distinct geometric limit cycles for one field, with a
common cut and return function. Each cycle has a unique intersection
with the downward open vertical ray, and there is a positive-time
first return tracing its entire image. The local return is hyperbolic. -/
def SharedCycles (V : Field) (N : ℕ) : Prop :=
  ∃ (cut : ℝ) (P : ℝ → ℝ) (C : Fin N → Set Plane) (r : Fin N → ℝ),
    Function.Injective C ∧ Function.Injective r ∧ ∀ i,
      LimitCycle V (C i) ∧
      C i ∩ (point '' Iio cut) = {point (r i)} ∧
      velocity V (point (r i)) 0 ≠ 0 ∧
      (∃ T z, Hit V cut (r i) (r i) T z ∧ z '' Icc 0 T = C i) ∧
      HyperbolicAt V cut P (r i) ∧ 0 < deriv P (r i) ∧ deriv P (r i) ≠ 1

namespace Shared

theorem shear_point {b : ℕ} (hb : b ≠ 0) (κ u : ℝ) :
    Degree.shear b κ (point u) = point (κ*u) := by
  ext i
  fin_cases i <;> simp [Degree.shear,point,hb]

theorem inverse_point {b : ℕ} (hb : b ≠ 0) (κ u : ℝ) :
    Degree.inverse b κ (point u) = point (u/κ) := by
  ext i
  fin_cases i <;> simp [Degree.inverse,point,hb]

variable {A : Degree.Data} {b : ℕ} {κ cut r s T : ℝ} {z : ℝ → Plane} {P : ℝ → ℝ}

theorem hit_shear (hb : b ≠ 0) (hk : 0 < κ)
    (h : Hit (Degree.approxField A b κ) cut r s T z) :
    Hit (Degree.physicalField A b κ) (κ*cut) (κ*r) (κ*s) T (Degree.shear b κ ∘ z) := by
  refine ⟨mul_lt_mul_of_pos_left h.incoming hk, mul_lt_mul_of_pos_left h.outgoing hk,
    ?_,h.positive,?_,?_,?_,?_⟩
  · rw [← shear_point hb, Degree.physical_velocity _ _ hk.ne']
    exact h.transverse
  · rw [Function.comp_apply,h.start,shear_point hb]
  · rw [Function.comp_apply,h.finish,shear_point hb]
  · intro t ht
    rw [Function.comp_apply, Degree.physical_velocity _ _ hk.ne']
    exact Degree.hasDerivAt_shear (h.ode t ht) b κ
  · intro t ht u hu he
    have hu' : u / κ < cut := (div_lt_iff₀ hk).mpr (by rwa [mul_comm])
    apply h.first t ht (u / κ) hu'
    have he' := congrArg (Degree.inverse b κ) he
    rwa [Function.comp_apply,Degree.inverse_shear _ hk.ne',inverse_point hb] at he'

def scaled (κ : ℝ) (P : ℝ → ℝ) (u : ℝ) := κ * P (u / κ)

theorem scaled_derivative {v : ℝ} (hk : κ ≠ 0) (hd : HasDerivAt P v r) :
    HasDerivAt (scaled κ P) v (κ*r) := by
  have he : κ*r/κ = r := by field_simp
  have h := (hd.comp_of_eq (κ*r) ((hasDerivAt_id' _).div_const κ) he.symm).const_mul κ
  rw [show κ * (v * (1 / κ)) = v by field_simp] at h
  exact h

theorem hyperbolic_shear (hb : b ≠ 0) (hk : 0 < κ)
    (h : HyperbolicAt (Degree.approxField A b κ) cut P r) :
    HyperbolicAt (Degree.physicalField A b κ) (κ*cut) (scaled κ P) (κ*r) ∧
      deriv (scaled κ P) (κ*r) = deriv P r := by
  obtain ⟨hfix,v,hd,hv,hret⟩ := h
  have hd' := scaled_derivative hk.ne' hd
  have he : κ*r/κ = r := by field_simp
  have ht : Tendsto (fun x => x / κ) (𝓝 (κ*r)) (𝓝 r) := by
    simpa only [id_eq,he] using (continuous_id.div_const κ).tendsto (κ*r)
  refine ⟨⟨by rw [scaled,he,hfix],v,hd',hv,?_⟩, hd'.deriv.trans hd.deriv.symm⟩
  filter_upwards [ht.eventually hret] with x hx
  obtain ⟨T,z,hz⟩ := hx
  refine ⟨T,Degree.shear b κ ∘ z,?_⟩
  simpa only [mul_div_cancel₀ _ hk.ne',scaled] using hit_shear hb hk hz

end Shared

namespace Shared

theorem of_returns {V : Field} {cut : ℝ} {P : ℝ → ℝ} {N : ℕ}
    (r : Fin N → ℝ) (hr : Function.Injective r)
    (hp : ∀ i, HyperbolicAt V cut P (r i)) (hd : ∀ i, 0 < deriv P (r i)) : SharedCycles V N := by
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
  refine ⟨cut,P,C,r,hi,hr,fun i => ⟨(hz i).limitCycle (hp i),?_,(hz i).transverse,
    ⟨T i,z i,hz i,rfl⟩,hp i,hd i,?_⟩⟩
  · ext x
    constructor
    · rintro ⟨hc,u,hu,rfl⟩
      rw [(hz i).only hu hc]
      exact mem_singleton _
    · intro hx
      rw [mem_singleton_iff] at hx
      subst x
      exact ⟨(hz i).mem, r i,(hz i).incoming,rfl⟩
  · obtain ⟨_,v,hv,hv',_⟩ := hp i
    rw [← hv.deriv,abs_of_pos (hd i)] at hv'
    exact hv'

/-- Keep the positivity data when passing from phase zeros to return ordinates. -/
theorem positive_indices {V : Field} {m K : ℕ} (F : ReturnBands V m K)
    (hz : ∀ i, HasSimpleZeros (K-1) (Ioo (phaseLeft K) (phaseRight K)) (F.jump i)) :
    ∃ r : Fin ((m-1)*(K-1)) → ℝ, Function.Injective r ∧
      ∀ j, HyperbolicAt V F.cut F.P (r j) ∧ 0 < deriv F.P (r j) := by
  classical
  choose z hinj hs using hz
  have hmem (i : Fin (m-1)) (j : Fin (K-1)) : z i j ∈ window K :=
    Ioo_subset_Icc_self (hs i j).1
  let r := fun j : Fin (m-1) × Fin (K-1) => F.y j.1 (z j.1 j.2)
  have hi : Function.Injective r := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    obtain ⟨rfl,hzz⟩ := F.separate i j _ _ (hmem i u) (hmem j v) he
    rw [hinj i hzz]
  have hp (j) : HyperbolicAt V F.cut F.P (r j) ∧ 0 < deriv F.P (r j) := by
    rcases j with ⟨i,j⟩
    have h := F.multiplier i _ (hmem i j)
    exact ⟨simple_return (F.nonzero i) (F.charts i _ (hmem i j)) h
      (F.arcs i _ (hmem i j)) (hs i j).2.1 (hs i j).2.2,h⟩
  let E : Fin (m-1) × Fin (K-1) ≃ Fin ((m-1)*(K-1)) := finProdFinEquiv
  exact ⟨r ∘ E.symm, hi.comp E.symm.injective, fun j => hp (E.symm j)⟩

end Shared

/-- Use the particular physical polynomial field obtained by the shear. -/
theorem physical_shared_of_approximation (h : ReturnApproximation) {n : ℕ} (hn : 58 ≤ n) :
    ∃ (A : Degree.Data) (κ : ℝ), 0 < κ ∧ DegreeLE (Degree.physicalField A (sizeAt n) κ) n ∧
      SharedCycles (Degree.physicalField A (sizeAt n) κ) (countAt n) := by
  let b := sizeAt n
  obtain ⟨hb,hbe⟩ := size_valid n hn
  obtain ⟨η,hη,hpersist⟩ := phase_persistence (orderAt_valid hb)
  obtain ⟨H⟩ := h b hb hbe η hη
  have hd : DegreeLE (Degree.physicalField H.data b H.κ) n := fun i =>
    (Degree.physicalField_degree hb H.data H.bounded H.κ i).trans
      ((Nat.sub_le _ _).trans (size_bounds n).1)
  refine ⟨H.data,H.κ,H.κ_pos,hd,?_⟩
  let F := H.toBands hb
  obtain ⟨r,hr,hret⟩ := Shared.positive_indices F (fun i => hpersist _ (H.error i))
  have he (i) := Shared.hyperbolic_shear (show b ≠ 0 by omega) H.κ_pos (hret i).1
  have hi : Function.Injective (fun i => H.κ * r i) :=
    fun _ _ eq => hr (mul_left_cancel₀ H.κ_pos.ne' eq)
  have hpos (i) : 0 < deriv (Shared.scaled H.κ F.P) (H.κ * r i) := by
    rw [(he i).2]
    exact (hret i).2
  simpa only [orderAt, Nat.add_sub_cancel,countAt,count,b] using
    Shared.of_returns (fun i => H.κ * r i) hi (fun i => (he i).1) hpos

theorem shared_of_approximation (h : ReturnApproximation) {n : ℕ} (hn : 58 ≤ n) :
    ∃ V : Field, DegreeLE V n ∧ SharedCycles V (countAt n) := by
  obtain ⟨A,κ,_,hd,hc⟩ := physical_shared_of_approximation h hn
  exact ⟨Degree.physicalField A (sizeAt n) κ,hd,hc⟩

end Sextic
