module

public import Sextic.CircuitSpec
public import Sextic.DegreeOrdinary
public import Sextic.DegreeBottom

@[expose] public section

/-! The variation on concatenated arcs. The ordinary arcs have variation
zero. The outer passages have opposite signs. -/
noncomputable section
open Set Filter Topology
namespace Sextic
namespace Spectrum
variable {m K : ℕ} (a : Spectrum m K) (v : Turning.Far a.u) (P : Polynomial ℝ) (h : ℝ)

lemma data_prime (t : ℝ) : deriv a.u.gReal t = Degree.gPrime (a.data v P h) t :=
  (a.u.fieldData_gPrime a.ppos ..).symm

lemma data_regular (hr : 0 < Turning.radius a.u h) (hk : 1 < K) :
    (a.data v P h).regular :=
  a.u.fieldData_regular a.ppos _ _ hr zero_lt_one _ _ _ _ hk

lemma data_zero : (a.data v P h).S.eval 0 = 0 := by
  change (Scales.correction _ _ _ _ _ _).eval 0 = _
  rw [Scales.eval_correction,zero_div,zero_mul]

def midTerm (A : Degree.Data) (K : ℕ) (t : ℝ) :=
  Real.pi/K * (Degree.gPrime A t * t^(K+1))
def endTerm (A : Degree.Data) (K : ℕ) (t : ℝ) :=
  -Real.pi/(2*K) * Passage.direction (Degree.gPrime A t) * A.S.eval t

lemma orient_actual {s t : ℝ} (hs : Oriented a.u a.W K s) (ht : a.u.gReal t = s) :
    t ≠ 0 ∧ Degree.gPrime (a.data v P h) t ≠ 0 ∧
      ∀ y ∈ uIcc t (t^K), 0 < crossDir (a.data v P h) t * (a.data v P h).W.eval y := by
  obtain ⟨ht,_,hw⟩ := hs t ht
  have hd := a.data_prime v P h t
  rw [hd] at hw
  have hn : Degree.gPrime (a.data v P h) t ≠ 0 :=
    neg_ne_zero.mp (left_ne_zero_of_mul (hw t left_mem_uIcc).ne')
  refine ⟨ht,hn,?_⟩
  intro y hy
  have hv := hw y hy
  change 0 < -Passage.direction _ * a.W.eval y
  unfold Passage.direction
  split
  next hp => exact mul_pos_of_neg_of_neg (by norm_num) (neg_of_mul_pos_right hv (by linarith))
  next hp =>
    have hx : 0 < -Degree.gPrime (a.data v P h) t := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hn)
    exact mul_pos (by norm_num) ((mul_pos_iff_of_pos_left hx).mp hv)

lemma energy_sum {s : ℝ} (hg : Turning.Geometry v h s) :
    endTerm (a.data v P h) K (v.minus.t h s) +
      ((a.u.realRoots s).map (midTerm (a.data v P h) K)).sum +
      endTerm (a.data v P h) K (v.plus.t h s) =
      Real.pi/K * (a.u.realSum K s - v.signed P h s) := by
  have ht : midTerm (a.data v P h) K = fun t => Real.pi/K * (deriv a.u.gReal t * t^(K+1)) := by
    funext t
    rw [midTerm,a.data_prime v P h]
  rw [ht,Multiset.sum_map_mul_left]
  unfold endTerm
  rw [← a.data_prime v P h,← a.data_prime v P h]
  simp only [Passage.direction,ite_eq_right (not_lt.mpr hg.left_slope.le),ite_eq_left hg.right_slope]
  unfold Turning.Far.signed Scales.realSum
  have he : (a.data v P h).S = v.S P h := rfl
  rw [he]
  ring

lemma normalize (hk : 0 < K) (i : Fin (m-1)) (θ : ℝ) :
    deriv (ordinate m (Turning.radius a.u h)) (phaseEnergy a.e i θ) *
        (Real.pi/K * (a.u.realSum K (phaseEnergy a.e i θ) - v.signed P h (phaseEnergy a.e i θ))) =
      -(Real.pi / (K:ℝ)) * a.weight i * a.corrected v P i h θ := by
  unfold corrected
  dsimp only
  have hi := (a.weight_pos i).ne'
  have hk' : (K:ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  field_simp
end Spectrum
end Sextic
