module

public import Sextic.TailLeg

@[expose] public section

/-! The portions between the fixed and moving sections remain outside
both strips, with the same direction of travel as the inner passage. -/
noncomputable section
open Set Filter Topology
namespace Sextic.Tail

private lemma distances {z t b H v : ℝ} (hb : b^2 = 1) (hv : 0 ≤ v) (hh : v < H)
    (ht : t ∈ uIcc (z+b*v) (z+b*H)) : v ≤ |t-z| ∧ |t-z| ≤ H := by
  have hor : b = 1 ∨ b = -1 := by
    rcases le_total 0 b with h|h
    · left; nlinarith
    · right; nlinarith
  rcases hor with rfl|rfl
  · rw [uIcc_of_le (by linarith : z+1*v ≤ z+1*H)] at ht
    rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t-z)]
    constructor <;> linarith [ht.1,ht.2]
  · rw [uIcc_of_ge (by linarith : z+(-1)*H ≤ z+(-1)*v)] at ht
    rw [abs_of_nonpos (by linarith [ht.2] : t-z ≤ 0)]
    constructor <;> linarith [ht.1,ht.2]

private lemma away_lines {R z t v H : ℝ} (hz : z = 0 ∨ z = -2*R)
    (hR : H < R) (ht : v ≤ |t-z| ∧ |t-z| ≤ H) : v ≤ |t| ∧ v ≤ |t+2*R| := by
  have hv := ht.1.trans ht.2
  have h := abs_le.mp ht.2
  rcases hz with rfl|rfl
  · exact ⟨by simpa only [sub_zero] using ht.1, by linarith [le_abs_self (t+2*R),h.1]⟩
  exact ⟨by linarith [neg_le_abs t,h.2],by simpa only [neg_mul,sub_neg_eq_add] using ht.1⟩

theorem bands (A : Degree.Data) {z b : ℝ} (hR : 0 < A.R) (hz : z=0 ∨ z= -2*A.R)
    (hb : b^2=1) :
    ∀ᶠ H in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝 (0:ℝ), 0 < r →
      outsideBand A b r (z-b*H,z-b*r^2) ∧ outsideBand A b r (z+b*r^2,z+b*H) := by
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds hR).filter_mono nhdsWithin_le_nhds] with H hH hR'
  have hc : ContinuousAt (fun r : ℝ => r^2) 0 := continuousAt_id.pow _
  have hpos : (0:ℝ)^2 < H := by simpa using hH
  filter_upwards [hc.tendsto.eventually (gt_mem_nhds hpos)] with r hr _
  have h : 0 < b^2 * ((H-r^2)/2) := by rw [hb]; linarith
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · unfold step; convert h using 1; ring
  · intro t ht
    have ht' : t ∈ uIcc (z+(-b)*r^2) (z+(-b)*H) := by
      rw [neg_mul,neg_mul,← sub_eq_add_neg,← sub_eq_add_neg,uIcc_comm]
      exact ht
    exact away_lines hz hR' (distances (by simpa using hb) (sq_nonneg r) hr ht')
  · unfold step; convert h using 1; ring
  · intro t ht
    exact away_lines hz hR' (distances hb (sq_nonneg r) hr ht)
end Sextic.Tail
