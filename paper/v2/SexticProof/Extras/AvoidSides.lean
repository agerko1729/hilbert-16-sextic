import Sextic.GapSides
import Extras.AvoidOrdinary
import Extras.AvoidTurn

/-!
# The two journeys outside the central passage

Use the geometry and sections of `Sextic.GapSides`, keeping the
exclusion of the rectangle on the ordinary arcs and both turns.
-/
noncomputable section
open Hilbert16 Set Filter Topology
namespace Sextic.Avoid
open Gap (gate section_gate)

theorem outer_legs {m K : ℕ} (a : Spectrum m K) (v : Turning.Far a.u) (P : Polynomial ℝ)
    {h s : ℝ} (hR : (m:ℝ) < Turning.radius a.u h) (hK : 3 ≤ K) (hs : 0 < s)
    (hbig : 1 < Turning.radius a.u h)
    (hbound : ∀ t, |t| ≤ 1 → 2*|s-a.u.gReal t| < Turning.radius a.u h)
    (hg : Turning.Geometry v h s) (hclear : ∀ t, 1 ≤ |t| → a.u.gReal t ≠ s) :
    let A := a.data v P h
    (∃ f, Journey A s f (bottom m A.R) (gate a.u.gReal A.R (-1))) ∧
    (∃ f, Journey A s f (gate a.u.gReal A.R 1) (bottom m A.R)) := by
  let A := a.data v P h
  change (m:ℝ) < A.R at hR
  have hpos : 0 < A.R := (Nat.cast_nonneg m).trans_lt hR
  have hA : A.regular := a.data_regular v P h hpos (by omega)
  have hd : ∀ t, deriv a.u.gReal t = Degree.gPrime A t := a.data_prime v P h
  have hsmooth := Scales.gReal_smooth a.ppos
  have hder (t : ℝ) : HasDerivAt a.u.gReal (Degree.gPrime A t) t := by
    rw [← hd]
    exact (hsmooth.differentiable (by simp) t).hasDerivAt
  have hord {i j : Fin 2} {X Y : ℝ → Plane}
      (hx : Degree.Section a.u.gReal A s i X) (hy : Degree.Section a.u.gReal A s j Y)
      (hr : Degree.ReferenceLeg A (-2*A.R) (X s) (Y s)) : Journey A s 0 X Y :=
    ordinary hA hsmooth hd hbig hbound hx hy hr
  have hk : (K : ℝ) = A.K := rfl
  have hlow (x y : Plane) (hx : Degree.energy a.u.gReal A.R x = s) (hx' : x 1 ≠ -2*A.R)
      (hy : Degree.energy a.u.gReal A.R y = s) (hy' : y 1 ≠ -2*A.R) :
      ∀ t ∈ Icc (x 0) (y 0), a.u.gReal t < A.R+s := by
    have hi := hg.sublevel (Degree.energy_sublevel hpos hx hx')
    have hj := hg.sublevel (Degree.energy_sublevel hpos hy hy')
    exact fun t ht => hg.inside t ⟨hi.1.trans_le ht.1, ht.2.trans_lt hj.2⟩
  have hbot := Degree.section_bottom (Scales.gReal_zero a.ppos) hR hs
  have hb₁ : bottom m A.R s 1 < -2 * A.R := ordinate_below hR hs
  have hb₀ : bottom m A.R s 0 = 0 := rfl
  constructor
  · have hfar : 1 < |v.minus.t h s| := by linarith [hg.left, neg_le_abs (v.minus.t h s)]
    have hdir : crossDir A (v.minus.t h s) = 1 := by
      simp [crossDir, Passage.direction, ← hd, not_lt_of_ge hg.left_slope.le]
    obtain ⟨L,X,hL,hX,hl₀,hx₀,hl₁,hx₁,hleft⟩ := turn hA hk hfar hsmooth hpos hd hg.left_slope.ne
      hg.left_eq (Iio_mem_nhds hg.left)
    rw [hdir, one_mul] at hl₁ hx₁
    change L s 0 < -1 at hl₀
    change X s 0 < -1 at hx₀
    have hbegin : Journey A s 0 (bottom m A.R) L := by
      apply hord hbot hL
      apply Degree.lower_leg hpos hder (by linarith) hbot.label.self_of_nhds hb₁
        hL.label.self_of_nhds (by linarith) _ (Or.inl hb₀.le)
      exact hlow _ _ hL.label.self_of_nhds (by linarith) hbot.label.self_of_nhds hb₁.ne
    have h₁ : a.u.gReal (-1) < A.R+s := hg.inside _ ⟨hg.left,by linarith [hg.right]⟩
    have hG := section_gate hpos h₁
    have hG' : -2*A.R < gate a.u.gReal A.R (-1) s 1 := Degree.graphHeight_upper hpos h₁
    have hend : Journey A s 0 X (gate a.u.gReal A.R (-1)) := by
      apply hord hX hG
      apply Degree.upper_leg hpos hder hx₀ hX.label.self_of_nhds (by linarith)
        hG.label.self_of_nhds hG'
      · exact hlow _ _ hX.label.self_of_nhds (by linarith) hG.label.self_of_nhds hG'.ne'
      · intro t ht
        have ht' : t ≤ -1 := ht.2
        exact hclear t (by linarith [neg_le_abs t])
    exact ⟨_, (hbegin.join hleft hL.smooth.continuousAt hL.one_away).join
      hend hX.smooth.continuousAt hX.one_away⟩
  · have hfar : 1 < |v.plus.t h s| := hg.right.trans_le (le_abs_self _)
    have hdir : crossDir A (v.plus.t h s) = -1 := by
      simp [crossDir, Passage.direction, ← hd, hg.right_slope]
    obtain ⟨Y,Z,hY,hZ,hy₀,hz₀,hy₁,hz₁,hright⟩ := turn hA hk hfar hsmooth hpos hd hg.right_slope.ne'
      hg.right_eq (Ioi_mem_nhds hg.right)
    rw [hdir, neg_one_mul] at hy₁ hz₁
    change 1 < Y s 0 at hy₀
    change 1 < Z s 0 at hz₀
    have h₁ : a.u.gReal 1 < A.R+s := hg.inside _ ⟨by linarith [hg.left], hg.right⟩
    have hG := section_gate hpos h₁
    have hG' : -2*A.R < gate a.u.gReal A.R 1 s 1 := Degree.graphHeight_upper hpos h₁
    have hbegin : Journey A s 0 (gate a.u.gReal A.R 1) Y := by
      apply hord hG hY
      apply Degree.upper_leg hpos hder hy₀ hG.label.self_of_nhds hG'
        hY.label.self_of_nhds (by linarith)
      · exact hlow _ _ hG.label.self_of_nhds hG'.ne' hY.label.self_of_nhds (by linarith)
      · intro t ht
        have ht' : 1 ≤ t := ht.1
        exact hclear t (ht'.trans (le_abs_self t))
    have hend : Journey A s 0 Z (bottom m A.R) := by
      apply hord hZ hbot
      apply Degree.lower_leg hpos hder (by linarith) hZ.label.self_of_nhds (by linarith)
        hbot.label.self_of_nhds hb₁ _ (Or.inr hb₀.ge)
      exact hlow _ _ hbot.label.self_of_nhds hb₁.ne hZ.label.self_of_nhds (by linarith)
    exact ⟨_, (hbegin.join hright hY.smooth.continuousAt hY.one_away).join
      hend hZ.smooth.continuousAt hZ.one_away⟩

end Sextic.Avoid
