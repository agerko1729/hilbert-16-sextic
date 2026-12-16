module

public import Sextic.Circuit

@[expose] public section

/-!
# The two outer parts of a circuit

Between the extreme energies the branches outside the central
interval stay clear of the line of excursions. The two turns
still supply ordinary passages. This gives maps from the lower
ray to the left gate and from the right gate to the lower ray.
-/

noncomputable section
open Hilbert16 Set Filter Topology
namespace Sextic.Gap

def gate (g : ℝ → ℝ) (R t s : ℝ) : Plane := ![t,Degree.graphHeight g R s 1 t]

theorem gate_cont (g : ℝ → ℝ) (R t : ℝ) : Continuous (gate g R t) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · change Continuous (fun s => -2*R + 2*1*Real.sqrt (R*(R+s-g t)))
    fun_prop

variable {g : ℝ → ℝ} {R t s : ℝ}

theorem gate_label (hR : 0 < R) (hh : g t < R+s) :
    Degree.energy g R (gate g R t s) = s := by
  have h := Real.sq_sqrt (mul_pos hR (sub_pos.mpr hh)).le
  change g t + (-2*R + 2*1*Real.sqrt (R*(R+s-g t))) +
       (-2*R + 2*1*Real.sqrt (R*(R+s-g t)))^2 / (4*R) = s
  generalize Real.sqrt (R*(R+s-g t)) = z at h ⊢
  field_simp
  nlinarith only [h]

theorem gate_bound (hR : 0 < R) (hh : g t < R+s) :
    |gate g R t s 1| ≤ 2*|s-g t| := by
  let z := gate g R t s 1
  have hz : -2*R < z := Degree.graphHeight_upper hR hh
  have he : g t + z + z^2/(4*R) = s := gate_label hR hh
  have hmul : s-g t = z*(1+z/(4*R)) := by
    rw [← he]
    ring
  have hpos : -(1/2 : ℝ) < z/(4*R) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  change |z| ≤ 2*|s-g t|
  rw [hmul,abs_mul,abs_of_pos (show 0 < 1+z/(4*R) by linarith)]
  nlinarith [abs_nonneg z]

theorem section_gate {A : Degree.Data} (hR : 0 < A.R) (hh : g t < A.R+s) :
    Degree.Section g A s 0 (gate g A.R t) := by
  have hv : -2*A.R < gate g A.R t s 1 := Degree.graphHeight_upper hR hh
  refine ⟨?_, .of_forall fun _ => rfl, ?_, ?_, Or.inl (Or.inr hv)⟩
  · apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact contDiffAt_const
    · change ContDiffAt ℝ ⊤ (fun u => -2*A.R + 2*1*Real.sqrt (A.R*(A.R+u-g t))) s
      have h : ContDiffAt ℝ ⊤ (fun u => A.R*(A.R+u-g t)) s :=
        contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).sub contDiffAt_const)
      exact contDiffAt_const.add (contDiffAt_const.mul (h.sqrt (mul_pos hR (sub_pos.mpr hh)).ne'))
  · filter_upwards [lt_mem_nhds (show g t-A.R < s by linarith)] with u hu
    exact gate_label hR (by linarith)
  · change 1 + gate g A.R t s 1 / (2*A.R) ≠ 0
    have h : -1 < gate g A.R t s 1 / (2*A.R) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith)
    linarith

/-- The argument for the two turns of `reference_circuit` uses no
regularity or root count in the region between the gates. -/
theorem outer_legs {m K : ℕ} (a : Spectrum m K) (v : Turning.Far a.u) (P : Polynomial ℝ)
    {h s : ℝ} (hR : (m:ℝ) < Turning.radius a.u h) (hK : 3 ≤ K) (hs : 0 < s)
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
  have hord : OrdinaryReady a.u.gReal A s :=
    fun hx hy h => Degree.ReferenceLeg.journey hA hsmooth hd hx hy h
  have houter (t : ℝ) (ht : t ≠ 0) (hn : deriv a.u.gReal t ≠ 0) :
      CrossReady a.u.gReal A s t (-2 * A.R) (Spectrum.endTerm A K t) := by
    exact Passage.outer_ready hA rfl hsmooth hd ht ((hd t) ▸ hn)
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
  · have hne : v.minus.t h s ≠ 0 := by linarith [hg.left]
    have hr := houter _ hne hg.left_slope.ne
    have hdir : crossDir A (v.minus.t h s) = 1 := by
      simp [crossDir, Passage.direction, ← hd, not_lt_of_ge hg.left_slope.le]
    obtain ⟨L,X,hL,hX,hl₀,hx₀,hl₁,hx₁,hleft⟩ := hr.turn hne hsmooth hpos hd hg.left_slope.ne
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
  · have hne : v.plus.t h s ≠ 0 := by linarith [hg.right]
    have hr := houter _ hne hg.right_slope.ne'
    have hdir : crossDir A (v.plus.t h s) = -1 := by
      simp [crossDir, Passage.direction, ← hd, hg.right_slope]
    obtain ⟨Y,Z,hY,hZ,hy₀,hz₀,hy₁,hz₁,hright⟩ := hr.turn hne hsmooth hpos hd hg.right_slope.ne'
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

end Sextic.Gap
