module

public import Sextic.CircuitCalculation
public import Sextic.PassageReady

@[expose] public section

/-! The whole circuit of the specified rational field. -/
noncomputable section
namespace Sextic

theorem circuit_return : CircuitReturn := by
  intro m K a v P h hR hK ho i θ hw hgeo
  let s := phaseEnergy a.e i θ
  let A := a.data v P h
  let L := v.minus.t h s
  let R := v.plus.t h s
  have hs : 0 < s := (phaseEnergy_bounds (a.small i) θ).1
  have hd := a.data_prime v P h
  have hg := Scales.gReal_smooth a.ppos
  have hA : A.regular := a.data_regular v P h ((Nat.cast_nonneg m).trans_lt hR) (by omega)
  have hk : (K:ℝ) = A.K := rfl
  have hord : OrdinaryReady a.u.gReal A s := by
    intro i j X Y hx hy h
    exact Degree.ReferenceLeg.journey hA hg hd hx hy h
  have hmid : ∀ t, a.u.gReal t = s → CrossReady a.u.gReal A s t 0 (Spectrum.midTerm A K t) := by
    intro t ht
    obtain ⟨ht,hq,hW⟩ := a.orient_actual v P h (a.oriented i θ hw) ht
    exact Passage.central_ready hA hk hg hd ht hq ho hW
  have hleft : CrossReady a.u.gReal A s L (-2*A.R) (Spectrum.endTerm A K L) := by
    have ht : L ≠ 0 := (lt_trans hgeo.left (by norm_num : (-1:ℝ) < 0)).ne
    have hn : Degree.gPrime A L ≠ 0 := (hd L) ▸ hgeo.left_slope.ne
    exact Passage.outer_ready hA hk hg hd ht hn
  have hright : CrossReady a.u.gReal A s R (-2*A.R) (Spectrum.endTerm A K R) := by
    have ht : R ≠ 0 := (lt_trans zero_lt_one hgeo.right).ne'
    have hn : Degree.gPrime A R ≠ 0 := (hd R) ▸ hgeo.right_slope.ne'
    exact Passage.outer_ready hA hk hg hd ht hn
  have H := reference_circuit (A:=A) a v hR rfl hd hgeo hw rfl hord hleft hright hmid
  have hsum : Journey A s (Real.pi/K * (a.u.realSum K s - v.signed P h s))
      (bottom m A.R) (bottom m A.R) := by
    rw [← a.energy_sum v P h hgeo]
    exact H
  rw [← a.normalize v P h (by omega) i θ]
  exact Degree.bottom_return hA (a.data_zero v P h) hR hs hsum

end Sextic
