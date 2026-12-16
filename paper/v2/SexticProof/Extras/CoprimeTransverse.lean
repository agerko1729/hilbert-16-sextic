import Extras.Coprime
import Extras.ResiduePersist

/-! At a zero of a common factor, the complex derivative has rank at
most one. Hence every transverse point survives division by the gcd. -/

noncomputable section
namespace Sextic.Residue
open MvPolynomial

theorem transverse_offCommon {F G : Equation} {p : Pair} (hp : Transverse F G p) :
    OffCommon F G p := by
  refine ⟨hp.1, ?_⟩
  rintro H ⟨A,hA⟩ ⟨B,hB⟩ hH
  let h := fun q => eval (xy q) H
  let V := system A B
  let L := fderiv ℂ (system F G) p
  have hs : system F G = fun q => h q • V q := by
    funext q
    simp only [system, hA, hB, map_mul, h, V]
    rfl
  have h₁ : DifferentiableAt ℂ h p := (smooth_eval _).differentiable (by simp) _
  have h₂ : DifferentiableAt ℂ V p := (smooth_system _ _).differentiable (by simp) _
  have heq (x : Pair) : L x = (fderiv ℂ h p x) • V p := by
    have hd := (h₁.hasFDerivAt.smul h₂.hasFDerivAt).fderiv
    change fderiv ℂ (fun q => h q • V q) p = _ at hd
    rw [← hs] at hd
    change h p = 0 at hH
    simp [L, hd, hH]
  have hi : Function.Surjective L.toLinearMap := LinearMap.injective_iff_surjective.mp hp.2
  obtain ⟨x,hx⟩ := hi (1,0)
  obtain ⟨y,hy⟩ := hi (0,1)
  change L x = (1,0) at hx
  change L y = (0,1) at hy
  rw [heq] at hx hy
  have hx₁ : fderiv ℂ h p x * (V p).1 = 1 := congrArg Prod.fst hx
  have hx₂ : fderiv ℂ h p x * (V p).2 = 0 := congrArg Prod.snd hx
  have hy₂ : fderiv ℂ h p y * (V p).2 = 1 := congrArg Prod.snd hy
  rcases mul_eq_zero.mp hx₂ with h | h
  · rw [h, zero_mul] at hx₁
    exact zero_ne_one hx₁
  · rw [h, mul_zero] at hy₂
    exact zero_ne_one hy₂

end Sextic.Residue
