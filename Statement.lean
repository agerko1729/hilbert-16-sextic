module

public import Sextic

@[expose] public section

/-! A stand-alone test of the public theorem. The type below uses only
Mathlib definitions and the explicit integer count. It quantifies over
global trajectories, with isolation among all nonconstant periodic
solutions in an open neighborhood. -/
open Set
noncomputable section

theorem isolated_trajectories (n : ℕ) (hn : 58 ≤ n) :
    let b := 2*(n/58)
    ∃ V : Fin 2 → MvPolynomial (Fin 2) ℝ,
      (∀ j, (V j).totalDegree ≤ n) ∧ (V 1).totalDegree = n ∧
      ∃ γ : Fin ((b^2-1)*b^4) → ℝ → Fin 2 → ℝ,
        Function.Injective (fun i => Set.range (γ i)) ∧ ∀ i,
          (∀ t, HasDerivAt (γ i) (fun j => MvPolynomial.eval (γ i t) (V j)) t) ∧
          (∃ t, γ i t ≠ γ i 0) ∧
          (∃ T : ℝ, 0 < T ∧ ∀ t, γ i (t+T) = γ i t) ∧
          ∃ U : Set (Fin 2 → ℝ), IsOpen U ∧ Set.range (γ i) ⊆ U ∧
            ∀ z : ℝ → Fin 2 → ℝ,
              (∀ t, HasDerivAt z (fun j => MvPolynomial.eval (z t) (V j)) t) →
              (∃ t, z t ≠ z 0) →
              (∃ T : ℝ, 0 < T ∧ ∀ t, z (t+T) = z t) →
              Set.range z ⊆ U → Set.range z = Set.range (γ i) := by
  obtain ⟨V,hd,he,cut,P,C,r,hi,_,hc⟩ := Sextic.exact_shared hn
  have hex : ∀ i, Hilbert16.PeriodicOrbit V (C i) := fun i => (hc i).1.1
  unfold Hilbert16.PeriodicOrbit at hex
  choose γ hγ hne hT hC using hex
  refine ⟨V,hd,he,γ,?_,?_⟩
  · intro i j h
    exact hi ((hC i).symm.trans (h.trans (hC j)))
  intro i
  obtain ⟨U,hopen,hsub,hiso⟩ := (hc i).1.2
  refine ⟨hγ i,hne i,hT i,U,hopen,(hC i).symm ▸ hsub,?_⟩
  intro z hz hnon hper hinside
  exact (hiso _ ⟨z,hz,hnon,hper,rfl⟩ hinside).trans (hC i).symm

/-- An explicit degree at which the bound exceeds n⁴/2. -/
theorem beats_half_fourth_power :
    ((17400^4 / 2 : ℕ) : ℕ∞) < Hilbert16.hilbertNumber 17400 := by
  have h : (17400^4 / 2 : ℕ) < Sextic.countAt 17400 := by
    norm_num [Sextic.countAt, Sextic.count, Sextic.sizeAt]
  exact lt_of_lt_of_le (by exact_mod_cast h) (Sextic.hilbert_lower (by norm_num))

#print axioms isolated_trajectories
#print axioms beats_half_fourth_power
