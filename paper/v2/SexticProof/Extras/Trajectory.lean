import Extras.Equilibria

/-!
# Trajectories and the equilibria enclosed by all of them

The statement uses only Mathlib notation and definitions. The same field,
cycles, ray and function P occur in all the conclusions. The function
is required to give genuine first returns on the entire segment and
on a neighborhood of each counted intersection.
-/
open Set Filter Topology
noncomputable section

theorem equilibria_and_trajectories (n : ℕ) (hn : 58 ≤ n) :
    let b := 2 * (n / 58)
    let Index := Fin ((b^2 - 1) * b^4)
    let Plane := Fin 2 → ℝ
    let pt := fun y : ℝ => (![0,y] : Plane)
    let inside := fun C : Set Plane =>
      {x | x ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ x)}
    ∃ V : Fin 2 → MvPolynomial (Fin 2) ℝ,
      (∀ j, (V j).totalDegree ≤ n) ∧ (V 1).totalDegree = n ∧
      ∃ (cut : ℝ) (P : ℝ → ℝ) (γ : Index → ℝ → Plane) (r : Index → ℝ),
        let C := fun i => range (γ i)
        let v := fun (x : Plane) j => MvPolynomial.eval x (V j)
        let periodic := fun z : ℝ → Plane =>
          (∀ t, HasDerivAt z (v (z t)) t) ∧
          (∃ t, z t ≠ z 0) ∧ (∃ T : ℝ, 0 < T ∧ ∀ t, z (t + T) = z t)
        let first := fun (x y T : ℝ) (z : ℝ → Plane) =>
          x < cut ∧ y < cut ∧ v (pt x) 0 ≠ 0 ∧ 0 < T ∧
          z 0 = pt x ∧ z T = pt y ∧
          (∀ t ∈ Icc 0 T, HasDerivAt z (v (z t)) t) ∧
          (∀ t ∈ Ioo 0 T, ∀ u < cut, z t ≠ pt u)
        Function.Injective C ∧ Function.Injective r ∧
        (∀ i, periodic (γ i) ∧
          (∃ U : Set Plane, IsOpen U ∧ C i ⊆ U ∧
            ∀ z, periodic z → range z ⊆ U → range z = C i) ∧
          C i ∩ (pt '' Iio cut) = {pt (r i)} ∧
          (∃ T z, first (r i) (r i) T z ∧ z '' Icc 0 T = C i) ∧
          P (r i) = r i ∧ 0 < deriv P (r i) ∧ deriv P (r i) ≠ 1 ∧
          (∀ᶠ y in 𝓝 (r i), ∃ T z, first y (P y) T z)) ∧
        (∃ x : Plane, ∀ i, x ∈ inside (C i) ∧
          connectedComponentIn (C i)ᶜ x = inside (C i)) ∧
        (∀ i j, r i < r j → C j ∪ inside (C j) ⊆ inside (C i)) ∧
        (∀ i j y, r i ≤ y → y ≤ r j →
          ContDiffAt ℝ ⊤ P y ∧ ∃ T z, first y (P y) T z) ∧
        {x : Plane | v x = 0}.encard ≤ (↑(n*(27*b-1)) : ℕ∞) ∧
        ∃ q : Fin (3*b^2-3) → Plane, Function.Injective q ∧
          (∀ j, v (q j) = 0) ∧ ∀ i j, q j ∈ inside (C i) := by
  intro b Index Plane pt inside
  obtain ⟨V, hd, he, hu, q, hq, heq, cut, P, C, r, hc, hr, horb, hcomp, hnest, hwhole, hin⟩ :=
    Sextic.proposition_8_2 hn
  have hex (i : Index) : Hilbert16.PeriodicOrbit V (C i) := (horb i).1.1
  unfold Hilbert16.PeriodicOrbit at hex
  choose γ hγ hne hper himage using hex
  refine ⟨V, hd, he, cut, P, γ, r, ?_⟩
  intro C' v periodic first
  have hC : C' = C := funext himage
  rw [hC]
  have hit {x y T : ℝ} {z : ℝ → Plane} (hz : Sextic.Hit V cut x y T z) : first x y T z :=
    ⟨hz.incoming, hz.outgoing, hz.transverse, hz.positive, hz.start, hz.finish, hz.ode, hz.first⟩
  refine ⟨hc, hr, ?_, hcomp, hnest, ?_, hu, q, hq, heq, fun i j => hin i (mem_range_self j)⟩
  · intro i
    obtain ⟨hcycle, hcut, _, ⟨T, z, hz, him⟩, hfix, hpos, hneq⟩ := horb i
    refine ⟨⟨hγ i, hne i, hper i⟩, ?_, hcut, ⟨T, z, hit hz, him⟩, hfix.1, hpos, hneq, ?_⟩
    · obtain ⟨U, ho, hsub, hiso⟩ := hcycle.2
      refine ⟨U, ho, hsub, ?_⟩
      rintro w ⟨hw, hn, hp⟩ hs
      exact hiso _ ⟨w, hw, hn, hp, rfl⟩ hs
    · filter_upwards [hfix.2.choose_spec.2.2] with y hy
      obtain ⟨t, w, hw⟩ := hy
      exact ⟨t, w, hit hw⟩
  · intro i j y hy hy'
    obtain ⟨hs, T, z, hz⟩ := hwhole i j y hy hy'
    exact ⟨hs, T, z, hit hz⟩
