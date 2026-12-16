module

public import Sextic.ProductScales
public import Sextic.SignScales

@[expose] public section

/-!
# The real branches taken simultaneously

Only the two scales bordering the omitted pair are unused. The remaining
`3m - 2` distinct simple real roots have the signs in the scale table.
-/

noncomputable section
open Set Filter Topology
namespace Sextic.PowerScales

variable {m K : ℕ}

def leftSlot (i : Fin (m - 1)) : Fin (3 * m) := ⟨2 * i.val + 1, by omega⟩
def rightSlot (i : Fin (m - 1)) : Fin (3 * m) := ⟨2 * (i.val + 1), by omega⟩

def slots (i : Fin (m - 1)) : Finset (Fin (3 * m)) :=
  (Finset.univ.erase (leftSlot i)).erase (rightSlot i)

theorem slots_card (i : Fin (m - 1)) : Fintype.card (slots i) + 2 = 3 * m := by
  have hne : rightSlot i ≠ leftSlot i := by
    intro h
    have := congrArg Fin.val h
    change 2 * (i.val + 1) = 2 * i.val + 1 at this
    omega
  rw [Fintype.card_coe, slots, Finset.card_erase_of_mem (by simp [hne]),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  omega

/-- The sign of the derivative at the real root in a given slot. -/
def slotSign (k : Fin (3 * m)) : ℝ :=
  if k.val < 2 * m then (if k.val % 2 = 0 then 1 else -1)
  else -((-1) ^ (k.val - 2 * m))

theorem slotSign_ne_zero (k : Fin (3 * m)) : slotSign k ≠ 0 := by
  unfold slotSign
  split_ifs <;> simp

variable (d : PowerScales m)

theorem slot_root (i : Fin (m - 1)) (k : Fin (3 * m)) (hk : k ∈ slots i) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0, centre i), 0 < z.1 →
      d.RootAt (2 * d.exponent k.val) (slotSign k) z.1 z.2 := by
  have h1 : k.val ≠ 2 * i.val + 1 := by
    intro he
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext he)
  have h2 : k.val ≠ 2 * (i.val + 1) := by
    intro he
    exact (Finset.mem_erase.mp hk).1 (Fin.ext he)
  unfold slotSign
  split_ifs with hlow heven
  · let j : Fin m := ⟨k.val / 2, by omega⟩
    have he : k.val = 2 * j.val := by dsimp [j]; omega
    rw [he]
    exact d.ell_root i j (by omega)
  · let j : Fin m := ⟨k.val / 2, by omega⟩
    have he : k.val = 2 * j.val + 1 := by dsimp [j]; omega
    rw [he]
    exact d.A_root i j (by omega)
  · let j : Fin m := ⟨k.val - 2 * m, by omega⟩
    have he : k.val = 2 * m + j.val := by dsimp [j]; omega
    rw [show d.exponent k.val = d.exponent (2 * m + j.val) from congrArg _ he]
    exact d.L_root j i

/-- The compact interval of cosine values gives uniformity even when the
phase argument ranges over all of the real line. -/
theorem all_slot_roots :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ (i : Fin (m - 1)) (k : slots i) (θ : ℝ),
      d.RootAt (2 * d.exponent k.val.val) (slotSign k.val) x (phaseEnergy (d.width x) i θ) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
  have hc : Continuous (fun z : ℝ × ℝ => (z.1, centre i + 2 * z.1 ^ d.gap i * z.2)) := by
    fun_prop
  have he : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ t ∈ Icc (-1 : ℝ) 1, 0 < x →
      d.RootAt (2 * d.exponent k.val.val) (slotSign k.val) x (centre i + 2 * x ^ d.gap i * t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have ht := hc.tendsto (0, t)
    simp only [zero_pow (d.gap_pos i).ne', mul_zero, zero_mul, add_zero] at ht
    exact ht.eventually (d.slot_root i k.val k.property)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hpos θ
  exact hx (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ hpos

theorem scales_regular {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    (∀ j, 0 < (d.scales x).L j) ∧ (∀ j, 0 < (d.scales x).p2 j) ∧
      Function.Injective (d.scales x).p2 := by
  refine ⟨fun _ => pow_pos hx _, fun _ => mul_pos (pow_pos hx _) (pow_pos hx _), ?_⟩
  apply StrictMono.injective
  intro j k hjk
  simp only [Scales.p2, scales, ← pow_add]
  exact pow_lt_pow_right_of_lt_one₀ hx h1 (add_lt_add (d.l_anti hjk) (d.a_anti hjk))

theorem widths_small :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ i, 0 < d.width x i ∧ d.width x i < 1 / 4 := by
  refine eventually_all.mpr fun i => ?_
  have hc : Continuous (fun x : ℝ => d.width x i) := continuous_id.pow _
  have h₀ : d.width 0 i < 1 / 4 := by simp [width, (d.gap_pos i).ne']
  filter_upwards [self_mem_nhdsWithin,
    (hc.continuousAt.eventually_lt continuousAt_const h₀).filter_mono nhdsWithin_le_nhds]
      with x hx hu
  exact ⟨pow_pos hx _, hu⟩

end Sextic.PowerScales
