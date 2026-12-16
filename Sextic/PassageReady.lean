module

public import Sextic.PassageCentral
public import Sextic.PassageEnergy
public import Sextic.TailBands

@[expose] public section

/-!
# Joining a strip to both of its tails

On every sufficiently short pair of fixed height gates, the rational
crossing defines an energy-labelled journey. Its first variation is
that of the limiting impulse, and its width-dependent endpoints and
label derivatives are jointly continuous near the crossing.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Sextic.Passage

variable {g : ℝ → ℝ} {A : Degree.Data} {s t z : ℝ} {K : ℕ}

theorem crossDir_positive (hn : Degree.gPrime A t ≠ 0) :
    0 < crossDir A t * -Degree.gPrime A t := by
  simpa [crossDir] using direction_mul_pos hn

theorem ready_of_strip (hA : A.regular) (hg : ContDiff ℝ ⊤ g)
    (hd : ∀ x, deriv g x = Degree.gPrime A x) (ht : t ≠ 0) (hn : Degree.gPrime A t ≠ 0)
    (hz : z = 0 ∨ z = -2*A.R) {F : Transition} {f : ℝ} (hj : Transition.Jet F t f)
    (hl : ∀ᶠ p in 𝓝 (Transition.base t), 0 < p.1.1 →
      Degree.Leg (perturbed A p.1.1 p.1.2) (-2*A.R)
        ![p.2,z - crossDir A t*p.1.1^2] ![F p,z + crossDir A t*p.1.1^2]) :
    CrossReady g A s t z (Degree.gPrime A t * f) := by
  intro c
  let b := crossDir A t
  let U := fun r : ℝ => z - b*r^2
  let V := fun r : ℝ => z + b*r^2
  have hU : ContDiff ℝ ⊤ U := contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))
  have hV : ContDiff ℝ ⊤ V := contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  have hu : U 0 = z := by simp [U]
  have hv : V 0 = z := by simp [V]
  have hm := Gates.strip_move c hg hU hV hu hv hj hl
  have hb : b^2 = 1 := by simp [b,crossDir]
  have htail := Gates.tail_move c hA hg hd ht (crossDir_positive hn)
  have h₁ : Tendsto (fun H : ℝ => (z-b*H,z)) (𝓝[>] 0) (𝓝 (z,z)) := by
    have h : Continuous (fun H : ℝ => (z-b*H,z)) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun H : ℝ => (z,z+b*H)) (𝓝[>] 0) (𝓝 (z,z)) := by
    have h : Continuous (fun H : ℝ => (z,z+b*H)) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [h₁.eventually htail,h₂.eventually htail,Tail.bands A hA.2.2.1 hz hb]
    with H hleft hright hband
  have hin := hleft (fun _ => z-b*H) U contDiff_const hU (by rw [hu])
    (hband.mono fun _ hr h => (hr h).1)
  have hout := hright V (fun _ => z+b*H) hV contDiff_const (by rw [hv])
    (hband.mono fun _ hr h => (hr h).2)
  have h := (hin.join hm (Gates.gate_continuous c hU.continuous hu) (Gates.gate_away c ht hu)).join
    hout (Gates.gate_continuous c hV.continuous hv) (Gates.gate_away c ht hv)
  rw [zero_add,add_zero,hd] at h
  exact h

theorem outer_ready (hA : A.regular) (hk : (K:ℝ) = A.K)
    (hg : ContDiff ℝ ⊤ g) (hd : ∀ x, deriv g x = Degree.gPrime A x)
    (ht : t ≠ 0) (hn : Degree.gPrime A t ≠ 0) :
    CrossReady g A s t (-2*A.R)
      (-Real.pi / (2 * K) * direction (Degree.gPrime A t) * A.S.eval t) := by
  obtain ⟨F,hj,hl⟩ := outer_transition A K t hA.2.2.1 hA.2.1 hk hA.2.2.2 ht hn
  have h := ready_of_strip (s := s) hA hg hd ht hn (Or.inr rfl) hj hl
  rw [mul_div_cancel₀ _ hn] at h
  exact h

private theorem orient_eq {b w : ℝ} (hb : b = 1 ∨ b = -1) (h : 0 < b*w) :
    direction w = b := by
  rcases hb with rfl|rfl
  · simp [direction, show 0 < w by linarith]
  · simp [direction, show ¬0 < w by linarith]

theorem central_ready (hA : A.regular) (hk : (K:ℝ) = A.K)
    (hg : ContDiff ℝ ⊤ g) (hd : ∀ x, deriv g x = Degree.gPrime A x)
    (ht : t ≠ 0) (hn : Degree.gPrime A t ≠ 0) (ho : Odd K)
    (hw : ∀ x ∈ uIcc t (t^K), 0 < crossDir A t * A.W.eval x) :
    CrossReady g A s t 0 (Real.pi / K * (Degree.gPrime A t * t^(K+1))) := by
  have hK : 1 < K := by
    have h : (1:ℝ) < K := hk.symm ▸ hA.2.1
    exact_mod_cast h
  have hb : crossDir A t = 1 ∨ crossDir A t = -1 := by
    unfold crossDir direction
    split <;> simp
  have he : Inner.orient A K t = crossDir A t := orient_eq hb (hw _ right_mem_uIcc)
  obtain ⟨F,hj,hl⟩ := central_transition A K t hA.2.2.1 hK hk ho hA.2.2.2 ht
    (by rw [he]; exact crossDir_positive hn) (by rwa [he])
  rw [he] at hl
  have h := ready_of_strip (s := s) hA hg hd ht hn (Or.inl rfl) hj
    (by simpa only [zero_sub,neg_mul,zero_add] using hl)
  rw [mul_left_comm] at h
  exact h

end Sextic.Passage
