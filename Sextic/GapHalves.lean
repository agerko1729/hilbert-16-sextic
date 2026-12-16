module

public import Sextic.GapSides
public import Sextic.GapInterval
public import Sextic.GapBetween
public import Sextic.ClockTrap

@[expose] public section

/-!
# Two half-circuits from each point of the lower section

The outgoing energy of the right journey can be prescribed by
inverting its local transition. Thus each ordinate has a forward
and a backward continuation to the upper section, with finite
crossing time even at intermediate energies.
-/
noncomputable section
open Hilbert16 Set Filter Topology
namespace Sextic.Gap

variable {A : Degree.Data} {g : ℝ → ℝ} {m : ℕ} {s f₁ f₂ M N : ℝ}

private theorem gates_near
    (ha : A.regular) (hR : (m:ℝ)<A.R) (hs : 0<s)
    (hl : |gate g A.R (-1) s 1| < M) (hr : |gate g A.R 1 s 1| < M)
    (h₁ : Journey A s f₁ (bottom m A.R) (gate g A.R (-1)))
    (h₂ : Journey A s f₂ (gate g A.R 1) (bottom m A.R)) :
    ∀ᶠ p in 𝓝 (Transition.base (ordinate m A.R s)), 0 < p.1.1 →
      p.2 < -2*A.R ∧
      (∃ x : Plane, x 0= -1 ∧ |x 1| < M ∧ Run (Degree.ordinaryField A p.1) (-2*A.R) (point p.2) x) ∧
      (∃ x : Plane, x 0=1 ∧ |x 1| < M ∧ Run (Degree.ordinaryField A p.1) (-2*A.R) x (point p.2)) := by
  let y := ordinate m A.R s
  let L := fun p : Params => (p.1,Degree.bottomLabel m A.R p.2)
  have he : L (Transition.base y) = Transition.base s := by
    simp only [L,y,Transition.base,Degree.bottomLabel_ordinate hR hs]
  have ht : Tendsto L (𝓝 (Transition.base y)) (𝓝 (Transition.base s)) := by
    rw [← he]
    exact (continuous_fst.prodMk
      ((Degree.bottomLabel_smooth m A.R).continuous.comp continuous_snd)).continuousAt.tendsto
  have hbot : ∀ᶠ p in 𝓝 (Transition.base y), p.2 < -2*A.R :=
    continuousAt_snd.eventually (gt_mem_nhds (ordinate_below hR hs))
  obtain ⟨F,hF,hleft⟩ := h₁
  obtain ⟨G,hG,hright⟩ := h₂
  have height (t : ℝ) : Continuous (fun u => |gate g A.R t u 1|) :=
    ((continuous_apply 1).comp (gate_cont g A.R t)).abs
  have hF' : Tendsto F (𝓝 (Transition.base s)) (𝓝 s) := by
    simpa only [hF.value] using hF.1.1.self_of_nhds.1.tendsto
  have hl' := hF'.eventually ((height (-1)).continuousAt.eventually (gt_mem_nhds hl))
  have hr₁ : ∀ᶠ u in 𝓝 s, |gate g A.R 1 u 1| < M :=
    ((height 1).continuousAt (x:=s)).eventually (gt_mem_nhds hr)
  have hr' : ∀ᶠ p in 𝓝 (Transition.base s), |gate g A.R 1 p.2 1| < M :=
    (continuous_snd.tendsto (Transition.base s)).eventually hr₁
  have hinv := solve hG (hright.and hr')
  filter_upwards [hbot, ht.eventually hleft, ht.eventually hl', ht.eventually hinv]
    with p hb hleft hl' hright hw
  have heq : bottom m A.R (L p).2 = point p.2 := by
    unfold bottom L
    rw [Degree.ordinate_bottomLabel hR hb]
  have ha' := Degree.perturbed_regular ha hw p.1.2
  refine ⟨hb,?_,?_⟩
  · have h := cleared ha' (hleft hw)
    rw [heq] at h
    exact ⟨gate g A.R (-1) (F (L p)),rfl,hl',h⟩
  · obtain ⟨u,⟨hleg,hu⟩,he'⟩ := hright
    have h := cleared ha' (hleg hw)
    rw [he',heq] at h
    exact ⟨gate g A.R 1 u,rfl,hu,h⟩

theorem halves (ha : A.regular) (hS : A.S.eval 0=0) (hR : (m:ℝ)<A.R)
    (hs : 0<s) (hM : 0<M) (hN : 0<N) (hsize : M+N<A.R)
    (hg : ∀ t, |t|≤1 → |Degree.gPrime A t|< N/2)
    (hl : |gate g A.R (-1) s 1| < M) (hr : |gate g A.R 1 s 1| < M)
    (h₁ : Journey A s f₁ (bottom m A.R) (gate g A.R (-1)))
    (h₂ : Journey A s f₂ (gate g A.R 1) (bottom m A.R)) :
    ∀ᶠ p in 𝓝 (Transition.base (ordinate m A.R s)), 0 < p.1.1 → 0 < p.1.2 →
      Half (Degree.ordinaryField A p.1) (-2*A.R) A.R p.2 ∧
      Half (-Degree.ordinaryField A p.1) (-2*A.R) A.R p.2 := by
  have htop (y : ℝ) (hy : |y| ≤ M+N) : y ∈ Ioo (-2*A.R) A.R := by
    rw [abs_le] at hy
    constructor <;> linarith [hy.1,hy.2]
  have hcross := cleared_cross ha hM hN hsize hg
  filter_upwards [gates_near ha hR hs hl hr h₁ h₂, continuousAt_fst.eventually hcross]
    with p hp hc hw he
  obtain ⟨hb,⟨x,hx,hxl,hleft⟩,⟨y,hy,hyr,hright⟩⟩ := hp hw
  let V := Degree.ordinaryField A p.1
  have hv : Signs V (-2*A.R) := cleared_signs (Degree.perturbed_regular ha hw p.1.2) hS
  constructor
  · obtain ⟨T,hT,z,h₀,hz₀,hz₁,hd,hneg⟩ := hc hw he 1 (Or.inl rfl) x (by rw [one_mul,hx]) hxl.le
    have h : Run V (-2*A.R) x (point (z T 1)) := by
      refine ⟨T,hT,z,h₀,axial hz₀,?_,?_⟩
      · simpa only [one_smul] using! hd
      · exact fun t ht => Or.inl (by linarith [hneg t ht])
    have hr' := hleft.join h (Or.inl (by linarith))
    exact ⟨hb,z T 1,htop _ hz₁,hr'.across hv (Or.inr (htop _ hz₁).1)⟩
  · obtain ⟨T,hT,z,h₀,hz₀,hz₁,hd,hpos⟩ := hc hw he (-1) (Or.inr rfl) y (by rw [hy,mul_one]) hyr.le
    have h : Run (-V) (-2*A.R) y (point (z T 1)) := by
      refine ⟨T,hT,z,h₀,axial hz₀,?_,?_⟩
      · intro t ht
        rw [neg_velocity]
        simpa only [neg_one_smul] using! hd t ht
      · exact fun t ht => Or.inl (by linarith [hpos t ht])
    have h' := h.reverse
    rw [neg_neg] at h'
    have hr' := h'.join hright (Or.inl (by linarith))
    exact ⟨hb,z T 1,htop _ hz₁,(hr'.across hv (Or.inl (htop _ hz₁).1)).reverse⟩

end Sextic.Gap
