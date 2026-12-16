import Sextic.Full

/-!
# Keeping a first-return arc off a closed set

The argument for the terminal crossing follows Sextic.DegreeHit.
Compactness on a rescaled time interval preserves clearance. The
first return occurs no later than the continued terminal crossing.
-/

noncomputable section
open Set Filter Topology Hilbert16 Hilbert16.Continuation
namespace Sextic.Enclosure
open Degree

private theorem terminal {V : ℝ → Field} {F : Evolution ℝ} {q : State ℝ} {T : ℝ}
    (h : Regular V F (q,T)) (hx : F (q,T) 0 = 0)
    (hv : velocity (V q.2) (F (q,T)) 0 ≠ 0) :
    ∃ H : State ℝ → ℝ, H q = T ∧ ContinuousAt H q ∧
      (∀ᶠ p in 𝓝 q, F (p,H p) 0 = 0) := by
  let f := fun z : Source ℝ => F z 0
  have hf : ContDiffAt ℝ ⊤ f (q,T) :=
    (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffAt.comp _ h.1.contDiffAt
  have he : Sextic.vertical f (q,T) = velocity (V q.2) (F (q,T)) 0 :=
    (hasDerivAt_pi.mp h.2.self_of_nhds 0).deriv
  obtain ⟨G,hG,hT,hs,_⟩ := local_branch hf (he.trans_ne hv)
  change f (q,T) = 0 at hx
  rw [hx] at hG hT hs
  have hh : ContDiffAt ℝ ⊤ (fun p => G (p,0)) q := hG.comp q (contDiffAt_id.prodMk contDiffAt_const)
  have hp : Tendsto (fun p : State ℝ => (p,(0 : ℝ))) (𝓝 q) (𝓝 (q,0)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  exact ⟨_,hT,hh.continuousAt,(hp.eventually hs).mono fun _ h => h.1⟩

theorem persist {V : ℝ → Field} (hl : ∀ q, ∃ F, Runs V F q 0)
    {κ cut r s T : ℝ} {z : ℝ → Plane} (h : StrictHit (V κ) cut r s T z)
    {B : Set Plane} (hc : IsClosed B) (hd : ∀ t ∈ Icc 0 T, z t ∉ B) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (κ,r), ∃ t f,
      Hit (V p.1) cut p.2 (returnMap (V p.1) cut p.2) t f ∧ ∀ u ∈ Icc 0 t, f u ∉ B := by
  obtain ⟨F,hF,hz⟩ := runs_along h.positive.le hl h.ode
  rw [h.start] at hF hz
  let q := (point r,κ)
  have hT : F (q,T) = point s := (hz ⟨h.positive.le,le_rfl⟩).trans h.finish
  have hB := hF.2 T ⟨h.positive.le,le_rfl⟩
  obtain ⟨H, he, hh, hf⟩ := terminal hB (congrFun hT 0) (by rw [hT]; exact h.finalTransverse)
  have hat : ContinuousAt (fun p => F (p,H p) 1) q := by
    apply ((continuous_apply 1).continuousAt.comp hB.1.continuousAt).comp_of_eq
      (continuousAt_id.prodMk hh)
    exact Prod.ext rfl he
  have ht : F (q,H q) 1 < cut := by rw [he,hT]; exact h.outgoing
  let M := fun y : Source ℝ => (y.1, y.2 * H y.1)
  have ha : ∀ᶠ p in 𝓝 q, ∀ t ∈ Icc (0:ℝ) 1, ODE V F (M (p,t)) ∧ F (M (p,t)) ∉ B := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t hti
    have hi : t*T ∈ Icc 0 T :=
      ⟨mul_nonneg hti.1 h.positive.le, by simpa using mul_le_mul_of_nonneg_right hti.2 h.positive.le⟩
    have hm : ContinuousAt M (q,t) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (hh.comp_of_eq continuousAt_fst rfl))
    have hm' : Tendsto M (𝓝 (q,t)) (𝓝 (q,t*T)) := by
      rw [← he]
      exact hm
    have hd' : F (q,t*T) ∈ Bᶜ := by rw [show F (q,t*T) = z (t*T) from hz hi]; exact hd _ hi
    have hv := hF.2 (t*T) hi
    exact hm'.eventually (hv.2.and (hv.1.continuousAt.eventually (hc.isOpen_compl.mem_nhds hd')))
  let A := fun p : ℝ × ℝ => (point p.2,p.1)
  have hA : Tendsto A (𝓝 (κ,r)) (𝓝 q) :=
    ((continuous_point.comp continuous_snd).prodMk continuous_fst).continuousAt
  filter_upwards [(h.stable hl).2,hA.eventually ha,hA.eventually hf,hA.eventually hF.1,
    hA.eventually (hh.eventually (lt_mem_nhds (he.symm ▸ h.positive))),
    hA.eventually (hat.eventually (gt_mem_nhds ht))]
    with p hhit hav hend hinit hpos hbelow
  obtain ⟨T',z',h'⟩ := hhit
  let w := fun t => F (A p,t)
  have hfin : w (H (A p)) = point (w (H (A p)) 1) := by
    funext k
    fin_cases k
    · exact hend
    · rfl
  have hw (t : ℝ) (ht : t ∈ Icc 0 (H (A p))) :
      HasDerivAt w (velocity (V p.1) (w t)) t ∧ w t ∉ B := by
    have hm : t / H (A p) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).mpr ht.2⟩
    simpa only [M, div_mul_cancel₀ t hpos.ne'] using hav _ hm
  have eqn (u : ℝ) (hu : u ∈ Icc 0 T') (hu' : u ≤ H (A p)) : z' u = w u :=
    agree_arc (fun t h => h'.ode t ⟨h.1,h.2.trans hu.2⟩)
      (fun t h => (hw t ⟨h.1,h.2.trans hu'⟩).1)
      (h'.start.trans hinit.symm) ⟨hu.1,le_rfl⟩
  have hle : T' ≤ H (A p) := by
    by_contra! hg
    exact h'.first _ ⟨hpos,hg⟩ _ hbelow ((eqn _ ⟨hpos.le,hg.le⟩ le_rfl).trans hfin)
  refine ⟨T',z',h'.toHit,fun u hu => ?_⟩
  rw [eqn _ hu (hu.2.trans hle)]
  exact (hw u ⟨hu.1,hu.2.trans hle⟩).2

end Sextic.Enclosure
