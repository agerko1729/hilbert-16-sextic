import Sextic.CircuitCalculation
import Extras.LowerSpectrum
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Consecutive simple preimages of one value have opposite
derivative signs. Index the open intervals they delimit. -/
open Set Filter Topology
noncomputable section
namespace Sextic.Lower

private theorem not_both {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g)
    {x y : ℝ} (hxy : x < y) (he : g x = g y)
    (hn : ∀ t ∈ Ioo x y, g t ≠ g x)
    (hx : 0 < deriv g x) (hy : 0 < deriv g y) : False := by
  have inc (z) (hz : 0 < deriv g z) :
      ∃ p q, z ∈ Ioo p q ∧ StrictMonoOn g (Ioo p q) := by
    obtain ⟨a,b,ht,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((hg.continuous_deriv le_top).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hz))
    exact ⟨a,b,ht,strictMonoOn_of_deriv_pos (convex_Ioo a b) hg.continuous.continuousOn
      (fun _ h => hsub (interior_subset h))⟩
  obtain ⟨p,q,hxx,hf⟩ := inc x hx
  obtain ⟨a,b,hyy,hf'⟩ := inc y hy
  obtain ⟨t,hxt,ht⟩ := exists_between (lt_min hxy hxx.2)
  obtain ⟨s,hs,hsy⟩ := exists_between (max_lt hxy hyy.1)
  have h₁ := hf hxx ⟨hxx.1.trans hxt,(lt_min_iff.mp ht).2⟩ hxt
  have h₂ := hf' ⟨(max_lt_iff.mp hs).2,hsy.trans hyy.2⟩ hyy hsy
  have ht' : t ∈ Ioo x y := ⟨hxt,(lt_min_iff.mp ht).1⟩
  have hs' : s ∈ Ioo x y := ⟨(max_lt_iff.mp hs).1,hsy⟩
  obtain ⟨z,hz,hv⟩ := isPreconnected_Ioo.intermediate_value hs' ht' hg.continuous.continuousOn
    (show g x ∈ Icc (g s) (g t) from ⟨he.symm ▸ h₂.le,h₁.le⟩)
  exact hn z hz hv

private theorem opposite {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g)
    {x y : ℝ} (hxy : x < y) (he : g x = g y)
    (hn : ∀ t ∈ Ioo x y, g t ≠ g x)
    (hx : deriv g x ≠ 0) (hy : deriv g y ≠ 0) :
    deriv g x * deriv g y < 0 := by
  rcases lt_or_gt_of_ne hx with hx|hx <;> rcases lt_or_gt_of_ne hy with hy|hy
  · have hd (z : ℝ) : deriv (fun t => -g t) z = -deriv g z :=
      ((hg.differentiable (by simp) z).hasDerivAt.neg).deriv
    exact (not_both hg.neg hxy (congrArg Neg.neg he) (fun t ht e => hn t ht (neg_inj.mp e))
      (by rw [hd]; linarith) (by rw [hd]; linarith)).elim
  · exact mul_neg_of_neg_of_pos hx hy
  · exact mul_neg_of_pos_of_neg hx hy
  · exact (not_both hg hxy he hn hx hy).elim

theorem alternating {m K : ℕ} {a : Spectrum m K} (hr : roots a) :
    ∃ r : Fin (3*m-3+1) → ℝ, StrictMono r ∧
      (∀ j, |r j| < 1 ∧ 0 < -deriv a.u.gReal (r j) * a.W.eval (r j)) ∧
      ∀ i : Fin (3*m-3), deriv a.u.gReal (r i.castSucc) * deriv a.u.gReal (r i.succ) < 0 := by
  classical
  obtain ⟨i,θ,hθ,hcard⟩ := hr
  obtain ⟨hu,he⟩ := a.roots i θ hθ
  let B : Finset ℝ := ⟨_,hu⟩
  have hB : B.card = 3*m-3+1 := hcard
  let r := B.orderEmbOfFin hB
  have hit (j) : a.u.gReal (r j) = phaseEnergy a.e i θ :=
    (he _).1 (B.orderEmbOfFin_mem hB j)
  have pos (j) : |r j| < 1 ∧ 0 < -deriv a.u.gReal (r j) * a.W.eval (r j) := by
    obtain ⟨_,h₁,h₂⟩ := a.oriented i θ hθ _ (hit j)
    exact ⟨h₁,h₂ _ left_mem_uIcc⟩
  have hne (j) : deriv a.u.gReal (r j) ≠ 0 := by
    intro hn
    simpa [hn] using (pos j).2
  refine ⟨r,r.strictMono,pos,fun j => opposite (Scales.gReal_smooth a.ppos)
    (r.strictMono (Fin.castSucc_lt_succ _)) ((hit _).trans (hit _).symm) ?_ (hne _) (hne _)⟩
  intro x hx eq
  have hm : x ∈ B := (he _).2 (eq.trans (hit _))
  have hb : x ∈ range r := by rwa [Finset.range_orderEmbOfFin]
  obtain ⟨k,rfl⟩ := hb
  have hx₁ := r.lt_iff_lt.mp hx.1
  have hx₂ := r.lt_iff_lt.mp hx.2
  change j.val < k.val at hx₁
  change k.val < j.val + 1 at hx₂
  omega

end Sextic.Lower
