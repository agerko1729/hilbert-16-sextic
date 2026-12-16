module

public import Sextic.FarCorrection
public import Sextic.Spectrum

@[expose] public section

/-! The corrected trace, converted to the ordinate on the lower section.
Its C¹ limit is taken after all the spectral scales have been fixed. -/
noncomputable section
open Filter Set Topology
namespace Sextic
open Turning

theorem C1CloseOn.add_errors {S : Set ℝ} {f g l : ℝ → ℝ} {a b : ℝ}
    (h : C1CloseOn S f g a) (k : C1CloseOn S g l b) : C1CloseOn S f l (a+b) := by
  intro x hx
  obtain ⟨h,h'⟩ := h x hx
  obtain ⟨k,k'⟩ := k x hx
  constructor <;> rw [abs_lt] at * <;> constructor <;> linarith

theorem radius_large {m : ℕ} {u : Scales m} (hc : 0 < leading u) (hm : 0 < m) (M : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), M < radius u h := by
  have he : ContinuousAt (fun h : ℝ => M*h^m) 0 := continuousAt_const.mul (continuousAt_id.pow _)
  have ht : ∀ᶠ h in 𝓝 (0:ℝ), M*h^m < leading u :=
    he.eventually_lt continuousAt_const (by simpa [zero_pow hm.ne'] using hc)
  filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with h hh he
  exact (lt_div_iff₀ (pow_pos hh m)).mpr he

lemma minus_ordinate {m : ℕ} {R s : ℝ} (hR : (m:ℝ) < R) (hs : 0 < s) :
    -deriv (ordinate m R) s = (Real.sqrt (1+(s-m)/R))⁻¹ := by
  have hr : 0 < R := (Nat.cast_nonneg _).trans_lt hR
  have hh : R*(R+s-m) = R^2*(1+(s-m)/R) := by field_simp; ring
  have ht : 0 < 1+(s-m)/R := by
    rw [show 1+(s-m)/R = (R+s-m)/R by field_simp; ring]
    exact div_pos (by linarith) hr
  have hn := (Real.sqrt_pos.mpr ht).ne'
  rw [(ordinate_hasStrictDerivAt hR hs).hasDerivAt.deriv,hh,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hr.le]
  generalize Real.sqrt (1+(s-m)/R) = w at hn ⊢
  field_simp

namespace Spectrum
variable {m K : ℕ} (a : Spectrum m K) (v : Far a.u) (P : Polynomial ℝ) (i : Fin (m-1))

def corrected (h θ : ℝ) : ℝ :=
  let s := phaseEnergy a.e i θ
  (-deriv (ordinate m (radius a.u h)) s) * (a.u.realSum K s-v.signed P h s) / a.weight i

def extension (p : ℝ × ℝ) : ℝ :=
  let s := phaseEnergy a.e i p.2
  (Real.sqrt (1+(s-m)*(p.1^m/leading a.u)))⁻¹ *
    (a.profile P i p.2 + (P.eval s - v.regular P (p.1,s))/a.weight i)

theorem extension_eq (hm : 0 < m) (s : ℝ) : a.extension v P i (0,s) = a.profile P i s := by
  simp [extension,zero_pow hm.ne',v.regular_zero P hm]

lemma extension_smooth (hm : 0 < m) {θ : ℝ} (ht : ContDiffAt ℝ ⊤ (a.profile P i) θ) :
    ContDiffAt ℝ ⊤ (a.extension v P i) (0,θ) := by
  let s := fun p : ℝ × ℝ => phaseEnergy a.e i p.2
  have hs : ContDiffAt ℝ ⊤ s (0,θ) :=
    (phaseEnergy_contDiff a.e i).contDiffAt.comp _ contDiffAt_snd
  have hg : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => 1 + (s p-m)*(p.1^m/leading a.u)) (0,θ) :=
    contDiffAt_const.add ((hs.sub contDiffAt_const).mul ((contDiffAt_fst.pow m).div_const _))
  have hu := (hg.sqrt (by simp [zero_pow hm.ne'])).inv (by simp [zero_pow hm.ne'])
  have hr : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => v.regular P (p.1,s p)) (0,θ) :=
    ContDiffAt.comp (f := fun p : ℝ×ℝ => (p.1,s p)) (0,θ) (v.regular_smooth P _) (contDiffAt_fst.prodMk hs)
  exact hu.mul ((ht.comp (0,θ) contDiffAt_snd).add
    ((((smoothPoly P).contDiffAt.comp _ hs).sub hr).div_const _))

lemma corrected_eq {h θ : ℝ} (hR : (m:ℝ) < radius a.u h)
    (he : v.signed P h (phaseEnergy a.e i θ) = v.regular P (h,phaseEnergy a.e i θ)) :
    a.corrected v P i h θ = a.extension v P i (h,θ) := by
  unfold corrected extension profile
  dsimp only
  rw [he,minus_ordinate hR (phaseEnergy_bounds (a.small i) θ).1,
    show (phaseEnergy a.e i θ - m) / radius a.u h =
      (phaseEnergy a.e i θ-m) * (h^m / leading a.u) by rw [radius,div_eq_mul_inv,inv_div]]
  ring

theorem corrected_smooth_close (hm : 0 < m) (hc : 0 < leading a.u)
    (ht : ∀ θ ∈ window K, ContDiffAt ℝ ⊤ (a.profile P i) θ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      (∀ θ ∈ window K, ContDiffAt ℝ ⊤ (a.corrected v P i h) θ) ∧
      C1CloseOn (window K) (a.profile P i) (a.corrected v P i h) δ := by
  have hu := slice_C1CloseOn (s := window K) isCompact_Icc
    (fun s hs => a.extension_smooth v P i hm (ht s hs))
    (fun _ _ => Eventually.of_forall (a.extension_eq v P i hm)) hd
  have hI : IsCompact (window K) := isCompact_Icc
  have he : ∀ᶠ h in 𝓝 (0:ℝ), ∀ θ ∈ window K, h ≠ 0 → (m:ℝ) < radius a.u h →
      a.corrected v P i h =ᶠ[𝓝 θ] (fun t => a.extension v P i (h,t)) := by
    apply hI.eventually_forall_of_forall_eventually
    intro θ _
    have hy : ContinuousAt (fun p : ℝ × ℝ => (p.1,phaseEnergy a.e i p.2)) (0,θ) :=
      continuousAt_fst.prodMk ((phaseEnergy_contDiff a.e i).continuous.continuousAt.comp continuousAt_snd)
    have hx := hy.tendsto.eventually (v.near_regular P hc.ne' (phaseEnergy a.e i θ))
    filter_upwards [eventually_eventually_nhds.mpr hx] with q hq hn hr
    have hj : ContinuousAt (fun t => (q.1,t)) q.2 := continuousAt_const.prodMk continuousAt_id
    exact (hj.tendsto.eventually hq).mono fun _ te => a.corrected_eq v P i hr (te hn)
  have hv : ∀ᶠ h in 𝓝 (0:ℝ), ∀ θ ∈ window K, ContDiffAt ℝ ⊤ (a.extension v P i) (h,θ) :=
    hI.eventually_forall_of_forall_eventually fun θ hθ =>
      (a.extension_smooth v P i hm (ht θ hθ)).eventually (by simp)
  filter_upwards [self_mem_nhdsWithin,radius_large hc hm m,he.filter_mono nhdsWithin_le_nhds,
    hu.filter_mono nhdsWithin_le_nhds,hv.filter_mono nhdsWithin_le_nhds] with h hh hr he hu hv
  constructor
  · intro θ hθ
    exact ((hv θ hθ).comp θ (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq
      (he θ hθ (ne_of_gt hh) hr)
  · intro θ hθ
    have ht := he θ hθ (ne_of_gt hh) hr
    rw [ht.self_of_nhds,ht.deriv_eq]
    exact hu θ hθ

theorem corrected_close (hm : 0 < m) (hc : 0 < leading a.u)
    (ht : ∀ θ ∈ window K, ContDiffAt ℝ ⊤ (a.profile P i) θ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), C1CloseOn (window K) (a.profile P i) (a.corrected v P i h) δ :=
  (a.corrected_smooth_close v P i hm hc ht hd).mono fun _ h => h.2
end Spectrum
end Sextic
