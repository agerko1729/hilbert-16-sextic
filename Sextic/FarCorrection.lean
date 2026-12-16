module

public import Sextic.Turning
public import Sextic.DegreeData

@[expose] public section

/-! The smooth extension at infinity of the signed correction in the
first variation. Each nonzero parameter uses only a polynomial in t. -/
noncomputable section
open Filter Set Topology
namespace Sextic.Turning
variable {m : ℕ} {u : Scales m} {a : ℝ}

theorem smoothPoly (P : Polynomial ℝ) : ContDiff ℝ ⊤ (fun t => P.eval t) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n r =>
    simp only [Polynomial.eval_monomial]
    fun_prop

def EndBranch.t (r : EndBranch u a) (h s : ℝ) := r.root (h,s) / h

lemma EndBranch.true_root (r : EndBranch u a) {h s : ℝ}
    (hh : 0 < h) (hl : ∀ i, u.L i ≠ 0) (hp : ∀ i, 0 < u.p2 i) (hc : 0 < leading u)
    (he : V u (h,r.root (h,s)) = 1+h^m/leading u*s)
    (hd : 0 < a * vertical (V u) (h,r.root (h,s))) :
    u.gReal (r.t h s) = radius u h + s ∧ 0 < a * deriv u.gReal (r.t h s) := by
  have hr : 0 < radius u h := div_pos hc (pow_pos hh m)
  have H (y : ℝ) := rescale u hh.ne' hl hp hc.ne' y
  constructor
  · rw [EndBranch.t,H,he]
    unfold radius
    field_simp
  let y := r.root (h,s)
  have hv : (fun z => V u (h,z)) = fun z => u.gReal (z/h) / radius u h := by
    ext z; rw [H z, mul_div_cancel_left₀ _ hr.ne']
  have hg := (u.gReal_hasDerivAt hp (y/h)).differentiableAt.hasDerivAt
  have hgd := ((hg.comp y ((hasDerivAt_id' y).div_const h)).div_const (radius u h)).deriv
  change 0 < a * deriv (fun z => V u (h,z)) y at hd
  rw [hv] at hd
  change deriv (fun z => u.gReal (z/h) / radius u h) y = _ at hgd
  rw [hgd] at hd
  change 0 < a * deriv u.gReal (y/h)
  rw [← mul_div_assoc, ← mul_assoc] at hd
  exact (mul_pos_iff_of_pos_right (one_div_pos.mpr hh)).mp
    ((div_pos_iff_of_pos_right hr).mp hd)

structure Far (u : Scales m) where
  plus : EndBranch u 1
  minus : EndBranch u (-1)

theorem far_exists (hm : 0 < m) (he : Even m) (hl : ∀ j, 0 < u.L j) : Nonempty (Far u) := by
  have hc := (leading_pos u he hl).ne'
  obtain ⟨rp⟩ := end_branch u hm hc (a := 1) (by norm_num) (one_pow m)
  obtain ⟨rm⟩ := end_branch u hm hc (a := -1) (by norm_num) he.neg_one_pow
  exact ⟨⟨rp,rm⟩⟩

namespace Far
variable (v : Far u) (P : Polynomial ℝ)

def S (h : ℝ) :=
  Scales.correction m P (radius u h) h⁻¹ (v.plus.t h 0) (v.minus.t h 0)

def signed (h s : ℝ) :=
  ((v.S P h).eval (v.plus.t h s) - (v.S P h).eval (v.minus.t h s))/2

def piece {c d : ℝ} (b : EndBranch u c) (e : EndBranch u d) (p : Point) :=
  b.root p * P.eval ((m:ℝ)/2 * p.2 * b.invSlope p * (b.root p-e.root (p.1,0)))

def regular (p : Point) := (piece P v.plus v.minus p - piece P v.minus v.plus p)/2

lemma piece_smooth {c d : ℝ} (b : EndBranch u c) (e : EndBranch u d) (s : ℝ) :
    ContDiffAt ℝ ⊤ (piece P b e) (0,s) := by
  let z : Point → Point := fun p => (p.1,0)
  have hz : ContDiffAt ℝ ⊤ z (0,s) := contDiffAt_fst.prodMk contDiffAt_const
  have he := ContDiffAt.comp (f := z) (0,s) (e.smooth 0) hz
  exact (b.smooth s).mul ((smoothPoly P).contDiffAt.comp _
    (((contDiffAt_const.mul contDiffAt_snd).mul (b.smooth_inv s)).mul ((b.smooth s).sub he)))

theorem regular_smooth (s : ℝ) : ContDiffAt ℝ ⊤ (v.regular P) (0,s) :=
  ((piece_smooth P v.plus v.minus s).sub (piece_smooth P v.minus v.plus s)).div_const 2

theorem regular_zero (hm : 0 < m) (s : ℝ) : v.regular P (0,s) = P.eval s := by
  have hn : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have he1 : (m:ℝ)/2*s*(1/m)*(1- -1) = s := by field_simp; ring
  have he2 : (m:ℝ)/2*s*(-1/m)*(-1-1) = s := by field_simp; ring
  simp only [regular,piece,EndBranch.value,EndBranch.slope,he1,he2]
  ring

lemma piece_eq {c d : ℝ} (b : EndBranch u c) (e : EndBranch u d) {h s : ℝ}
    (hh : h ≠ 0) (hc : leading u ≠ 0)
    (he : b.root (h,s) - b.root (h,0) = s * (h^m/leading u) * b.invSlope (h,s)) :
    (Scales.correction m P (radius u h) h⁻¹ (b.t h 0) (e.t h 0)).eval (b.t h s) =
      piece P b e (h,s) := by
  rw [Scales.eval_correction]
  unfold piece EndBranch.t
  rw [← sub_div, ← sub_div, he]
  have hh' : (b.root (h,s)/h)/h⁻¹ = b.root (h,s) := by field_simp
  rw [hh']
  congr 2
  unfold radius
  field_simp

lemma correction_swap (R T α β : ℝ) :
    Scales.correction m P R T α β = Scales.correction m P R T β α := by
  have h : Scales.energyPoly m R T α β = Scales.energyPoly m R T β α :=
    mul_right_comm _ _ _
  simp only [Scales.correction,h]

theorem near_regular (hc : leading u ≠ 0) (s : ℝ) :
    ∀ᶠ p in 𝓝 (0,s), p.1 ≠ 0 → v.signed P p.1 p.2 = v.regular P p := by
  filter_upwards [v.plus.properties s,v.minus.properties s] with p hp hn hh
  unfold signed S regular
  rw [piece_eq P _ _ hh hc hp.2.2, correction_swap, piece_eq P _ _ hh hc hn.2.2]

theorem correction_C1 (hm : 0 < m) (hc : leading u ≠ 0) {I : Set ℝ}
    (hI : IsCompact I) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝 0, h ≠ 0 → C1CloseOn I (fun s => P.eval s) (v.signed P h) δ := by
  have ha := slice_C1CloseOn hI (fun s _ => v.regular_smooth P s)
    (fun s _ => Eventually.of_forall (v.regular_zero P hm)) hδ
  have hb : ∀ᶠ h in 𝓝 0, ∀ s ∈ I, h ≠ 0 →
      v.signed P h =ᶠ[𝓝 s] fun z => v.regular P (h,z) := by
    apply hI.eventually_forall_of_forall_eventually
    intro s _
    filter_upwards [eventually_eventually_nhds.mpr (v.near_regular P hc s)] with p hp hn
    have hpair : ContinuousAt (fun z : ℝ => (p.1,z)) p.2 := continuousAt_const.prodMk continuousAt_id
    exact (hpair.tendsto.eventually hp).mono fun t ht => ht hn
  filter_upwards [ha,hb] with h h₁ h₂ hn s hs
  have he := h₂ s hs hn
  rw [he.self_of_nhds,he.deriv_eq]
  exact h₁ s hs

end Far
end Sextic.Turning
