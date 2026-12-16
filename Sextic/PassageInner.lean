module

public import Sextic.PassageOuter
public import Sextic.PassageLift

@[expose] public section

/-!
# Compact parameters for the central strip

Put `q=z/ρ`. The two mixture parameters for the coordinate and
vertical speed satisfy `(1-u)y ≤ d²`. This inequality cuts out a
compact coefficient range on which the signs of W and Z are fixed
even when the two mixture parameters cannot converge uniformly.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Sextic.Passage

open Strip Family

namespace Inner

def mix (q : ℝ) := q ^ 2 / (1 + q ^ 2)
def rate (q : ℝ) := 2 * q / (1 + q ^ 2) ^ 2

theorem mix_mem (q : ℝ) : mix q ∈ Icc 0 1 := by
  constructor
  · unfold mix; positivity
  · rw [mix, div_le_one (by positivity)]; linarith

theorem mix_sub (q : ℝ) : 1 - mix q = weight q := by
  unfold mix weight
  field_simp
  ring

theorem mix_derivative (q : ℝ) : HasDerivAt mix (rate q) q := by
  have h := (hasDerivAt_id' q).pow 2
  convert! h.div (h.const_add 1) (by change 1 + q ^ 2 ≠ 0; positivity) using 1
  simp only [Pi.pow_apply, rate]
  ring

theorem rate_mem (q : ℝ) : rate q ∈ Icc (-1) 1 := by
  have hp : 0 < (1 + q ^ 2) ^ 2 := by positivity
  unfold rate
  rw [mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> nlinarith [sq_nonneg (q + 1), sq_nonneg (q - 1), sq_nonneg (q ^ 2)]

theorem mixed (d q : ℝ) : (1 - mix q) * mix (d*q) ≤ d ^ 2 := by
  rw [mix_sub, weight, mix, div_mul_div_comm, one_mul, div_le_iff₀ (by positivity), mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg d)
  nlinarith [mul_nonneg (show 0 ≤ 1 + q ^ 2 by positivity) (show 0 ≤ d ^ 2 * q ^ 2 by positivity)]

def zMix (A : Degree.Data) (t y : ℝ) :=
  (1-y) * A.W.eval t - y * Degree.gPrime A t

/-- The sign holds uniformly, by compactness at the union y=0 or u=1. -/
theorem sign_mixed (A : Degree.Data) {K : ℕ} (hK : 1 < K) (ho : Odd K) {a s : ℝ}
    (ha : a ≠ 0) (hq : 0 < s * -Degree.gPrime A a)
    (hE : ∀ t ∈ uIcc a (a ^ K), A.E.eval t ≠ 0)
    (hW : ∀ t ∈ uIcc a (a ^ K), 0 < s * A.W.eval t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (1-u) * y ≤ δ → 0 < s * zMix A (path K a u) y := by
  let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let f := fun p : ℝ × ℝ => s * zMix A (path K a p.1) p.2
  let g := fun p : ℝ × ℝ => (1-p.1) * p.2
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hg : Continuous g := (continuous_const.sub continuous_fst).mul continuous_snd
  have ht : ContinuousOn (fun p : ℝ × ℝ => path K a p.1) Q :=
    (path_continuousOn hK ho ha).comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hd : ContinuousOn (fun p : ℝ × ℝ => Degree.gPrime A (path K a p.1)) Q :=
    (A.U.continuous.comp_continuousOn ht).div ((A.E.continuous.comp_continuousOn ht).pow 2)
      (fun p hp => pow_ne_zero _ (hE _ (path_mem hK ho a hp.1)))
  have hf : ContinuousOn f Q := continuousOn_const.mul
    (((continuousOn_const.sub continuous_snd.continuousOn).mul
      (A.W.continuous.comp_continuousOn ht)).sub (continuous_snd.continuousOn.mul hd))
  let bad := Q ∩ f ⁻¹' Iic 0
  have hbad : IsCompact bad := hQ.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hQ.isClosed isClosed_Iic) inter_subset_left
  have hpos : ∀ p ∈ bad, 0 < g p := by
    rintro ⟨u,y⟩ ⟨⟨hu,hy⟩,hn⟩
    change s * zMix A (path K a u) y ≤ 0 at hn
    change 0 < (1-u)*y
    have hw := hW _ (path_mem hK ho a hu)
    have hy' : 0 < y := by
      rcases hy.1.eq_or_lt with he | he
      · dsimp only at he
        rw [← he] at hn
        simp only [zMix, sub_zero, one_mul, zero_mul] at hn
        exact (not_lt.mpr hn hw).elim
      · exact he
    apply mul_pos _ hy'
    rcases hu.2.lt_or_eq with he | he
    · exact sub_pos.mpr he
    · dsimp only at he
      subst u
      rw [path_one hK] at hn hw
      unfold zMix at hn
      have hy'' : y ≤ 1 := hy.2
      nlinarith [mul_nonneg (sub_nonneg.mpr hy'') hw.le, mul_pos hy' hq]
  obtain ⟨δ,hδ,hδ'⟩ := hbad.exists_forall_le' hg.continuousOn hpos
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro u hu y hy hh
  by_contra! h
  have he : δ ≤ (1-u)*y := hδ' (u,y) ⟨⟨hu,hy⟩,h⟩
  linarith

abbrev C := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

namespace C
def r (p : C) := p.1
def z (p : C) := p.2.1
def u (p : C) := p.2.2.1
def y (p : C) := p.2.2.2.1
def j (p : C) := p.2.2.2.2.1
def w (p : C) := p.2.2.2.2.2
end C

def box (δ : ℝ) : Set C :=
  (Icc 0 δ ×ˢ Icc (-δ) δ ×ˢ Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc 0 1) ∩
    {p | (1 - p.u) * p.y ≤ δ}

def params (s r v : ℝ) : C :=
  let q := s * r ^ 16 * v
  (r, offset 30 s r v, mix q, mix (r ^ 8 * q), rate q, weight v)

def coeffs (s : ℝ) {δ : ℝ} (hd : δ ≤ 1) : Coeffs (Width δ × ℝ) C where
  domain := box δ
  compact := (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc))))).inter_right
      (isClosed_le ((continuous_const.sub continuous_snd.snd.fst).mul
        continuous_snd.snd.snd.fst) continuous_const)
  atTime := fun p => params s p.1 p.2
  cont := by
    have hr : Continuous (fun p : Width δ × ℝ => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hq : Continuous (fun p : Width δ × ℝ => s * (p.1 : ℝ) ^ 16 * p.2) :=
      (continuous_const.mul (hr.pow 16)).mul continuous_snd
    have hm : Continuous mix := continuous_iff_continuousAt.mpr fun v => (mix_derivative v).continuousAt
    have hj : Continuous rate :=
      (continuous_const.mul continuous_id).div ((continuous_const.add (continuous_id.pow 2)).pow 2)
        (fun _ => by positivity)
    exact hr.prodMk ((continuous_offset hr continuous_snd _ _).prodMk ((hm.comp hq).prodMk
      ((hm.comp ((hr.pow 8).mul hq)).prodMk ((hj.comp hq).prodMk (continuous_weight.comp continuous_snd)))))
  mem p := by
    have h₀ := p.1.2.1
    have h₁ := p.1.2.2
    have hr : (p.1 : ℝ) ^ 2 ≤ δ := by nlinarith
    have hz := abs_le.mp ((offset_bound 30 s p.1 p.2).trans hr)
    refine ⟨⟨p.1.2,hz,mix_mem _, mix_mem _, rate_mem _, (weight_pos _).le, weight_le_one _⟩,?_⟩
    apply (mixed _ _).trans
    rw [← pow_mul]
    exact (pow_le_pow_of_le_one h₀ (h₁.trans hd) (by norm_num : 2 ≤ 8 * 2)).trans hr

end Inner

end Sextic.Passage
