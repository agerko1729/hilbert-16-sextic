module

public import Sextic.TailCoefficients
public import Sextic.Journey

@[expose] public section

/-! Regularity of the slope operator in a fixed transverse box. -/
noncomputable section
open Filter Set Topology
namespace Sextic.Tail
open Degree Passage Passage.Family
variable (A : Data)

lemma nn (k : ℕ) (hk : Even k) (b : ℝ) (p : Pair) : 0 ≤ T k 2 b p :=
  mul_nonneg (hk.pow_nonneg _) (sq_nonneg _)

lemma Z_cont (h : A.regular) : Continuous (fun p : Pair × ℝ => Z A p.1 p.2) := by
  have ht := (continuous_T 10 2 0).comp (continuous_fst : Continuous (Prod.fst : Pair × ℝ → Pair))
  have hg : Continuous (gPrime A) := A.U.continuous.div (A.E.continuous.pow 2)
    (fun t => pow_ne_zero _ (h.2.2.2 t))
  exact ((hg.comp continuous_snd).neg.add (ht.mul (A.W.continuous.comp continuous_snd))).div
    (continuous_const.add ht) (fun p => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (nn _ (by decide) _ _)))

variable {X : Type*} [TopologicalSpace X]

lemma regular (C : Coeffs X Pair) {a : ℝ} (ha : A.regular)
    (hz : ∀ p ∈ C.domain, Z A p a ≠ 0) :
    Regular C (fast A) a ∧ Regular C (slow A) a := by
  have x : Regular C (fun _ x => x) a := Regular.state
  have v (k l : ℕ) (b : ℝ) : Regular C (fun p _ => T k l b p) a :=
    Regular.time (continuous_T k l b).continuousOn
  have o (c : ℝ) : Regular C (fun _ _ => c) a := Regular.scalar c
  have w := x.poly A.W
  have g : Regular C (fun _ t => gPrime A t) a :=
    (x.poly A.U).div ((x.poly A.E).pow 2) (fun _ _ => pow_ne_zero _ (ha.2.2.2 _))
  have hZ : Regular C (Z A) a := by
    refine (g.neg.add ((v 10 2 0).mul w)).div ((o 1).add (v 10 2 0)) ?_
    intro p _
    exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (nn _ (by decide) _ p))
  have hJ : Regular C (J A) a := by
    refine (((v 26 2 0).mul (w.pow 2)).mul (x.pow 2)).div
      (((o 1).add ((v 58 2 0).mul (w.pow 2))).add (v 122 2 0)) ?_
    intro p _
    exact ne_of_gt (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (nn 58 ⟨29,rfl⟩ 0 p) (sq_nonneg _)))
      (nn 122 ⟨61, rfl⟩ 0 p))
  have hB : Regular C (B A) a := by
    refine ((v 2 2 (2*A.R)).mul (x.poly A.S)).div
      ((o (2*A.K)).mul ((o 1).add (v 10 2 (2*A.R)))) ?_
    intro p _
    have := nn 10 (by decide) (2*A.R) p
    have : 0 < A.K := zero_lt_one.trans ha.2.1
    positivity
  have hL : Regular C (L A) a := by
    refine ((((o 2).mul (v 23 3 0)).mul x).mul ((o 1).sub (x.pow 2))).div
      (((o 1).add (v 26 2 0)).mul (((o A.c).add
        (((o (A.c-2)).mul (v 26 2 0)).mul (x.pow 2))).add (v 42 2 0))) ?_
    intro p _
    have := nn 26 (by decide) 0 p
    have := nn 42 (by decide) 0 p
    have := sub_pos.mpr (two_lt_c ha)
    have : 0 < A.c := lt_trans (by norm_num) (two_lt_c ha)
    positivity
  have hD : Regular C (fun p _ => 1+p.2/(2*A.R)) a :=
    Regular.time (continuous_const.add (continuous_snd.div_const _)).continuousOn
  exact ⟨(hJ.sub hB).div hZ hz,(hD.div hZ hz).add hL⟩

abbrev D := ℝ × Pair
def scale : Passage.Strip.Scale D where
  b _ := 1
  r _ := 1
  b_cont := continuous_const
  r_cont := continuous_const
  b_mem _ := ⟨zero_le_one,le_rfl⟩
  r_mem _ := ⟨zero_le_one,le_rfl⟩
  zero _ h := h

def mid (y : Pair) := (y.1+y.2)/2
def step (y : Pair) := (y.2-y.1)/2
def height (y : Pair) (v : ℝ) := mid y + step y*v
@[simp] lemma height_start (y : Pair) : height y (-1) = y.1 := by unfold height mid step; ring
@[simp] lemma height_finish (y : Pair) : height y 1 = y.2 := by unfold height mid step; ring

lemma height_between (y : Pair) {v : ℝ} (hv : v ∈ Icc (-1) 1) : height y v ∈ uIcc y.1 y.2 := by
  unfold height mid step
  rcases le_total y.1 y.2 with h|h
  · rw [uIcc_of_le h]; constructor <;> nlinarith [hv.1,hv.2]
  · rw [uIcc_of_ge h]; constructor <;> nlinarith [hv.1,hv.2]

def box (z δ : ℝ) := Icc (-δ) δ ×ˢ Icc (z-δ) (z+δ)
def clip (z δ s : ℝ) := max (z-δ) (min (z+δ) s)
lemma clip_eq {z δ s : ℝ} (h : s ∈ Icc (z-δ) (z+δ)) : clip z δ s = s := by
  rw [clip,min_eq_right h.2,max_eq_right h.1]
lemma clip_mem (z δ s : ℝ) (h : 0 < δ) : clip z δ s ∈ Icc (z-δ) (z+δ) :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

def coeffs (z : ℝ) {δ : ℝ} (h : 0 < δ) : Coeffs (D × ℝ) Pair where
  domain := box z δ
  compact := isCompact_Icc.prod isCompact_Icc
  atTime p := (clip 0 δ p.1.1,clip z δ (height p.1.2 p.2))
  cont := by unfold clip height mid step; fun_prop
  mem p := ⟨by simpa using clip_mem 0 δ p.1.1 h, clip_mem _ _ _ h⟩

lemma small_box {z a b : ℝ} (ha : A.regular) (h : 0 < b * -gPrime A a) :
    ∃ δ > 0, ∀ p ∈ box z δ, 0 < b * Z A p a := by
  have hc : Continuous (fun p : Pair => b * Z A p a) :=
    continuous_const.mul ((Z_cont A ha).comp (continuous_id.prodMk continuous_const))
  have hp : 0 < b * Z A (0,z) a := by rwa [(zero A z a).1]
  obtain ⟨d,hd,he⟩ := Metric.eventually_nhds_iff.mp (hc.continuousAt.tendsto.eventually (lt_mem_nhds hp))
  refine ⟨d/2,half_pos hd,fun p hp' => he ?_⟩
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_lt,abs_lt]
  dsimp only
  change p.1 ∈ Icc _ _ ∧ p.2 ∈ Icc _ _ at hp'
  constructor <;> constructor <;> linarith [hp'.1.1,hp'.1.2,hp'.2.1,hp'.2.2]
end Sextic.Tail
