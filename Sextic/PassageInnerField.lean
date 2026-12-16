module

public import Sextic.PassageInner

@[expose] public section

/-!
# The transformed central equation on the joint trajectory space

The three coefficients correspond to the main impulse, the perturbative
outer correction, and the regular drift including the defect of the
power coordinate. Every denominator stays nonzero on a compact range.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Sextic.Passage

open Strip Family

namespace Inner

variable (A : Degree.Data) (K : ℕ) (s : ℝ)

def T (p : C) (x : ℝ) := path K x p.u
def Z (p : C) (x : ℝ) := zMix A (T K p x) p.y
def W (p : C) (x : ℝ) := A.W.eval (T K p x)
def N (p : C) (x : ℝ) := den A.c (T K p x) p.u

/-- The power in ξₜ is x / T. All other factors are rational. -/
def factor (p : C) (x : ℝ) := x / T K p x * N A K p x / (A.c * base (T K p x) p.u)

def defect (p : C) (x : ℝ) :=
  p.j * T K p x * (1 - T K p x ^ 2) * (1-p.u) /
    (N A K p x * (N A K p x + p.r ^ 16 * (1-p.u)))

def impulseDen (p : C) (x : ℝ) := 1-p.w + p.w * (W A K p x ^ 2 + p.r ^ 64)

def F (p : C) (x : ℝ) :=
  s * factor A K p x * W A K p x ^ 2 * T K p x ^ 2 / (Z A K p x * impulseDen A K p x)

def G (p : C) (x : ℝ) :=
  -s * p.r * factor A K p x * Degree.B (atWidth A p.r) (T K p x) p.z / Z A K p x

def H (p : C) (x : ℝ) :=
  s * factor A K p x * ((1+p.z/(2*A.R)) / Z A K p x - defect A K p x)

def orient (a : ℝ) := direction (A.W.eval (a ^ K))

theorem c_eq (h : (K : ℝ) = A.K) : A.c = coeff K := by simp only [Degree.Data.c, coeff, h]

theorem factor_eq (hK : 1 < K) (hc : (K : ℝ) = A.K) (ho : Odd K) {p : C} {x : ℝ}
    (hx : x ≠ 0) (hu : p.u ∈ Icc 0 1) :
    factor A K p x = xiT (coeff K) (T K p x) p.u := by
  have ht : T K p x ≠ 0 := path_ne_zero hK ho hx hu
  have he : T K p x * base (T K p x) p.u ^ (-1 / coeff K : ℝ) = x := xi_path hK ho x hu
  unfold factor N xiT
  rw [c_eq A K hc, show x / T K p x = base (T K p x) p.u ^ (-1 / coeff K : ℝ) by
    rw [div_eq_iff ht, mul_comm]; exact he.symm]

theorem regular {δ a : ℝ} (hd : δ ≤ 1) (hr : δ < A.R)
    (hK : 1 < K) (hc : (K : ℝ) = A.K) (ho : Odd K) (ha : a ≠ 0)
    (hE : ∀ t ∈ uIcc a (a ^ K), A.E.eval t ≠ 0)
    (hW : ∀ t ∈ uIcc a (a ^ K), 0 < s * A.W.eval t)
    (hZ : ∀ p ∈ box δ, 0 < s * Z A K p a) :
    Regular (coeffs s hd) (Z A K) a ∧ Regular (coeffs s hd) (F A K s) a ∧
    Regular (coeffs s hd) (G A K s) a ∧ Regular (coeffs s hd) (H A K s) a := by
  let Q := coeffs s hd
  have hu (p : C) (hp : p ∈ Q.domain) : p.u ∈ Icc 0 1 := hp.1.2.2.1
  have ht (p : C) (hp : p ∈ Q.domain) : T K p a ≠ 0 := path_ne_zero hK ho ha (hu p hp)
  have htm (p : C) (hp : p ∈ Q.domain) : T K p a ∈ uIcc a (a ^ K) := path_mem hK ho a (hu p hp)
  have hk : 0 < A.K := by rw [← hc]; exact_mod_cast (by omega : 0 < K)
  have hcoeff : 2 < A.c := by rw [c_eq A K hc]; exact two_lt_coeff hK
  have hcoeff' : 0 < A.c := by linarith
  have hz (p : C) (hp : p ∈ Q.domain) : Z A K p a ≠ 0 := right_ne_zero_of_mul (hZ p hp).ne'
  have hj (p : C) (hp : p ∈ Q.domain) : 0 < N A K p a := den_pos hcoeff (ht p hp) (hu p hp)
  have r : Regular Q (fun p _ => p.r) a := Regular.time continuous_fst.continuousOn
  have z : Regular Q (fun p _ => p.z) a := Regular.time continuous_snd.fst.continuousOn
  have u : Regular Q (fun p _ => p.u) a := Regular.time continuous_snd.snd.fst.continuousOn
  have y : Regular Q (fun p _ => p.y) a := Regular.time continuous_snd.snd.snd.fst.continuousOn
  have j : Regular Q (fun p _ => p.j) a := Regular.time continuous_snd.snd.snd.snd.fst.continuousOn
  have w : Regular Q (fun p _ => p.w) a := Regular.time continuous_snd.snd.snd.snd.snd.continuousOn
  have t : Regular Q (T K) a := by
    refine ⟨(path_continuousOn hK ho ha).comp u.cont hu,?_⟩
    obtain ⟨g,hg⟩ := Q.bounded_action u.cont
    have hh := Lift.path_acts hK ho ha g (fun i => (hg i).symm ▸ hu _ (Q.mem i))
    simpa only [T, hg] using hh
  have q : Regular Q (fun p x => Degree.gPrime A (T K p x)) a :=
    (t.poly A.U).div ((t.poly A.E).pow 2) (fun p hp => pow_ne_zero 2 (hE _ (htm p hp)))
  have ww : Regular Q (W A K) a := t.poly A.W
  have one : Regular Q (fun _ _ => 1) a := Regular.scalar 1
  have c : Regular Q (fun _ _ => A.c) a := Regular.scalar _
  have ss : Regular Q (fun _ _ => s) a := Regular.scalar s
  have zz : Regular Q (Z A K) a := ((one.sub y).mul ww).sub (y.mul q)
  have b : Regular Q (fun p x => base (T K p x) p.u) a := u.add ((one.sub u).mul (t.pow 2))
  have n : Regular Q (N A K) a :=
    (c.mul u).add (((Regular.scalar (A.c - 2)).mul (one.sub u)).mul (t.pow 2))
  have χ : Regular Q (factor A K) a :=
    ((Regular.state.div t ht).mul n).div (c.mul b)
      (fun p hp => (mul_pos hcoeff' (base_pos (ht p hp) (hu p hp))).ne')
  have l : Regular Q (defect A K) a := by
    refine (((j.mul t).mul (one.sub (t.pow 2))).mul (one.sub u)).div
      (n.mul (n.add ((r.pow 16).mul (one.sub u)))) ?_
    intro p hp
    have hn := hj p hp
    have hu' := sub_nonneg.mpr (hu p hp).2
    have hr' : 0 ≤ p.r := hp.1.1.1
    positivity
  have i : Regular Q (impulseDen A K) a := (one.sub w).add (w.mul ((ww.pow 2).add (r.pow 64)))
  have hi (p : C) (hp : p ∈ Q.domain) : 0 < impulseDen A K p a := by
    have hw : W A K p a ≠ 0 := right_ne_zero_of_mul (hW _ (htm p hp)).ne'
    have hw' : p.w ∈ Icc 0 1 := hp.1.2.2.2.2.2
    have h₁ := sub_nonneg.mpr hw'.2
    unfold impulseDen
    rcases hw'.1.eq_or_lt with h|h
    · rw [← h]; norm_num
    · positivity
  have hB : Regular Q (fun p x => Degree.B (atWidth A p.r) (T K p x) p.z) a := by
    refine ((r.pow 8).mul (t.poly A.S)).div
      ((Regular.scalar (2*A.K)).mul (((z.add (Regular.scalar (2*A.R))).pow 2).add ((r.pow 8).pow 2))) ?_
    intro p hp
    have h₀ : -δ ≤ p.z := hp.1.2.1.1
    have h₁ : 0 ≤ δ := hp.1.1.1.trans hp.1.1.2
    have h₂ : 0 < p.z + 2 * A.R := by linarith
    exact (mul_pos (mul_pos zero_lt_two hk)
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos h₂) (sq_nonneg _))).ne'
  have hD : Regular Q (fun p _ => 1+p.z/(2*A.R)) a :=
    Regular.time (continuous_const.add (continuous_snd.fst.div_const _)).continuousOn
  exact ⟨zz, (((ss.mul χ).mul (ww.pow 2)).mul (t.pow 2)).div (zz.mul i)
      (fun p hp => mul_ne_zero (hz p hp) (hi p hp).ne'),
    (((ss.neg.mul r).mul χ).mul hB).div zz hz, (ss.mul χ).mul ((hD.div zz hz).sub l)⟩

abbrev Crossing {δ : ℝ} (hd : δ ≤ 1) (a : ℝ) :=
  Patch (powerScale hd 30).main (powerScale hd 30).error
    (fun q => F A K s (params s q.1 q.2))
    (fun q => G A K s (params s q.1 q.2))
    (fun q => H A K s (params s q.1 q.2)) a

theorem exists_crossing {a : ℝ} (hR : 0 < A.R) (hK : 1 < K) (hc : (K : ℝ) = A.K)
    (ho : Odd K) (ha : a ≠ 0) (hq : 0 < s * -Degree.gPrime A a)
    (hE : ∀ t ∈ uIcc a (a ^ K), A.E.eval t ≠ 0)
    (hW : ∀ t ∈ uIcc a (a ^ K), 0 < s * A.W.eval t) :
    ∃ (δ : ℝ) (_ : 0 < δ) (hd : δ ≤ 1) (P : Crossing A K s hd a),
      ∀ᶠ p in 𝓝 (a,0,0), ∀ v, 0 < s * Z A K (params s v.1 v.2) (P.state p v) := by
  obtain ⟨δ',hd',hz'⟩ := sign_mixed A hK ho ha hq hE hW
  let δ := min δ' (min 1 (A.R / 2))
  have hp : 0 < δ := lt_min hd' (lt_min zero_lt_one (half_pos hR))
  have hd : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr : δ < A.R := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hR)
  have hz : ∀ p ∈ box δ, 0 < s * Z A K p a := fun p h =>
    hz' _ h.1.2.2.1 _ h.1.2.2.2.1 (h.2.trans (min_le_left _ _))
  obtain ⟨hZ,hF,hG,hH⟩ := regular A K s hd hr hK hc ho ha hE hW hz
  have he : Nonempty (Crossing A K s hd a) := exists_patch hF.acts hG.acts hH.acts
  obtain ⟨P⟩ := he
  refine ⟨δ,hp,hd,P,?_⟩
  have h := ((Regular.scalar s).mul hZ).positive hz
  exact (P.state_zero ▸ P.state_smooth.continuousAt.tendsto).eventually h

end Inner

namespace Inner

lemma impulseDen_eq (A : Degree.Data) (K : ℕ) (s r v x : ℝ) :
    impulseDen A K (params s r v) x =
      (v ^ 2 + W A K (params s r v) x ^ 2 + r ^ 64) * weight v := by
  change 1 - weight v + weight v * (_ + r ^ 64) = _
  rw [show 1 - weight v = v ^ 2 * weight v by unfold weight; field_simp; ring]
  ring

theorem limit_eq (A : Degree.Data) {K : ℕ} (hK : 1 < K) (hc : (K : ℝ) = A.K) (ho : Odd K)
    (a v x : ℝ) (hx : x ≠ 0) :
    F A K (orient A K a) (params (orient A K a) 0 v) x * weight v =
      centralField K A.W a v x := by
  let s := orient A K a
  let p := params s 0 v
  have hu : p.u = 0 := by simp [p, C.u, params, mix]
  have hy : p.y = 0 := by simp [p, C.y, params, mix]
  have ht : T K p x = x ^ K := by rw [T,hu,path_zero hK ho]
  have hw : W A K p x = A.W.eval (x ^ K) := by rw [W,ht]
  have hz : Z A K p x = W A K p x := by simp [Z,W,zMix,hy]
  have hh : factor A K p x = 1 / ((K : ℝ) * x ^ (K-1)) := by
    rw [factor_eq A K hK hc ho hx (by rw [hu]; simp),ht,hu,xiT_at_power hK ho hx]
  have hi : impulseDen A K p x = (v ^ 2 + W A K p x ^ 2) * weight v := by
    simpa only [zero_pow (by norm_num : 64 ≠ 0), add_zero] using impulseDen_eq A K s 0 v x
  change F A K s p x * weight v = (s / K * x ^ (K+1)) * impulse (A.W.eval (x ^ K)) v
  rw [F,hz,hi,hh,ht,hw,impulse]
  generalize A.W.eval (x ^ K) = w
  by_cases hw' : w = 0
  · simp [hw']
  have hkn : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hp : (x ^ K) ^ 2 = x ^ (K-1) * x ^ (K+1) := by
    rw [← pow_mul, ← pow_add, show K * 2 = K-1+(K+1) by omega]
  rw [hp]
  field_simp [(weight_pos v).ne']

end Inner

end Sextic.Passage
