import Extras.LowerAlternate
import Extras.LowerFaces

/-! Distinct equilibria in the open unit box about the turning line. -/
noncomputable section
open Set Filter Topology Hilbert16
namespace Sextic.Lower
open Degree

private theorem place {V : Field} {k : ℕ} {R : ℝ} {r s : Fin (k+1) → ℝ}
    (hr : StrictMono r) (hsize : ∀ i, |r i| < 1)
    (hs : ∀ i : Fin k, s i.castSucc * s i.succ < 0)
    (hside : ∀ j y, y ∈ Icc (-2*R-1) (-2*R+1) → 0 < -s j * velocity V ![r j, y] 1)
    (hbottom : ∀ t ∈ Icc (-1:ℝ) 1, velocity V ![t,-2*R-1] 0 < 0)
    (htop : ∀ t ∈ Icc (-1:ℝ) 1, 0 < velocity V ![t,-2*R+1] 0) :
    ∃ z : Fin k → Plane, Function.Injective z ∧
      ∀ i, |z i 0| < 1 ∧ |z i 1 + 2*R| < 1 ∧ velocity V (z i) = 0 := by
  classical
  have hc (j : Fin 2) : Continuous (fun q : ℝ × ℝ => velocity V ![q.1,q.2] j) :=
    (V j).continuous_eval.comp (pair_cont continuous_fst continuous_snd)
  have hz (i : Fin k) : ∃ x ∈ Ioo (r i.castSucc) (r i.succ),
      ∃ y ∈ Ioo (-2*R-1) (-2*R+1), velocity V ![x,y] = 0 := by
    let l := i.castSucc
    let u := i.succ
    let X := fun q : ℝ × ℝ => s l * velocity V ![q.1,q.2] 1
    let Y := fun q : ℝ × ℝ => velocity V ![q.1,q.2] 0
    have hX : Continuous X := continuous_const.mul (hc 1)
    have hh : s l * s u < 0 := hs i
    have hsub : Icc (r l) (r u) ⊆ Icc (-1:ℝ) 1 :=
      Icc_subset_Icc (abs_lt.mp (hsize l)).1.le (abs_lt.mp (hsize u)).2.le
    have hl (y) (hy : y ∈ Icc (-2*R-1) (-2*R+1)) : X (r l,y) < 0 := by
      have h := hside l y hy
      change s l * velocity V ![r l, y] 1 < 0
      rwa [neg_mul, neg_pos] at h
    have hu (y) (hy : y ∈ Icc (-2*R-1) (-2*R+1)) : 0 < X (r u,y) := by
      have h := hside u y hy
      change 0 < s l * velocity V ![r u, y] 1
      rw [neg_mul,neg_pos] at h
      have hh' := mul_pos_of_neg_of_neg hh h
      rw [show s l * s u * (s u * velocity V ![r u,y] 1) =
        s u^2 * (s l * velocity V ![r u,y] 1) by ring] at hh'
      exact (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero (right_ne_zero_of_mul hh.ne))).mp hh'
    obtain ⟨x,hx,y,hy,hx',hy'⟩ := rectangle hX (show Continuous Y from hc 0)
      (hr (Fin.castSucc_lt_succ i)).le (by linarith : -2*R-1 ≤ -2*R+1) hl hu
      (fun x hx => hbottom x (hsub hx)) (fun x hx => htop x (hsub hx))
    have he : velocity V ![x,y] 1 = 0 := (mul_eq_zero.mp hx').resolve_left (left_ne_zero_of_mul hh.ne)
    refine ⟨x,hx,y,hy,?_⟩
    funext j
    fin_cases j
    · exact hy'
    · exact he
  choose x hx y hy hxy using hz
  have hmono : StrictMono x := by
    intro i j hij
    have h : i.succ ≤ j.castSucc := hij
    exact (hx i).2.trans ((hr.monotone h).trans_lt (hx j).1)
  refine ⟨fun i => ![x i,y i],fun i j h => hmono.injective (congrFun h 0),fun i => ?_⟩
  have ha := (abs_lt.mp (hsize i.castSucc)).1
  have hb := (abs_lt.mp (hsize i.succ)).2
  have hd : |y i+2*R| < 1 := abs_lt.mpr (by constructor <;> linarith [(hy i).1,(hy i).2])
  exact ⟨abs_lt.mpr ⟨ha.trans (hx i).1,(hx i).2.trans hb⟩,hd,hxy i⟩

/-- After the same two small parameters and then the polynomial
approximation, the equilibria remain separated by their abscissas. -/
theorem points {m K : ℕ} {a : Spectrum m K} (hroot : roots a)
    (v : Turning.Far a.u) (P : Polynomial ℝ) (h : ℝ)
    (hR : 1 < Turning.radius a.u h) (hK : 3 ≤ K) (b n : ℕ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), 0 < p.1 → ∀ᶠ κ : ℝ in 𝓝 0,
      ∃ z : Fin (3*m-3) → Plane, Function.Injective z ∧
        ∀ i, |z i 0| < 1 ∧ |z i 1 + 2 * Turning.radius a.u h| < 1 ∧
          velocity (exactPullback (Passage.perturbed (a.data v P h) p.1 p.2) b n κ) (z i) = 0 := by
  obtain ⟨r,hr,hpos,hopp⟩ := alternating hroot
  let A := a.data v P h
  have hA := a.data_regular v P h (zero_lt_one.trans hR) (by omega)
  filter_upwards [horizontal hA hR 1 (Or.inl rfl) b n,
    horizontal hA hR (-1) (Or.inr rfl) b n] with p ht hb hp
  let D := Passage.perturbed A p.1 p.2
  have he (x) : gPrime D x = deriv a.u.gReal x := (a.data_prime v P h x).symm
  have hw (j) : 0 < -gPrime D (r j) * D.W.eval (r j) := by
    rw [he]; exact (hpos j).2
  have hd : D.regular := perturbed_regular hA hp p.2
  have hside := eventually_all.mpr (fun j => side hd (hw j) b n)
  filter_upwards [ht,hb,hside] with κ ht hb hs
  apply place (s := deriv a.u.gReal ∘ r) hr (fun j => (hpos j).1) hopp
  · intro j y hy
    have h' := hs j y hy
    rw [he] at h'
    exact h'
  · intro t hx
    have h' := hb t hx
    rw [neg_one_mul,neg_pos,←sub_eq_add_neg] at h'
    exact h'
  · intro t hx
    simpa only [one_mul] using ht t hx

end Sextic.Lower
