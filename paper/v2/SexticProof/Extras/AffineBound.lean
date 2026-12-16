import Extras.Coprime
import Extras.Interpolation
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Rank count for intersections off common curve components

In a large square of coefficients, the translates of two relatively
prime equations have only the usual principal syzygies. Evaluation at
distinct points is onto by elementary interpolation.
-/
noncomputable section
namespace Sextic.Residue
open MvPolynomial
open Degree (Exponent)

namespace Dimensions

abbrev Cap := Fin 2 → ℕ
abbrev deg (p : Equation) : Cap := fun i => p.degreeOf i
def grid (a : Cap) : Set Exponent := {s | ∀ i, s i ≤ a i}
def R (a : Cap) := restrictSupport ℂ (grid a)

def coord (a : Cap) : grid a ≃ Fin (a 0 + 1) × Fin (a 1 + 1) where
  toFun s := (⟨s.val 0,Nat.lt_succ_of_le (s.property 0)⟩,⟨s.val 1,Nat.lt_succ_of_le (s.property 1)⟩)
  invFun j := ⟨Finsupp.single 0 j.1.val + Finsupp.single 1 j.2.val, by
    intro i
    fin_cases i
    · simpa using (Nat.le_of_lt_succ j.1.isLt)
    · simpa using (Nat.le_of_lt_succ j.2.isLt)⟩
  left_inv s := by ext i; fin_cases i <;> simp
  right_inv j := by ext <;> simp

private instance (a : Cap) : Fintype (grid a) := Fintype.ofEquiv _ (coord a).symm
instance (a : Cap) : Module.Finite ℂ (R a) :=
  Module.Finite.of_basis (basisRestrictSupport ℂ (grid a))

theorem dim (a : Cap) : Module.finrank ℂ (R a) = (a 0+1)*(a 1+1) := by
  unfold R
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℂ (grid a)), Fintype.card_congr (coord a)]
  simp

theorem mem {P : Equation} {a : Cap} : P ∈ R a ↔ deg P ≤ a := by
  rw [R,restrictSupport,Finsupp.mem_supported]
  change (∀ s ∈ P.support, ∀ i, s i ≤ a i) ↔ ∀ i, P.degreeOf i ≤ a i
  simp only [degreeOf_eq_sup,Finset.sup_le_iff]
  tauto

def times {a b : Cap} (F : Equation) (h : deg F + a ≤ b) : R a →ₗ[ℂ] R b where
  toFun u := ⟨F*u.val,mem.mpr fun i =>
    (degreeOf_mul_le ..).trans ((Nat.add_le_add_left (mem.mp u.property i) _).trans (h i))⟩
  map_add' _ _ := Subtype.ext (mul_add ..)
  map_smul' _ _ := Subtype.ext (mul_smul_comm ..)

def values {L : ℕ} (x : Fin (L+1) → Fin 2 → ℂ) (a : Cap) : R a →ₗ[ℂ] (Fin (L+1) → ℂ) where
  toFun p := fun i => eval (x i) p.val
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := by ext; simp [smul_eq_C_mul]

theorem onto {L : ℕ} (x : Fin (L+1) → Fin 2 → ℂ) (hx : Function.Injective x)
    {a : Cap} (ha : ∀ i, L ≤ a i) : Function.Surjective (values x a) := by
  classical
  choose p hp he hz using Interpolation.separate x hx
  let P (j : Fin (L+1)) : R a :=
    ⟨p j, mem.mpr fun i => (degreeOf_le_totalDegree _ _).trans ((hp j).trans (ha i))⟩
  intro v
  refine ⟨∑ j, (v j / eval (x j) (p j)) • P j,?_⟩
  rw [map_sum]
  ext i
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  change (∑ j, v j / eval (x j) (p j) * eval (x i) (p j)) = v i
  rw [Finset.sum_eq_single i]
  · exact div_mul_cancel₀ _ (he i)
  · intro j _ hj; rw [hz j i (Ne.symm hj),mul_zero]
  · simp

/-- Rank-nullity applied twice, with the syzygy space controlled by
divisibility. An asymmetric rectangle avoids truncated subtraction. -/
theorem rank_bound {L : ℕ} (x : Fin (L+1) → Fin 2 → ℂ)
    (hinj : Function.Injective x) (F G : Equation) (hF : F ≠ 0)
    (hrel : IsRelPrime F G) (hz : ∀ j, eval (x j) F = 0 ∧ eval (x j) G = 0) :
    L+1 ≤ deg F 0 * deg G 1 + deg F 1 * deg G 0 := by
  let a : Cap := fun _ => L
  let f := deg F + a
  let g := deg G + a
  let t := deg F + g
  have ht : deg G + f ≤ t := by dsimp [t,f,g]; rw [add_left_comm]
  let U : R g × R f →ₗ[ℂ] R t := (times F le_rfl).coprod (times G ht)
  let H : R a →ₗ[ℂ] R g × R f := (-(times G le_rfl)).prod (times F le_rfl)
  let V := values x t
  have hV : LinearMap.range V = ⊤ :=
    LinearMap.range_eq_top.mpr (onto x (a:=t) hinj (by intro i; dsimp [t,g,a]; omega))
  have hU : LinearMap.range U ≤ LinearMap.ker V := by
    rintro y ⟨⟨w,z⟩,rfl⟩
    change V (U (w,z)) = 0
    funext j
    change eval (x j) (F*w.val + G*z.val) = 0
    rw [map_add,map_mul,map_mul,(hz j).1,(hz j).2,zero_mul,zero_mul,add_zero]
  have hH : LinearMap.ker U ≤ LinearMap.range H := by
    rintro ⟨w,z⟩ hu
    have hu' := congrArg Subtype.val (show U (w,z) = 0 from hu)
    change F*w.val + G*z.val = 0 at hu'
    have hd : F ∣ G*z.val := ⟨-w.val,by rw [mul_neg]; exact eq_neg_of_add_eq_zero_right hu'⟩
    obtain ⟨p,hp⟩ := hrel.dvd_of_dvd_mul_left hd
    have hw : -(G*p) = w.val := by
      apply mul_left_cancel₀ hF
      rw [hp] at hu'
      linear_combination -hu'
    have ha : p ∈ R a := by
      by_cases hn : p = 0
      · rw [hn]; exact (R a).zero_mem
      apply mem.mpr
      intro i
      have hh := mem.mp z.property i
      change z.val.degreeOf i ≤ F.degreeOf i + a i at hh
      rw [hp,degree_mul i hF hn] at hh
      exact Nat.le_of_add_le_add_left hh
    exact ⟨⟨p,ha⟩,Prod.ext (Subtype.ext hw) (Subtype.ext hp.symm)⟩
  have hv := LinearMap.finrank_range_add_finrank_ker V
  rw [hV,finrank_top,Module.finrank_pi,Fintype.card_fin] at hv
  have hu := LinearMap.finrank_range_add_finrank_ker U
  rw [Module.finrank_prod] at hu
  have hu' := Submodule.finrank_mono hU
  have hh := (Submodule.finrank_mono hH).trans H.finrank_range_le
  have dimid :
      Module.finrank ℂ (R t) + Module.finrank ℂ (R a) =
      Module.finrank ℂ (R g) + Module.finrank ℂ (R f) + deg F 0*deg G 1 + deg F 1*deg G 0 := by
    simp only [dim,t,f,g,Pi.add_apply]
    ring
  omega

end Dimensions

/-- Distinct affine intersections after discarding all common components. -/
theorem offCommon_bound {F G : Equation} {d e : ℕ} (hf : Bidegree F d) (hg : Bidegree G e) :
    {p | OffCommon F G p}.encard ≤ (2*d*e : ℕ) := by
  obtain ⟨A,B,ha,_,hrel,hA,hB,hsub⟩ := remove_common hf hg
  apply Interpolation.encard_bound
  intro x hxi hx
  have hxy : Function.Injective xy := fun _ _ h => Prod.ext (congrFun h 0) (congrFun h 1)
  have hz (j) : eval (xy (x j)) A = 0 ∧ eval (xy (x j)) B = 0 := by
    have he := hsub (x j) (hx j)
    exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  have h := Dimensions.rank_bound (xy ∘ x) (hxy.comp hxi) A B ha hrel hz
  have ht := h.trans (Nat.add_le_add (Nat.mul_le_mul (hA 0) (hB 1)) (Nat.mul_le_mul (hA 1) (hB 0)))
  rw [show d*e+d*e = 2*d*e by ring] at ht
  omega
end Sextic.Residue
