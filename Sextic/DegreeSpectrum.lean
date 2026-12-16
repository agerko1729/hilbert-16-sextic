module

public import Sextic.Spectrum

@[expose] public section

/-! Counting distinct roots exhausts the complex fibre, including multiplicities. -/

noncomputable section

namespace Sextic.Scales

open Trace Function

variable {m : ℕ} (u : Scales m)

theorem val_E_ne {z : ℂ} (h : ∀ j, z^2 + u.p2 j ≠ 0) : val u.E z ≠ 0 := by
  simp only [val, E, Polynomial.eval₂_finsetProd, poleFactor, Polynomial.eval₂_add,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => h i)

theorem exhaust {ι : Type*} [Fintype ι] (hL : ∀ i, 0 < u.L i)
    (hp : ∀ i, 0 < u.p2 i) (hi : Injective u.p2) {w : ℂ} {s : ℝ}
    (hw : 0 < w.im) (hg : u.g w = s) (hne : ∀ j, w^2 + u.p2 j ≠ 0)
    (r : ι → ℝ) (hc : Fintype.card ι + 2 = 3*m) (hr : Injective r)
    (hz : ∀ j, u.gReal (r j) = s) :
    (pencil u.N u.E s).roots = w ::ₘ (starRingEnd ℂ w) ::ₘ
      ((Finset.univ.val.map r).map Complex.ofReal) ∧
    (∀ a, u.gReal a = s → ∃ j, r j = a) ∧
    ∀ K P, u.CompleteTrace K P → u.realSum K s - P.eval s =
      -2 * (w^(K+1) * deriv u.g w).re := by
  classical
  have hm : 0 < m := by omega
  have hl (i : Fin m) := (hL i).ne'
  let S := (pencil u.N u.E s).roots
  let R := (Finset.univ.val.map r).map Complex.ofReal
  let v := starRingEnd ℂ w
  have hv : v.im < 0 := by simpa [v] using hw
  have hnot {z : ℂ} (h : z.im ≠ 0) : z ∉ R := by
    intro hx
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hx
    exact h (Complex.ofReal_im _)
  have hnod : (w ::ₘ v ::ₘ R).Nodup := by
    have hd : R.Nodup := (Finset.univ.nodup.map hr).map Complex.ofReal_injective
    have hwv : w ≠ v := fun h => by rw [h] at hw; linarith
    simp [hwv, hnot hw.ne', hnot hv.ne, hd]
  have he := u.val_E_ne hne
  have hin (t : ℂ) := u.mem_pencil_roots_iff hm hl hp hi s t
  have hwS : w ∈ S := (hin _).mpr ⟨he,hg⟩
  have hvS : v ∈ S := by
    have he' : val u.E v ≠ 0 := by simpa [v] using he
    apply (hin _).mpr
    refine ⟨he',?_⟩
    rw [u.g_eq_div he']
    rw [u.g_eq_div he] at hg
    simpa [v, map_div₀] using congrArg (starRingEnd ℂ) hg
  have hreal (a : ℝ) (ha : u.gReal a = s) : (a : ℂ) ∈ S :=
    (hin _).mpr ⟨by simpa using (u.E_pos hp a).ne', by rw [g_ofReal,ha]⟩
  have hsub : w ::ₘ v ::ₘ R ≤ S := (Multiset.le_iff_subset hnod).mpr (by
    intro t ht
    simp only [Multiset.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · exact hwS
    · exact hvS
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp ht
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    exact hreal _ (hz i))
  have hlt : u.E.natDegree < u.N.natDegree := by rw [E_degree, N_degree _ hm hl]; omega
  have hcnt : S.card ≤ (w ::ₘ v ::ₘ R).card := by
    have h := Polynomial.card_roots' (pencil u.N u.E s)
    rw [pencil_degree hlt, u.N_degree hm hl, ← hc] at h
    simpa [R, S, ← Finset.card_def] using h
  have heq := (Multiset.eq_of_le_of_card_le hsub hcnt).symm
  refine ⟨heq, ?_, ?_⟩
  · intro a ha
    have h := hreal a ha
    rw [heq, Multiset.mem_cons, Multiset.mem_cons] at h
    rcases h with h | h | h
    · rw [← h, Complex.ofReal_im] at hw
      exact (lt_irrefl _ hw).elim
    · rw [← h, Complex.ofReal_im] at hv
      exact (lt_irrefl _ hv).elim
    obtain ⟨x,hx,he'⟩ := Multiset.mem_map.mp h
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hx
    exact ⟨j,Complex.ofReal_injective he'⟩
  · intro K P hP
    rw [realSum, u.realRoots_pair hw.ne' heq, u.omitted_pair hp hP heq, measure_eq _ _ he,
      mul_comm (deriv u.g w)]

end Sextic.Scales
