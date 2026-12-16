import Extras.Residue
import Sextic.DegreeSpectrum
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Regularity and continuation at a one-pair fibre

No inverse branches are assumed. The multiset of complex roots of the
pencil consists of the distinct real roots and one nonreal conjugate
pair. Every root is therefore simple.
-/

noncomputable section
namespace Sextic.Residue
open Filter Topology Polynomial
open Trace (val pencil)

variable {m : ℕ} (u : Scales m)

def OnePair (s : ℝ) (w : ℂ) : Prop :=
  0 < w.im ∧ (u.realRoots s).Nodup ∧
    (pencil u.N u.E s).roots =
      w ::ₘ (starRingEnd ℂ w) ::ₘ (u.realRoots s).map Complex.ofReal

lemma OnePair.nodup {s : ℝ} {w : ℂ} (h : OnePair u s w) :
    (pencil u.N u.E s).roots.Nodup := by
  rw [h.2.2]
  have he := h.1
  have hn (v : ℂ) (hv : v.im ≠ 0) : v ∉ (u.realRoots s).map Complex.ofReal := by
    intro hv'
    obtain ⟨t,_,rfl⟩ := Multiset.mem_map.mp hv'
    exact hv (Complex.ofReal_im _)
  have hc : (starRingEnd ℂ w).im < 0 := by simpa using he
  have hd : w ≠ starRingEnd ℂ w := fun h' => by rw [h'] at he; linarith
  simp [hd, hn _ he.ne', hn _ hc.ne, h.2.1.map Complex.ofReal_injective]

lemma OnePair.card {s : ℝ} {w : ℂ} (h : OnePair u s w) (hm : 0 < m)
    (hl : ∀ i, u.L i ≠ 0) : (u.realRoots s).card + 2 = 3*m := by
  have hdeg : u.E.natDegree < u.N.natDegree := by rw [u.N_degree hm hl, u.E_degree]; omega
  have hcard : (pencil u.N u.E s).roots.card = (pencil u.N u.E s).natDegree :=
    splits_iff_card_roots.mp (IsAlgClosed.splits _)
  rw [Trace.pencil_degree hdeg, u.N_degree hm hl, h.2.2] at hcard
  simpa using hcard

private lemma simple_regular {s z : ℂ} (hE : val u.E z ≠ 0) (hg : u.g z = s)
    (hnd : (pencil u.N u.E s).roots.Nodup) (hz : z ∈ (pencil u.N u.E s).roots) :
    deriv u.g z ≠ 0 := by
  let p := pencil u.N u.E s
  have hp : p ≠ 0 := by
    intro h
    change z ∈ p.roots at hz
    simp [h] at hz
  have hpr : p.derivative.eval z ≠ 0 := by
    intro h
    have hlt := (one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨(mem_roots hp).mp hz,h⟩
    have hn := Multiset.count_eq_one_of_mem hnd hz
    rw [count_roots] at hn
    exact (ne_of_gt hlt) hn
  have he : val u.N z = s * val u.E z := by
    rw [← hg, u.g_eq_div hE, div_mul_cancel₀ _ hE]
  have hder : p.derivative.eval z = val u.N.derivative z - s * val u.E.derivative z := by
    simp [p, pencil, val, eval_map]
  have hnum : val u.U z = p.derivative.eval z * val u.E z := by
    rw [hder]
    simp only [Scales.U, val, eval₂_sub, eval₂_mul]
    change val u.N.derivative z * val u.E z - val u.N z * val u.E.derivative z = _
    rw [he]
    ring
  rw [(u.g_hasDerivAt hE).deriv,hnum]
  exact div_ne_zero (mul_ne_zero hpr hE) (pow_ne_zero _ hE)

lemma OnePair.regular {s : ℝ} {w : ℂ} (h : OnePair u s w) (hm : 0 < m)
    (hl : ∀ i, u.L i ≠ 0) (hp : ∀ i, 0 < u.p2 i) (hd : Function.Injective u.p2) :
    val u.E w ≠ 0 ∧ u.g w = (s:ℂ) ∧ deriv u.g w ≠ 0 ∧
      ∀ t ∈ u.realRoots s, u.gReal t = s ∧ deriv u.gReal t ≠ 0 := by
  have H (z : ℂ) (hz : z ∈ (pencil u.N u.E s).roots) :
      val u.E z ≠ 0 ∧ u.g z = (s:ℂ) ∧ deriv u.g z ≠ 0 := by
    obtain ⟨hE,hg⟩ := (u.mem_pencil_roots_iff hm hl hp hd s z).mp hz
    exact ⟨hE,hg,simple_regular u hE hg (h.nodup u) hz⟩
  obtain ⟨hE,hg,hreg⟩ := H w (by rw [h.2.2]; simp)
  refine ⟨hE,hg,hreg,?_⟩
  intro t ht
  have htz : (t:ℂ) ∈ (pencil u.N u.E s).roots := by
    rw [h.2.2, Multiset.mem_cons, Multiset.mem_cons]
    exact Or.inr (Or.inr (Multiset.mem_map.mpr ⟨t,ht,rfl⟩))
  obtain ⟨hEt,hgt,hr⟩ := H t htz
  rw [u.g_ofReal] at hgt
  refine ⟨Complex.ofReal_injective hgt,?_⟩
  rw [(u.g_hasDerivAt hEt).deriv] at hr
  rw [(u.gReal_hasDerivAt hp t).deriv]
  simpa only [Scales.val_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_div,
    Complex.ofReal_ne_zero] using hr

end Sextic.Residue
