module

public import Sextic.LocalBranch
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic

@[expose] public section

/-! Smooth divided differences along the second coordinate of a rational map. -/
noncomputable section
open Set Filter Topology
namespace Sextic.Turning
abbrev Point := ℝ × ℝ
abbrev Triple := ℝ × ℝ × ℝ

def left (q : Triple) : Point := (q.1,q.2.1)
def right (q : Triple) : Point := (q.1,q.2.2)
def diag (p : Point) : Triple := (p.1,p.2,p.2)

def Secant (F : Point → ℝ) (p : Point) : Prop :=
  ContDiffAt ℝ ⊤ F p ∧ ∃ H : Triple → ℝ, ContDiffAt ℝ ⊤ H (diag p) ∧
    ∀ᶠ q in 𝓝 (diag p), F (left q) - F (right q) = (q.2.1-q.2.2) * H q

variable {F G : Point → ℝ} {p : Point}

lemma smooth_left (h : ContDiffAt ℝ ⊤ F p) :
    ContDiffAt ℝ ⊤ (fun q => F (left q)) (diag p) :=
  h.comp (diag p) (contDiffAt_fst.prodMk contDiffAt_snd.fst)

lemma smooth_right (h : ContDiffAt ℝ ⊤ F p) :
    ContDiffAt ℝ ⊤ (fun q => F (right q)) (diag p) :=
  h.comp (diag p) (contDiffAt_fst.prodMk contDiffAt_snd.snd)

lemma Secant.exists_same (h : Secant F p) :
    ∃ H : Triple → ℝ, ContDiffAt ℝ ⊤ H (diag p) ∧
      H (diag p) = vertical F p ∧
      ∀ᶠ q in 𝓝 (diag p), F (left q) - F (right q) = (q.2.1-q.2.2) * H q := by
  rcases h with ⟨_,H,hH,he⟩
  let path : ℝ → Triple := fun t => (p.1,t,p.2)
  have hc : ContDiffAt ℝ ⊤ path p.2 := by unfold path; fun_prop
  have he' : (fun t => F (p.1,t)) =ᶠ[𝓝 p.2]
      (fun t => F p + (t-p.2)*H (path t)) := by
    filter_upwards [hc.continuousAt.tendsto.eventually he] with t ht
    change F (p.1,t) - F p = (t-p.2) * H (path t) at ht
    linarith
  have hd := (ContDiffAt.comp (f := path) p.2 hH hc).differentiableAt (by simp)
  have hd' := (((hasDerivAt_id' p.2).sub_const p.2).mul hd.hasDerivAt).const_add (F p)
  refine ⟨H,hH,?_,he⟩
  simpa [vertical, path, diag] using (hd'.congr_of_eventuallyEq he').deriv.symm

lemma secant_const (a : ℝ) : Secant (fun _ => a) p :=
  ⟨contDiffAt_const, fun _ => 0, contDiffAt_const, Eventually.of_forall (by simp)⟩
lemma secant_fst : Secant Prod.fst p :=
  ⟨contDiffAt_fst, fun _ => 0, contDiffAt_const, Eventually.of_forall (by simp [left, right])⟩
lemma secant_snd : Secant Prod.snd p :=
  ⟨contDiffAt_snd, fun _ => 1, contDiffAt_const, Eventually.of_forall (by simp [left, right])⟩

lemma Secant.add (hf : Secant F p) (hg : Secant G p) :
    Secant (fun q => F q + G q) p := by
  obtain ⟨hf,A,ha,hA⟩ := hf
  obtain ⟨hg,B,hb,hB⟩ := hg
  refine ⟨hf.add hg,fun q => A q + B q,ha.add hb,?_⟩
  filter_upwards [hA,hB] with q a b
  linear_combination a + b

lemma Secant.sub (hf : Secant F p) (hg : Secant G p) :
    Secant (fun q => F q - G q) p := by
  obtain ⟨hf,A,ha,hA⟩ := hf
  obtain ⟨hg,B,hb,hB⟩ := hg
  refine ⟨hf.sub hg,fun q => A q - B q,ha.sub hb,?_⟩
  filter_upwards [hA,hB] with q a b
  linear_combination a - b

lemma Secant.mul (hf : Secant F p) (hg : Secant G p) :
    Secant (fun q => F q * G q) p := by
  obtain ⟨hf,A,ha,hA⟩ := hf
  obtain ⟨hg,B,hb,hB⟩ := hg
  refine ⟨hf.mul hg,fun q => A q * G (left q) + F (right q) * B q,
    (ha.mul (smooth_left hg)).add ((smooth_right hf).mul hb),?_⟩
  filter_upwards [hA,hB] with q a b
  linear_combination G (left q) * a + F (right q) * b

lemma Secant.inv (hf : Secant F p) (hn : F p ≠ 0) :
    Secant (fun q => (F q)⁻¹) p := by
  obtain ⟨hf,A,ha,hA⟩ := hf
  have hl := smooth_left hf
  have hr := smooth_right hf
  refine ⟨hf.inv hn,fun q => -A q / (F (left q) * F (right q)),
    ha.neg.div (hl.mul hr) (mul_ne_zero hn hn),?_⟩
  filter_upwards [hA, hl.continuousAt.eventually_ne hn, hr.continuousAt.eventually_ne hn]
    with q h h₁ h₂
  field_simp
  linear_combination -h

lemma Secant.div (hf : Secant F p) (hg : Secant G p) (hn : G p ≠ 0) :
    Secant (fun q => F q / G q) p := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hn)

lemma Secant.pow (h : Secant F p) (n : ℕ) : Secant (fun q => F q ^ n) p := by
  induction n with
  | zero => simpa only [pow_zero] using (secant_const 1 (p := p))
  | succ n ih => simpa only [pow_succ] using ih.mul h

lemma secant_sum {ι : Type*} (s : Finset ι) (f : ι → Point → ℝ)
    (h : ∀ i, Secant (f i) p) : Secant (fun q => ∑ i ∈ s, f i q) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (secant_const 0 (p := p))
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

lemma secant_prod {ι : Type*} (s : Finset ι) (f : ι → Point → ℝ)
    (h : ∀ i, Secant (f i) p) : Secant (fun q => ∏ i ∈ s, f i q) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (secant_const 1 (p := p))
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

end Sextic.Turning
