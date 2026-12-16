import Extras.ResidueRectangle
import Sextic.LocalBranch

/-! Persistence of distinct transverse intersections under the deformation.
The inverse function argument is the vector-valued analogue of
`Sextic.local_branch`. -/

noncomputable section
namespace Sextic.Residue
open Filter Topology

def Transverse (F G : Equation) (p : Pair) : Prop :=
  system F G p = 0 ∧ Function.Injective (fderiv ℂ (system F G) p)

theorem smooth_eval (p : Equation) :
    ContDiff ℂ ⊤ (fun z : Pair => MvPolynomial.eval (xy z) p) := by
  simp only [MvPolynomial.eval_eq', Fin.prod_univ_two, xy, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul ((contDiff_fst.pow _).mul (contDiff_snd.pow _))

theorem smooth_system (F G : Equation) : ContDiff ℂ ⊤ (system F G) :=
  (smooth_eval F).prodMk (smooth_eval G)

private theorem smooth_deform (F G : Equation) :
    ContDiff ℂ ⊤ (fun q : ℂ × Pair => MvPolynomial.eval (xy q.2) (deform F G q.1)) := by
  simp only [deform, map_add, map_mul, MvPolynomial.eval_C]
  exact ((contDiff_const.sub contDiff_fst).mul ((smooth_eval F).comp contDiff_snd)).add
    (contDiff_fst.mul ((smooth_eval G).comp contDiff_snd))

theorem transverse_persists {F G : Equation} (H I : Equation) {p : Pair}
    (hp : Transverse F G p) :
    ∃ z : ℂ → Pair, ContinuousAt z 0 ∧ z 0 = p ∧
      ∀ᶠ t in 𝓝 0, system (deform F H t) (deform G I t) (z t) = 0 := by
  let V (q : ℂ × Pair) := system (deform F H q.1) (deform G I q.1) q.2
  let W (q : ℂ × Pair) := (q.1, V q)
  have hV : ContDiff ℂ ⊤ V := (smooth_deform F H).prodMk (smooth_deform G I)
  have hW : ContDiffAt ℂ ⊤ W (0,p) := (contDiff_fst.prodMk hV).contDiffAt
  have hz : W (0,p) = (0,0) := by simp [W,V,hp.1]
  let L := (ContinuousLinearMap.fst ℂ ℂ Pair).prod (fderiv ℂ V (0,p))
  have hv : HasFDerivAt V (fderiv ℂ V (0,p)) (0,p) :=
    (hV.differentiable (by simp) _).hasFDerivAt
  have heq (y : Pair) : fderiv ℂ (system F G) p y = fderiv ℂ V (0,p) (0,y) := by
    have h := hv.comp p ((hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) p).prodMk (hasFDerivAt_id p))
    have hid : V ∘ Prod.mk 0 = system F G := by
      funext q
      simp [V]
    rw [hid] at h
    rw [h.fderiv]
    rfl
  have hzero (q : ℂ × Pair) (h : L q = 0) : q = 0 := by
    rcases q with ⟨a,b⟩
    have ha : a = 0 := congrArg Prod.fst h
    subst a
    have hb : fderiv ℂ V (0,p) (0,b) = 0 := congrArg Prod.snd h
    rw [← heq] at hb
    have hb' : b = 0 := hp.2 (hb.trans (map_zero _).symm)
    rw [hb']
    rfl
  have hi : Function.Injective L := by
    intro q r he
    exact sub_eq_zero.mp (hzero (q-r) (by rw [map_sub, he, sub_self]))
  let E := (LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv
  have hE : HasFDerivAt W (E : _ →L[ℂ] _) (0,p) := hasFDerivAt_fst.prodMk hv
  let J := hW.localInverse hE le_top
  have hJ := (hW.to_localInverse hE le_top).continuousAt
  have hJp : J (W (0,p)) = (0,p) := hW.localInverse_apply_image hE le_top
  have hright : ∀ᶠ q in 𝓝 (W (0,p)), W (J q) = q :=
    (hW.hasStrictFDerivAt' hE le_top).eventually_right_inverse
  change ContinuousAt J _ at hJ
  rw [hz] at hJ hJp hright
  have hv' : ContinuousAt (fun t : ℂ => (t,(0:Pair))) 0 := continuousAt_id.prodMk continuousAt_const
  refine ⟨fun t => (J (t,0)).2, (hJ.comp_of_eq hv' rfl).snd, congrArg Prod.snd hJp, ?_⟩
  filter_upwards [hv'.tendsto.eventually hright] with t ht
  have he₁ : (J (t,0)).1 = t := congrArg Prod.fst ht
  have he₂ : V (J (t,0)) = 0 := congrArg Prod.snd ht
  simpa only [V, he₁] using he₂

theorem simultaneous {r : ℕ} {F G : Equation} (H I : Equation) {p : Fin r → Pair}
    (hi : Function.Injective p) (hp : ∀ i, Transverse F G (p i)) :
    ∀ᶠ t in 𝓝 0, ∃ q : Fin r → Pair, Function.Injective q ∧
      ∀ i, system (deform F H t) (deform G I t) (q i) = 0 := by
  choose z hz hz0 he using fun i => transverse_persists H I (hp i)
  have he' := eventually_all.mpr he
  have hd (i j : Fin r) : ∀ᶠ t in 𝓝 0, z i t = z j t → i = j := by
    by_cases h : i = j
    · exact Eventually.of_forall (fun _ _ => h)
    have hne : z i 0 - z j 0 ≠ 0 := by rw [hz0, hz0]; exact sub_ne_zero.mpr (hi.ne h)
    filter_upwards [((hz i).sub (hz j)).eventually_ne hne] with t ht heq
    exact False.elim (ht (sub_eq_zero.mpr heq))
  filter_upwards [he', eventually_all.mpr (fun i => eventually_all.mpr (hd i))] with t h h'
  exact ⟨fun i => z i t, h', h⟩

end Sextic.Residue
