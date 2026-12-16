module

public import Sextic.Assembly
public import Sextic.Shared

@[expose] public section

/-!
# Adjustment to exact degree

In physical coordinates add `κ² X₀ⁿ` to the vertical component. The
pullback adds just `κ X₀ⁿ` and remains a polynomial family at `κ = 0`.
This lets the same compact first-return argument choose the positive
parameter for both the shear and the degree adjustment.
-/

noncomputable section
open Set Filter Topology Hilbert16
namespace Sextic
namespace Degree

def addVertical (V : Field) (n : ℕ) (r : ℝ) : Field :=
  ![V 0, V 1 + MvPolynomial.C r * MvPolynomial.X 0 ^ n]

def exactPhysical (a : Data) (b n : ℕ) (κ : ℝ) : Field :=
  addVertical (physicalField a b κ) n (κ ^ 2)

def exactPullback (a : Data) (b n : ℕ) (κ : ℝ) : Field :=
  addVertical (approxField a b κ) n κ

variable {a : Data} {b n : ℕ} {κ : ℝ}

theorem exactPullback_zero (a : Data) (b n : ℕ) : exactPullback a b n 0 = approxField a b 0 := by
  funext i
  fin_cases i <;> simp [exactPullback, addVertical]

private theorem addVertical_degree (V : Field) (hold : ∀ i, (V i).totalDegree < n) (hk : κ ≠ 0) :
    DegreeLE (addVertical V n κ) n ∧ (addVertical V n κ 1).totalDegree = n := by
  have hm : (MvPolynomial.C κ * MvPolynomial.X (0 : Fin 2) ^ n).totalDegree = n := by
    rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.totalDegree_monomial _ hk]
    simp
  have h₁ : (addVertical V n κ 1).totalDegree = n :=
    (MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt ((hold 1).trans_eq hm.symm)).trans hm
  refine ⟨?_, h₁⟩
  intro i
  fin_cases i
  · exact (hold 0).le
  · exact h₁.le

theorem exactPhysical_degree (hb : 2 ≤ b) (ha : a.bounded (b ^ 2)) (hbn : 29 * b ≤ n)
    (hk : κ ≠ 0) : DegreeLE (exactPhysical a b n κ) n ∧ (exactPhysical a b n κ 1).totalDegree = n := by
  have hsmall : 29 * b - 1 < n := by omega
  exact addVertical_degree (physicalField a b κ)
    (fun i => (physicalField_degree hb a ha κ i).trans_lt hsmall) (pow_ne_zero 2 hk)

private theorem vel_addVertical (V : Field) (n : ℕ) (r : ℝ) (x : Plane) :
    velocity (addVertical V n r) x = velocity V x + ![0, r * x 0 ^ n] := by
  funext i
  fin_cases i <;> simp [velocity, addVertical]

theorem exactPhysical_velocity (hk : κ ≠ 0) (x : Plane) :
    velocity (exactPhysical a b n κ) (shear b κ x) =
      push b κ x (velocity (exactPullback a b n κ) x) := by
  rw [exactPhysical, exactPullback, vel_addVertical, vel_addVertical, physical_velocity _ _ hk]
  funext i
  fin_cases i
  · simp [push]
  · simp [push, shear]
    ring

theorem exact_hit {cut r s T : ℝ} {z : ℝ → Plane} (hb : b ≠ 0) (hk : 0 < κ)
    (h : Hit (exactPullback a b n κ) cut r s T z) :
    Hit (exactPhysical a b n κ) (κ * cut) (κ * r) (κ * s) T (shear b κ ∘ z) := by
  refine ⟨mul_lt_mul_of_pos_left h.incoming hk, mul_lt_mul_of_pos_left h.outgoing hk,
    ?_, h.positive, ?_, ?_, ?_, ?_⟩
  · rw [← Shared.shear_point hb, exactPhysical_velocity hk.ne']
    exact h.transverse
  · rw [Function.comp_apply, h.start, Shared.shear_point hb]
  · rw [Function.comp_apply, h.finish, Shared.shear_point hb]
  · intro t ht
    rw [Function.comp_apply, exactPhysical_velocity hk.ne']
    exact hasDerivAt_shear (h.ode t ht) b κ
  · intro t ht u hu he
    have hu' : u / κ < cut := (div_lt_iff₀ hk).mpr (by rwa [mul_comm])
    apply h.first t ht (u / κ) hu'
    have he' := congrArg (inverse b κ) he
    rwa [Function.comp_apply, inverse_shear _ hk.ne', Shared.inverse_point hb] at he'

theorem exact_hyperbolic {cut r : ℝ} {P : ℝ → ℝ} (hb : b ≠ 0) (hk : 0 < κ)
    (h : HyperbolicAt (exactPullback a b n κ) cut P r) :
    HyperbolicAt (exactPhysical a b n κ) (κ * cut) (Shared.scaled κ P) (κ * r) ∧
      deriv (Shared.scaled κ P) (κ * r) = deriv P r := by
  obtain ⟨hfix, v, hd, hv, hret⟩ := h
  have hd' := Shared.scaled_derivative hk.ne' hd
  have he : κ * r / κ = r := by field_simp
  have ht : Tendsto (fun x => x / κ) (𝓝 (κ * r)) (𝓝 r) := by
    simpa only [id_eq, he] using (continuous_id.div_const κ).tendsto (κ * r)
  refine ⟨⟨by rw [Shared.scaled, he, hfix], v, hd', hv, ?_⟩, hd'.deriv.trans hd.deriv.symm⟩
  filter_upwards [ht.eventually hret] with x hx
  obtain ⟨T, z, hz⟩ := hx
  refine ⟨T, shear b κ ∘ z, ?_⟩
  simpa only [mul_div_cancel₀ _ hk.ne', Shared.scaled] using exact_hit hb hk hz

open Hilbert16.LocalFlow Hilbert16.Continuation

private def abscissa : Curve →L[ℝ] ScalarCurve :=
  (ContinuousLinearMap.proj 0 : Plane →L[ℝ] ℝ).compLeftContinuous ℝ I

private def liftVertical : ScalarCurve →L[ℝ] Curve :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 1 1 : Plane)).compLeftContinuous ℝ I

private def exactFamily (a : Data) (b n : ℕ) : Family (State ℝ) where
  start := ContinuousLinearMap.fst ℝ Plane ℝ
  v w := velocity (exactPullback a b n w.2)
  speed w q := (family a b).speed w q + liftVertical (w.2 • (abscissa q) ^ n)
  speed_apply w q t := by
    rw [ContinuousMap.add_apply, (family a b).speed_apply, exactPullback, vel_addVertical]
    change velocity _ _ + _ = velocity _ _ + _
    apply congrArg (velocity (approxField a b w.2) (q t) + ·)
    funext i
    fin_cases i <;> simp [liftVertical, abscissa]
  analytic_speed z := by
    have hk : AnalyticAt ℝ (fun w : Source ℝ × Curve => w.1.1.2) z :=
      analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
    have hx : AnalyticAt ℝ (fun w : Source ℝ × Curve => abscissa w.2) z :=
      (abscissa.analyticAt _).comp analyticAt_snd
    exact ((family a b).analytic_speed z).fun_add
      ((liftVertical.analyticAt _).comp (hk.fun_smul (hx.fun_pow n)))

theorem exact_local (a : Data) (b n : ℕ) (q : State ℝ) :
    ∃ F, Runs (exactPullback a b n) F q 0 := by
  obtain ⟨F, ha, hi, he⟩ := (exactFamily a b n).construct q
  refine ⟨F, hi, ?_⟩
  rintro t ⟨ht, ht'⟩
  have : t = 0 := le_antisymm ht' ht
  subst t
  exact ⟨ha, he⟩

end Degree

theorem exact_shared_of_circuit (hcir : CircuitReturn) {n : ℕ} (hn : 58 ≤ n) :
    ∃ V : Field, DegreeLE V n ∧ (V 1).totalDegree = n ∧ SharedCycles V (countAt n) := by
  let b := sizeAt n
  obtain ⟨hb, he⟩ := size_valid n hn
  obtain ⟨η, hη, hpersist⟩ := phase_persistence (orderAt_valid hb)
  obtain ⟨H⟩ := rational_approximation_of_circuit hcir hb he hη
  obtain ⟨κ, hκ, B, hB⟩ :=
    H.family_bands hb (Degree.exactPullback_zero H.data b n) (Degree.exact_local H.data b n)
  obtain ⟨hd, heq⟩ := Degree.exactPhysical_degree hb H.bounded (size_bounds n).1 hκ.ne'
  refine ⟨Degree.exactPhysical H.data b n κ, hd, heq, ?_⟩
  obtain ⟨r, hr, hret⟩ := Shared.positive_indices B (fun i => hpersist _ (hB i))
  have he (i) := Degree.exact_hyperbolic (show b ≠ 0 by omega) hκ (hret i).1
  have hi : Function.Injective (fun i => κ * r i) := fun _ _ eq => hr (mul_left_cancel₀ hκ.ne' eq)
  have hpos (i) : 0 < deriv (Shared.scaled κ B.P) (κ * r i) := by
    rw [(he i).2]
    exact (hret i).2
  simpa only [countAt, count, orderAt, Nat.add_sub_cancel, b] using
    Shared.of_returns (fun i => κ * r i) hi (fun i => (he i).1) hpos

theorem SharedCycles.count_le {V : Field} {N : ℕ} (h : SharedCycles V N) :
    (N : ℕ∞) ≤ (limitCycles V).encard := by
  obtain ⟨_, _, C, _, hi, _, hC⟩ := h
  have he : (univ : Set (Fin N)).encard ≤ (limitCycles V).encard :=
    Set.encard_le_encard_of_injOn (fun i _ => (hC i).1) hi.injOn
  simpa only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] using he

theorem exact_field_of_circuit (hcir : CircuitReturn) {n : ℕ} (hn : 58 ≤ n) :
    ∃ V : Field, DegreeLE V n ∧ (V 1).totalDegree = n ∧
      (countAt n : ℕ∞) ≤ (limitCycles V).encard := by
  obtain ⟨V, hdeg, hex, h⟩ := exact_shared_of_circuit hcir hn
  exact ⟨V, hdeg, hex, h.count_le⟩

end Sextic
