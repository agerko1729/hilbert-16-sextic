module

public import Sextic.DegreeData
public import Sextic.Bands
public import Sextic.PhaseEnergy

@[expose] public section

/-! Real crossing data used in the finite-time approximation. -/
noncomputable section
open Set Filter Topology
namespace Sextic
namespace Scales
variable {m : ℕ} (u : Scales m)
def realRoots (s : ℝ) : Multiset ℝ :=
  ((Trace.pencil u.N u.E s).roots.filter (fun z => z.im = 0)).map Complex.re

def realSum (K : ℕ) (s : ℝ) : ℝ :=
  ((u.realRoots s).map (fun t => deriv u.gReal t * t^(K+1))).sum

theorem realRoots_pair {w : ℂ} {r : Multiset ℝ} {s : ℝ} (hw : w.im ≠ 0)
    (hr : (Trace.pencil u.N u.E s).roots = w ::ₘ (starRingEnd ℂ w) ::ₘ r.map Complex.ofReal) :
    u.realRoots s = r := by
  have hz : (r.map Complex.ofReal).filter (fun z => z.im = 0) = r.map Complex.ofReal := by
    apply Multiset.filter_eq_self.mpr
    intro z he
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp he
    exact Complex.ofReal_im _
  simp [realRoots, hr, hw, hz, Multiset.map_map]
end Scales

/-- Every real root is transverse. W keeps the correct sign throughout the excursion. -/
def Oriented {m : ℕ} (u : Scales m) (W : Polynomial ℝ) (K : ℕ) (s : ℝ) : Prop :=
  ∀ a, u.gReal a = s → a ≠ 0 ∧ |a| < 1 ∧
    ∀ t ∈ uIcc a (a^K), 0 < -(deriv u.gReal a) * W.eval t

structure Spectrum (m K : ℕ) where
  u : Scales m
  Lpos : ∀ j, 0 < u.L j
  ppos : ∀ j, 0 < u.p2 j
  pinj : Function.Injective u.p2
  W : Polynomial ℝ
  Wdeg : W.natDegree ≤ 6*m
  e : Fin (m-1) → ℝ
  small : ∀ i, 0 < e i ∧ e i < 1/4
  weight : Fin (m-1) → ℝ
  weight_pos : ∀ i, 0 < weight i
  oriented : ∀ i θ, θ ∈ window K → Oriented u W K (phaseEnergy e i θ)
  roots : ∀ i θ, θ ∈ window K →
    (u.realRoots (phaseEnergy e i θ)).Nodup ∧
      ∀ t, t ∈ u.realRoots (phaseEnergy e i θ) ↔ u.gReal t = phaseEnergy e i θ

namespace Spectrum
variable {m K : ℕ} (a : Spectrum m K)

def profile (P : Polynomial ℝ) (i : Fin (m-1)) (θ : ℝ) : ℝ :=
  (a.u.realSum K (phaseEnergy a.e i θ) - P.eval (phaseEnergy a.e i θ)) / a.weight i

def Good (δ : ℝ) : Prop :=
  ∀ P : Polynomial ℝ, a.u.CompleteTrace K P → ∀ i,
    (∀ θ ∈ window K, ContDiffAt ℝ ⊤ (a.profile P i) θ) ∧
    C1CloseOn (window K) (phaseProfile K) (a.profile P i) δ
end Spectrum
end Sextic
