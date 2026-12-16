module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! The rational function of equation (1) in the shared-trace construction. -/

noncomputable section
open scoped BigOperators

namespace Sextic

structure Scales (m : ℕ) where
  ell : Fin m → ℝ
  A : Fin m → ℝ
  L : Fin m → ℝ

namespace Scales

variable {m : ℕ} (u : Scales m)

def p2 (i : Fin m) : ℝ := u.ell i * u.A i

def g (z : ℂ) : ℂ :=
  (∑ j, ((u.p2 j : ℂ) + u.A j * z) / (z ^ 2 + u.p2 j)) +
    (∏ j, (1 - z / u.L j)) - 1

def gReal (z : ℝ) : ℝ :=
  (∑ j, (u.p2 j + u.A j * z) / (z ^ 2 + u.p2 j)) +
    (∏ j, (1 - z / u.L j)) - 1

theorem g_ofReal (z : ℝ) : u.g z = u.gReal z := by
  unfold g gReal
  push_cast
  rfl

end Scales
end Sextic
