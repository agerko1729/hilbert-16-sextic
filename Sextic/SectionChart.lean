module

public import Sextic.LocalBranch
public import Sextic.NearSection

@[expose] public section

/-! Energy and height are local coordinates at transverse strip crossings. -/

noncomputable section
open Set Filter Topology Hilbert16
namespace Sextic

structure SectionChart (g : ℝ → ℝ) (R t z s : ℝ) where
  x : ℝ × ℝ → ℝ
  base : x (z, s) = t
  smooth : ContDiffAt ℝ ⊤ x (z, s)
  energy : ∀ᶠ p in 𝓝 (z, s), g (x p) + p.1 + p.1 ^ 2 / (4 * R) = p.2
  inverse : ∀ᶠ p in 𝓝 (t, z), x (p.2, g p.1 + p.2 + p.2 ^ 2 / (4 * R)) = p.1

namespace SectionChart
variable {g : ℝ → ℝ} {R t z s : ℝ}

def atZ (c : SectionChart g R t z s) (y b : ℝ) : Plane := ![c.x (y, b), y]

theorem exists_chart (hg : ContDiffAt ℝ ⊤ g t) (hd : deriv g t ≠ 0)
    (he : g t + z + z ^ 2 / (4 * R) = s) : Nonempty (SectionChart g R t z s) := by
  let F := fun p : ℝ × ℝ => g p.2 + p.1 + p.1 ^ 2 / (4 * R)
  have hF : ContDiffAt ℝ ⊤ F (z, t) :=
    ((hg.comp (f := Prod.snd) (z, t) contDiffAt_snd).add contDiffAt_fst).add
      ((contDiffAt_fst.pow 2).div_const _)
  have hD : vertical F (z, t) ≠ 0 := by
    unfold vertical F
    simpa only [deriv_add_const] using hd
  obtain ⟨H, hH, hbase, hright, hleft⟩ := local_branch hF hD
  change F (z, t) = s at he
  rw [he] at hH hbase hright
  exact ⟨⟨H, hbase, hH, hright.mono (fun _ h => h.1),
    (continuous_swap.tendsto (t, z)).eventually hleft⟩⟩

end SectionChart
end Sextic
