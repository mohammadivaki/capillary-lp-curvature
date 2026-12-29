import CapillaryCurvature.Continuation
import CapillaryCurvature.Higher
import CapillaryCurvature.Surface

/-! # The capillary Lp-curvature problem -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace
open scoped NNReal

namespace CapillaryCurvature

variable {n k : ℕ} {θ p : ℝ} {φ : E n → ℝ} {Φ : E (n+1) → ℝ}

/-- The existence statement in the affine chart of the cap. -/
theorem exists_solution (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hp : 1 < p) (hpk : p < (k:ℝ)+1) (hφ : Positive (Real.tan θ) φ)
    (hs : Smooth (Real.tan θ) φ) (he : EvenOn (Real.tan θ) φ) :
    ∃ u, Solution (Real.tan θ) k p φ u ∧ Smooth (Real.tan θ) u ∧ EvenOn (Real.tan θ) u := by
  let α : ℝ≥0 := 1/2
  have hr : RangeCondition (Real.tan θ) α := ⟨hθ.tan_pos,by norm_num [α],by norm_num [α]⟩
  exact Continuation.solve_with_estimates hθ hk hkn hp hpk hφ hs he hr
    (diskModel _ _ _ 4) (diskModel _ _ _ 2) (diskModel _ _ _ 3)
    (Continuation.uniform_higher _ hr hk hkn hp hφ hs)

/-- Hu–Ivaki, Theorem 1.1. The curvature in (1.1) is the unnormalized
elementary symmetric function of the principal curvatures. -/
theorem theorem_1_1 (h₀ : 0 < θ) (hπ : θ < Real.pi / 2)
    (hp : 1 < p) (hpk : p < (k:ℝ)+1) (hk : 1 ≤ k) (hkn : k < n) (hΦ : DataOnCap θ Φ) :
    ∃ Γ, GeometricSolution θ k p Φ Γ := by
  have hθ : Acute θ := ⟨h₀,hπ⟩
  obtain ⟨φ,hs,hφ,he,hf⟩ := hΦ.extend hθ
  obtain ⟨u,hu,hsu,heu⟩ := exists_solution hθ hk hkn hp hpk hφ hs he
  exact ⟨_,hu.surface (by omega) hθ hkn.le hsu heu hf⟩

end CapillaryCurvature
