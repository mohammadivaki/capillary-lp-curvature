import CapillaryCurvature.Margin

/-! # The uniform Hölder seminorm needed for the higher estimates -/
noncomputable section

open CapillaryLp Set
open scoped NNReal

namespace CapillaryCurvature.Continuation

variable {n : ℕ}

/-- A uniform Hölder bound for the Hessian of the affine lift. -/
def HessianEstimate (R : ℝ) (α : ℝ≥0) (k : ℕ) (p : ℝ) (φ : E n → ℝ) : Prop :=
  ∀ a b d B : ℝ, 0 < a → 0 < b → 0 < d → 0 < B →
    ∃ K : ℝ≥0, ∀ t ∈ Icc (0:ℝ) 1, ∀ u,
      Solution R k p (path (modelData k R p) φ t) u → Smooth R u → EvenOn R u →
      (∀ x ∈ disk n R, (a ≤ support u x ∧ support u x ≤ b) ∧ ‖D2 u x‖ ≤ B ∧
        (B • Hess w x - Hess u x).PosSemidef ∧ (Hess u x - d • Hess w x).PosSemidef) →
      HolderOnWith K α (D2 u) (disk n R)

end CapillaryCurvature.Continuation
