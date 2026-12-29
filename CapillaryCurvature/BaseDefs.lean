import CapillaryLp.Equation

/-! # The cap gradient in affine coordinates -/
noncomputable section

open CapillaryLp

namespace CapillaryCurvature

/-- In the chart with normal (x,1)/w(x), the position vector has components
`gradient u x` and `height u x`. Subtracting the squared normal component
from its squared length yields the squared length of the round gradient of s. -/
def GradientBound {n : ℕ} (R γ C M : ℝ) (u : E n → ℝ) : Prop :=
  ∀ x ∈ disk n R,
    (‖gradient u x‖ ^ 2 + height u x ^ 2 - support u x ^ 2) / support u x ^ γ ≤
      C * M ^ (2 - γ)

end CapillaryCurvature
