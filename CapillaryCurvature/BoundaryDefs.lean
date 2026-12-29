import CapillaryLp.RankSphere
import CapillaryLp.Ratio

/-! # Squared spherical gradient and the auxiliary function of Lemma 3.1 -/

noncomputable section

open CapillaryLp

namespace CapillaryCurvature

variable {n : ℕ}

/-- The squared length of the gradient for the round metric in the cap chart. -/
def gradSq (u : E n → ℝ) (x : E n) :=
  metric x (RankEquation.sphericalGradient u x) (RankEquation.sphericalGradient u x)

/-- The weighted auxiliary function of Section 3, evaluated on the quotient u. -/
def psi (R γ : ℝ) (u : E n → ℝ) (x : E n) :=
  ell R x ^ (2 - γ) * gradSq u x / u x ^ γ

end CapillaryCurvature
