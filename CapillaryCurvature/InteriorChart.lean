import CapillaryCurvature.InteriorJet
import CapillaryCurvature.BoundaryGradient
import CapillaryLp.RimSpherical

/-! # The interior jet of the quotient in the spherical chart -/

noncomputable section

open CapillaryLp CapillaryLp.RankEquation CapillaryLp.TraceEstimate
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature.Interior

variable {n : ℕ}

/-- An orthonormal frame for the round metric at x. -/
def Ortho (x : E n) (V : Fin n → E n) : Prop :=
  ∀ i j, metric x (V i) (V j) = if i = j then 1 else 0

/-- Subtract ∇u ⊗ g from ∇τ[u] to recover ∇³u.
The differentiating direction is the last argument. -/
def thirdCov (u : E n → ℝ) (x a b v : E n) :=
  covTau u x v a b - fderiv ℝ u x v * metric x a b

def ofChart (R : ℝ) (u φ : E n → ℝ) (x : E n) (V : Fin n → E n)
    (W : ℝ) (F : Fin n → ℝ) : Jet n where
  u := u x
  ell := ell R x
  phi := φ x
  W := W
  du i := fderiv ℝ u x (V i)
  dell i := fderiv ℝ (ell R) x (V i)
  dphi i := fderiv ℝ φ x (V i)
  F := F
  H i j := covHess u x (V i) (V j)
  D i j m := thirdCov u x (V i) (V j) (V m)

end CapillaryCurvature.Interior

