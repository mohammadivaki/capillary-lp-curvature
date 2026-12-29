import CapillaryLp.Steiner
import CapillaryLp.Equation
import CapillaryLp.Spectrum

/-! # The prescribed curvature equation in the cap chart

The unknown v is the affine lift of s. Its Hessian is positive definite.
The equation involves Sₖ of the principal curvatures. In terms of the
principal radii the operator is σₙ/σₙ₋ₖ. -/
noncomputable section

open CapillaryLp

namespace CapillaryCurvature

variable {n k : ℕ} {R p : ℝ} {φ u : E n → ℝ} {x : E n}

structure Solution (R : ℝ) (k : ℕ) (p : ℝ) (φ u : E n → ℝ) : Prop where
  cap : Cap R u
  pos : Positive R u
  eqn : ∀ x ∈ disk n R, φ x * support u x ^ (p-1) * curvature k u x = 1

def rhs (p : ℝ) (φ u : E n → ℝ) (x : E n) := support u x ^ (p-1) * φ x

theorem equation_iff (hk : k ≤ n) (hu : (Hess u x).PosDef) :
    φ x * support u x ^ (p-1) * curvature k u x = 1 ↔
      md n (Hess u x) (Hess w x) =
        rhs p φ u x * n.choose k * md (n-k) (Hess u x) (Hess w x) := by
  rw [curvature,mixedHess,md_top,← md_rev _ _ hk,rhs,← mul_div_assoc,
    div_eq_iff hu.det_pos.ne',one_mul]
  constructor <;> intro h <;> linarith only [h]

theorem Solution.quotient (h : Solution R k p φ u) (hk : k ≤ n) (hx : x ∈ disk n R) :
    md n (Hess u x) (Hess w x) =
      rhs p φ u x * n.choose k * md (n-k) (Hess u x) (Hess w x) :=
  (equation_iff hk (h.cap.Hess_posDef hx)).mp (h.eqn x hx)

end CapillaryCurvature
