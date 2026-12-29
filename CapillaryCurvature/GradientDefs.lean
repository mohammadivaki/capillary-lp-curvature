import CapillaryCurvature.InteriorJet
import CapillaryCurvature.BoundaryDefs

/-! # The interior calculation needed at a positive maximum of Ψ -/

noncomputable section

open CapillaryLp

namespace CapillaryCurvature

/-- At each positive interior maximum, the equation supplies a jet in a
principal frame with the indicated spherical contractions. -/
def LocalEstimate {n : ℕ} (R k p γ : ℝ) (φ v : E n → ℝ) : Prop :=
  ∀ x, ‖x‖ < R → 0 < psi R γ (ratio R v) x → IsLocalMax (psi R γ (ratio R v)) x →
    ∃ J : Interior.Jet n, Interior.Conditions J k p γ ∧ J.ell = ell R x ∧
      J.Q = gradSq (ratio R v) x / ratio R v x ^ 2 ∧
      (∑ i, J.b i ^ 2) = gradSq (ell R) x / ell R x ^ 2 ∧
      (∑ i, J.c i ^ 2) = gradSq φ x / φ x ^ 2

end CapillaryCurvature
