import CapillaryCurvature.BoundaryDefs
import CapillaryLp.TraceSpherical

/-! # Agreement with contraction by the inverse round metric -/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate CapillaryLp.RankEquation
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature

variable {n : ℕ}

theorem gradSq_eq_gradPair (u : E n → ℝ) (x : E n) :
    gradSq u x = TraceEstimate.gradPair u u x := by
  have he : act (gMat x) (sphericalGradient u x) = gradient u x := by
    apply ext_inner_right ℝ
    intro b
    rw [inner_act,gMat_eq,form_smul,form_Hess (w_cd2 x),← div_eq_inv_mul,
      ← metric_eq,RankEquation.gradient_pair,inner_gradient_left]
  have hi : act (gMat x)⁻¹ (gradient u x) = sphericalGradient u x := by
    rw [← he,← act_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      (gMat_pos x).det_pos.ne'),act_one]
  rw [gradSq,RankEquation.gradient_pair,← inner_gradient_left,TraceEstimate.gradPair,
    symOuter,map_add]
  by_cases hn : 1 ≤ n
  · rw [tr_outer hn (gMat_pos x),hi]
    ring
  obtain rfl : n = 0 := by omega
  have hz : sphericalGradient u x = 0 := Subsingleton.elim _ _
  rw [hz,TraceEstimate.tr]
  simp

end CapillaryCurvature
