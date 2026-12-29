import CapillaryCurvature.BaseDefs
import CapillaryCurvature.BoundaryGradient
import CapillaryCurvature.BoundaryPair
import CapillaryLp.TraceNorm

/-! # Recovering the gradient of the support from the weighted estimate -/

noncomputable section

open CapillaryLp
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature

variable {n : ℕ} {R γ : ℝ} {x : E n} {u v : E n → ℝ}

theorem ratio_positive (hR : 0 < R) (hv : Positive R v) : Positive R (ratio R v) :=
  fun y hy => div_pos (support_pos hv _ hy) (ell_pos hR y)

theorem support_gradSq (hn : 1 ≤ n) (hv : ContDiffAt ℝ 2 v x) :
    gradSq (support v) x = ‖gradient v x‖ ^ 2 + height v x ^ 2 - support v x ^ 2 :=
  (gradSq_eq_gradPair _ _).trans (TraceEstimate.support_gradient_sq hn hv)

/-- The product rule and the squared length of the difference of the two terms. -/
theorem gradSq_mul_le (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    gradSq (fun y => u y * v y) x ≤
      2 * (v x ^ 2 * gradSq u x + u x ^ 2 * gradSq v x) := by
  have he : gradient (fun y => u y * v y) x =
      v x • gradient u x + u x • gradient v x := by
    apply ext_inner_right ℝ
    intro b
    rw [inner_gradient_left,fderiv_fun_mul hu hv,inner_add_left,real_inner_smul_left,
      real_inner_smul_left,inner_gradient_left,inner_gradient_left]
    simp
    ring
  let d := v x • gradient u x - u x • gradient v x
  have hs : 0 ≤ w x ^ 2 * (⟪d,d⟫ + ⟪x,d⟫^2) := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  apply sub_nonneg.mp
  convert hs using 1
  dsimp only [d]
  simp only [gradSq_eq_inner,he,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

private theorem scale_weight (γ a : ℝ) {s : ℝ} (hs : 0 < s) :
    a / s ^ γ = a / s ^ 2 * s ^ (2 - γ) := by
  rw [Real.rpow_sub hs,Real.rpow_two]
  have := Real.rpow_pos_of_pos hs γ
  field_simp

/-- In particular, at the maximum point Ψ = Q s^(2−γ). -/
theorem psi_eq_Q (γ : ℝ) (hR : 0 < R) (hu : 0 < ratio R v x) :
    psi R γ (ratio R v) x =
      gradSq (ratio R v) x / ratio R v x ^ 2 * support v x ^ (2 - γ) := by
  rw [psi,← congrFun (ratio_mul hR v) x,Real.mul_rpow hu.le (ell_pos hR x).le,
    mul_div_assoc,scale_weight γ _ hu]
  ring

theorem support_weighted_bound (γ : ℝ) (hR : 0 < R) (hv : ContDiffAt ℝ 2 v x)
    (hu : 0 < ratio R v x) :
    gradSq (support v) x / support v x ^ γ ≤ 2 * (psi R γ (ratio R v) x +
      gradSq (ell R) x / ell R x ^ 2 * support v x ^ (2 - γ)) := by
  have he := ell_pos hR x
  have hs : 0 < support v x := by rw [← congrFun (ratio_mul hR v) x]; exact mul_pos hu he
  have hi := gradSq_mul_le (cd2_diff (ratio_cd2 hR hv)) (cd2_diff (ell_cd2 R x))
  rw [ratio_mul hR] at hi
  rw [scale_weight γ _ hs,psi_eq_Q γ hR hu,← add_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hs _).le
  rw [div_le_iff₀ (sq_pos_of_pos hs)]
  refine hi.trans_eq ?_
  rw [← congrFun (ratio_mul hR v) x]
  field_simp

end CapillaryCurvature
