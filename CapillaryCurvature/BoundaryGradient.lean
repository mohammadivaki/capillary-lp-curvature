import CapillaryCurvature.BoundaryDefs

/-! # Differentiating the squared spherical gradient -/

noncomputable section

open CapillaryLp CapillaryLp.RankEquation
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature

variable {n : ℕ} {R : ℝ} {u : E n → ℝ} {x : E n}

/-- An affine chart expression for the contraction of the spherical gradient. -/
theorem gradSq_eq_inner (u : E n → ℝ) (x : E n) :
    gradSq u x = w x ^ 2 * (⟪gradient u x,gradient u x⟫ + ⟪x,gradient u x⟫^2) := by
  rw [gradSq,RankEquation.gradient_pair,← inner_gradient_left,sphericalGradient,
    real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_comm x (gradient u x),pow_two ⟪x,gradient u x⟫]

theorem gradSq_nonneg (u : E n → ℝ) (x : E n) : 0 ≤ gradSq u x := by
  rw [gradSq_eq_inner,real_inner_self_eq_norm_sq]
  positivity

theorem gradSq_continuousOn (hu : ∀ x ∈ disk n R, ContDiffAt ℝ 1 u x) :
    ContinuousOn (gradSq u) (disk n R) := by
  have he : gradSq u = fun y =>
      w y ^ 2 * (⟪gradient u y,gradient u y⟫ + ⟪y,gradient u y⟫^2) :=
    funext (gradSq_eq_inner u)
  rw [he]
  intro y hy
  let L : (E n →L[ℝ] ℝ) ≃ₗᵢ[ℝ] E n := (InnerProductSpace.toDual ℝ _).symm
  have hg : ContinuousAt (gradient u) y :=
    L.continuous.continuousAt.comp ((hu y hy).continuousAt_fderiv (by simp))
  exact (((w_diff y).continuousAt.pow 2).mul
    ((hg.inner hg).add ((continuousAt_id.inner hg).pow 2))).continuousWithinAt

theorem gradSq_diff (hu : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ (gradSq u) x := by
  rw [show gradSq u = _ from funext (gradSq_eq_inner u)]
  have hg := grad_diff hu
  exact ((w_diff x).pow 2).mul
    ((hg.inner ℝ hg).add ((differentiableAt_id.inner ℝ hg).pow 2))

/-- The derivative of the squared length contracts the covariant Hessian
against the spherical gradient, including the connection terms. -/
theorem gradSq_deriv (hu : ContDiffAt ℝ 2 u x) (v : E n) :
    fderiv ℝ (gradSq u) x v = 2 * covHess u x v (sphericalGradient u x) := by
  have hg := fderiv_line (grad_diff hu) v
  have hd := (fderiv_line (gradSq_diff hu) v)
  simp_rw [gradSq_eq_inner] at hd
  have he := hd.unique (((fderiv_line (w_diff x) v).pow 2).mul
    ((hg.inner ℝ hg).add (((line_deriv x v 0).inner ℝ hg).pow 2)))
  simp only [Pi.pow_apply, zero_smul,add_zero, Nat.reduceSub, pow_one, Nat.cast_ofNat] at he
  rw [he,covHess,sphericalGradient,connection,D_w,D_w,map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul,
    map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul,real_inner_smul_right,
    inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  simp only [← inner_gradient_left]
  simp only [real_inner_comm (fderiv ℝ (gradient u) x v) (gradient u x),
    real_inner_comm (fderiv ℝ (gradient u) x v) x,grad_pair hu,
    real_inner_comm (gradient u x) v,real_inner_comm x (gradient u x),
    real_inner_self_eq_norm_sq]
  have hw := w_pos x
  field_simp
  rw [w_sq]
  ring

end CapillaryCurvature
