import CapillaryCurvature.InteriorTensor

/-! # The two derivatives of the squared spherical gradient -/

noncomputable section

open CapillaryLp CapillaryLp.RankEquation CapillaryLp.TraceEstimate Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature.Interior

variable {n : ℕ} {R γ W : ℝ} {u φ : E n → ℝ} {x : E n} {V : Fin n → E n} {F : Fin n → ℝ}

theorem hess_sum (hu : ContDiffAt ℝ 2 u x) (V : Fin n → E n) (f : Fin n → ℝ) (b : E n) :
    covHess u x (∑ i, f i • V i) b = ∑ i, f i * covHess u x (V i) b := by
  have he (a : E n) :
      covHess u x a b = D2 (lift u) x b a / w x - u x * metric x a b := by
    have hh := tau_eq hu b a
    rw [tau, metric_symm, hess_symm hu] at hh
    exact eq_sub_of_add_eq hh
  simp only [he, metric_sum, map_sum, map_smul, smul_eq_mul, div_eq_mul_inv,
    Finset.sum_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, mul_assoc]
  simp only [mul_left_comm (u x)]

theorem Ortho.hess_expand (ho : Ortho x V) {y : E n} (hu : ContDiffAt ℝ 2 u y) (a b : E n) :
    covHess u y a b = ∑ i, metric x a (V i) * covHess u y (V i) b := by
  rw [← hess_sum hu, ho.expand]

theorem Ortho.gradSq_first (ho : Ortho x V) (hu : ContDiffAt ℝ 2 u x) (v : E n) :
    fderiv ℝ (gradSq u) x v =
      2 * ∑ m, fderiv ℝ u x (V m) * covHess u x (V m) v := by
  rw [gradSq_deriv hu, hess_symm hu, ho.hess_expand hu]
  simp only [gradient_pair]

theorem gradient_coord_line (hu : ContDiffAt ℝ 2 u x) (v b : E n) :
    HasDerivAt (fun t : ℝ ↦ metric x (sphericalGradient u (x + t • v)) b)
      (metric x (fderiv ℝ (sphericalGradient u) x v) b) 0 := by
  have hg := grad_diff hu
  have hy : DifferentiableAt ℝ (sphericalGradient u) x :=
    ((w_diff x).pow 2).smul (hg.add ((differentiableAt_id.inner ℝ hg).smul differentiableAt_id))
  simp_rw [← metric_symm x b, metric_eq]
  simpa using
    ((hasDerivAt_const (0:ℝ) (D2 w x b)).clm_apply (fderiv_line hy v)).div_const (w x)

/-- Pair the derivative of the gradient against a fixed vector. -/
theorem Ortho.gradient_pair_line (ho : Ortho x V) (hu : ContDiffAt ℝ 2 u x) (v a : E n) :
    (∑ m, metric x (fderiv ℝ (sphericalGradient u) x v) (V m) * metric x (V m) a) +
    (∑ m, fderiv ℝ u x (V m) * metric x (connection x v (V m)) a) = covHess u x v a := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun m _ ↦
    (gradient_coord_line hu v (V m)).fun_mul (metric_line x v (V m) a)
  have he := (D2_line (cd2_diffD hu) v a).unique (hd.congr_of_eventuallyEq (by
    filter_upwards with t
    rw [← metric_sum, ho.expand, gradient_pair]))
  simp only [zero_smul, add_zero, gradient_pair, mul_add, Finset.sum_add_distrib] at he
  rw [← metric_sum _ V _ (connection x v a), ho.gradient, gradient_pair] at he
  rw [covHess, he]
  ring

/-- Contract the preceding identity against the spherical Hessian. -/
theorem Ortho.gradient_hess_line (ho : Ortho x V) (hu : ContDiffAt ℝ 2 u x) (v : E n) :
    (∑ m, metric x (fderiv ℝ (sphericalGradient u) x v) (V m) * covHess u x (V m) v) +
    (∑ m, fderiv ℝ u x (V m) * covHess u x (connection x v (V m)) v) =
    ∑ m, covHess u x (V m) v ^ 2 := by
  let a := ∑ m, covHess u x (V m) v • V m
  have he (b : E n) : metric x b a = covHess u x b v := by
    rw [ho.hess_expand hu, metric_symm, metric_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [metric_symm x b, mul_comm]
  have hh := ho.gradient_pair_line hu v a
  simp only [he] at hh
  rw [hh, hess_symm hu]
  unfold a
  rw [hess_sum hu]
  simp only [pow_two]

/-- The extra term at the end is the correction for a straight chart line. -/
theorem Ortho.gradSq_second (ho : Ortho x V) (hu : ContDiffAt ℝ 3 u x) (v : E n) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ (gradSq u) (x + t • v) v)
      (2 * (∑ m, (fderiv ℝ u x (V m) * thirdCov u x (V m) v v + covHess u x (V m) v ^ 2)) +
        fderiv ℝ (gradSq u) x (connection x v v)) 0 := by
  have hc := cd3_to2 hu
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun m _ ↦
    (gradient_coord_line hc v (V m)).fun_mul (hess_line hu v (V m) v)
  simp only [zero_smul, add_zero, gradient_pair, mul_add, Finset.sum_add_distrib] at hd
  have he := ho.gradient_hess_line hc v
  rw [ho.gradSq_first hc (connection x v v), Finset.sum_add_distrib]
  have hh : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (gradSq u) (x + t • v) v) _ 0 :=
    (hd.const_mul 2).congr_of_eventuallyEq (by
      have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
        simpa using (line_deriv x v 0).continuousAt.tendsto
      filter_upwards [ht.eventually (hu.eventually (by simp))] with t hp
      rw [gradSq_deriv (cd3_to2 hp), hess_symm (cd3_to2 hp), ho.hess_expand (cd3_to2 hp)])
  convert hh using 1
  linear_combination -2 * he

end CapillaryCurvature.Interior
