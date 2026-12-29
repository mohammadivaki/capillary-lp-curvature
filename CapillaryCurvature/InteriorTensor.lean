import CapillaryCurvature.InteriorFrame

/-! # Covariant differentiation in the orthonormal frame -/

noncomputable section

open CapillaryLp CapillaryLp.RankEquation CapillaryLp.TraceEstimate Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature.Interior

variable {n : ℕ} {R γ W : ℝ} {u φ : E n → ℝ} {x : E n} {V : Fin n → E n} {F : Fin n → ℝ}

theorem hess_symm (hu : ContDiffAt ℝ 2 u x) (a b : E n) :
    covHess u x a b = covHess u x b a := by
  have he : connection x a b = connection x b a := by
    unfold connection
    module
  rw [covHess, covHess, he]
  exact congrArg (· - _) ((hu.isSymmSndFDerivAt (by norm_num)).eq a b)

theorem covtau_swap (hu : ContDiffAt ℝ 3 u x) (v a b : E n) :
    covTau u x v a b = covTau u x a v b := by
  have hl : ContDiffAt ℝ 3 (lift u) x := (w_cd3 x).mul hu
  simpa only [support_lift] using covTau_codazzi hl v a b

theorem Ortho.codazzi (ho : Ortho x V) (hu : ContDiffAt ℝ 3 u x) (i m : Fin n) :
    thirdCov u x (V m) (V i) (V i) =
    thirdCov u x (V i) (V i) (V m) + fderiv ℝ u x (V m) -
      (if i = m then fderiv ℝ u x (V i) else 0) := by
  rw [thirdCov, thirdCov, covtau_swap hu (V i) (V m), ho m i, ho i i]
  by_cases hm : i = m
  · simp [hm]
  · simp [hm, Ne.symm hm]

/-- Metric compatibility along a straight line in the affine chart. -/
theorem metric_line (x v a b : E n) :
    HasDerivAt (fun t : ℝ ↦ metric (x + t • v) a b)
      (metric x (connection x v a) b + metric x a (connection x v b)) 0 := by
  have hm (y : E n) : metric y a b =
      (⟪a,b⟫ - fderiv ℝ w y a * fderiv ℝ w y b) / w y ^ 2 := by
    rw [metric_eq, D2_w, D_w, D_w]
    have hw := w_pos y
    field_simp
  simp_rw [hm]
  have hw := w_pos x
  have hd := ((hasDerivAt_const (0:ℝ) ⟪a,b⟫).sub
    ((D2V_line (w_cd2 x) v a).mul (D2V_line (w_cd2 x) v b))).div
      ((fderiv_line (w_diff x) v).pow 2) (by simp [hw.ne'])
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
  convert hd using 1
  simp only [connection, metric_eq, D2_w, D_w, D2V, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left, inner_sub_right, real_inner_comm a v]
  field_simp
  ring

theorem diff_tau (hu : ContDiffAt ℝ 3 u x) (a b : E n) :
    DifferentiableAt ℝ (fun y ↦ tau u y a b) x := by
  have hl : ContDiffAt ℝ 3 (lift u) x := (w_cd3 x).mul hu
  have he : (fun y ↦ tau u y a b) =ᶠ[𝓝 x] fun y ↦ D2 (lift u) y a b / w y :=
    (hu.eventually (by simp)).mono fun _ hy ↦ tau_eq (cd3_to2 hy) a b
  apply DifferentiableAt.congr_of_eventuallyEq _ he
  simp only [div_eq_mul_inv]
  exact (D2_diff_pair hl a b).mul ((w_diff x).inv (w_pos x).ne')

theorem hess_line (hu : ContDiffAt ℝ 3 u x) (v a b : E n) :
    HasDerivAt (fun t : ℝ ↦ covHess u (x + t • v) a b)
      (thirdCov u x a b v + covHess u x (connection x v a) b +
        covHess u x a (connection x v b)) 0 := by
  have hd := (fderiv_line (diff_tau hu a b) v).sub
    ((fderiv_line (cd2_diff (cd3_to2 hu)) v).mul (metric_line x v a b))
  simp only [zero_smul, add_zero] at hd
  have he (y : E n) : tau u y a b - u y * metric y a b = covHess u y a b := by
    simp [tau]
  change HasDerivAt (fun t : ℝ ↦ tau u (x+t • v) a b - u (x+t • v) * metric (x+t • v) a b) _ 0 at hd
  simp_rw [he] at hd
  convert hd using 1
  rw [thirdCov, covTau, tau, tau]
  ring

theorem ell_reg (R : ℝ) (x : E n) : ContDiffAt ℝ 3 (ell R) x :=
  ((model_smooth R).contDiffAt.of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).div
    (w_cd3 x) (w_pos x).ne'

theorem covHess_ell (R : ℝ) (x v a : E n) :
    covHess (ell R) x v a = (1 - ell R x) * metric x v a := by
  have hh := tau_ell R x v a
  rw [tau] at hh
  linear_combination hh

/-- Equation (3.8) on a diagonal entry. -/
theorem Ortho.tau_eq (ho : Ortho x V) (R : ℝ) (hu : ContDiffAt ℝ 2 u x)
    (φ : E n → ℝ) (W : ℝ) (F : Fin n → ℝ) (i : Fin n) :
    (ofChart R u φ x V W F).tau i = tau (fun y ↦ u y * ell R y) x (V i) (V i) := by
  rw [tau_mul hu (ell_cd2 R x), tau_ell, ho i i, ite_eq_left rfl]
  simp only [Jet.tau, ofChart]
  ring

/-- Differentiate (3.8), subtracting the connection on both tensor indices. -/
theorem covTau_product (R : ℝ) (hu : ContDiffAt ℝ 3 u x) (v a : E n) :
    covTau (fun y ↦ u y * ell R y) x v a a =
      fderiv ℝ (ell R) x v * covHess u x a a + ell R x * thirdCov u x a a v +
      2 * covHess u x a v * fderiv ℝ (ell R) x a +
      2 * fderiv ℝ u x a * ((1 - ell R x) * metric x a v) +
      fderiv ℝ u x v * metric x a a := by
  have hc := cd3_to2 hu
  have hl := ell_cd2 R x
  have he : ContDiffAt ℝ 3 (fun y ↦ u y * ell R y) x := hu.mul (ell_reg R x)
  have hd := (fderiv_line (cd2_diff hl) v).mul (hess_line hu v a a)
  have hm := (((D2_line (cd2_diffD hc) v a).mul
    (D2_line (cd2_diffD hl) v a)).const_mul 2)
  have hw := (fderiv_line (cd2_diff hc) v).mul (metric_line x v a a)
  have hd' := (hd.add hm).add hw
  simp only [Pi.mul_apply, zero_smul, add_zero] at hd'
  have hg := fderiv_line (diff_tau he a a) v
  have hh := hg.unique (hd'.congr_of_eventuallyEq (by
    have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
      simpa using (line_deriv x v 0).continuousAt.tendsto
    filter_upwards [ht.eventually (hu.eventually (by simp))] with t hp
    simp only [Pi.add_apply, Pi.mul_apply, tau_mul (cd3_to2 hp) (ell_cd2 R _), tau_ell]
    ring))
  have he₁ := covHess_ell R x v a
  rw [metric_symm x v a, covHess] at he₁
  rw [covTau, hh, tau_mul hc hl, tau_mul hc hl, tau_ell, tau_ell, hess_symm hc a v]
  have hu₁ : D2 u x v a - fderiv ℝ u x (connection x v a) = covHess u x v a := rfl
  linear_combination 2 * fderiv ℝ u x a * he₁ + 2 * fderiv ℝ (ell R) x a * hu₁

theorem Ortho.dtau_eq (ho : Ortho x V) (R : ℝ) (hu : ContDiffAt ℝ 3 u x)
    (φ : E n → ℝ) (W : ℝ) (F : Fin n → ℝ) (i m : Fin n) :
    (ofChart R u φ x V W F).dtau i m =
    covTau (fun y ↦ u y * ell R y) x (V m) (V i) (V i) := by
  rw [covTau_product R hu, ho i m, ho i i, ite_eq_left rfl]
  simp only [Jet.dtau, ofChart, mul_ite, mul_one, mul_zero]

end CapillaryCurvature.Interior

