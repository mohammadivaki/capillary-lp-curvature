import CapillaryCurvature.BoundaryGradient
import CapillaryLp.RankLog
import CapillaryLp.RimSpherical
import CapillaryLp.Extrema

/-! # Lemma 3.1, Case 1. Exclusion of a positive maximum at the boundary -/

noncomputable section

open Set Metric Filter Topology
open CapillaryLp CapillaryLp.RankEquation
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature

variable {n : ℕ} {R γ : ℝ} {x a : E n} {u v : E n → ℝ}

/-- Differentiating the Neumann condition in a direction tangent to the rim. -/
theorem neumann_covHess (hR : 0 < R) (hc : ContDiffAt ℝ 2 u x)
    (hn : ∀ y, ‖y‖ = R → fderiv ℝ u y (mu R y) = 0)
    (hx : ‖x‖ = R) (ha : ⟪x,a⟫ = 0) :
    covHess u x (mu R x) a = -(R⁻¹ * fderiv ℝ u x a) := by
  have hd := (hc.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have h₁ := hd.clm_apply (TraceEstimate.mu_diff R x)
  have h := rim_min hR (u:=fun y => fderiv ℝ u y (mu R y)) h₁ hx ha
    (fun y hy => by rw [hn x hx,hn y hy])
  rw [fderiv_clm_apply hd (TraceEstimate.mu_diff R x)] at h
  have hb := congrArg (fderiv ℝ u x) (TraceEstimate.nabla_mu hR ha)
  simp at h hb
  have hs : D2 u x (mu R x) a = D2 u x a (mu R x) :=
    (hc.isSymmSndFDerivAt (by norm_num)).eq _ _
  rw [covHess,hs,show connection x (mu R x) a = connection x a (mu R x) by
    unfold connection; module]
  unfold D2
  linarith only [h,hb]

/-- At the boundary the spherical gradient is tangential. -/
theorem neumann_tangent (hR : 0 < R) (hn : fderiv ℝ u x (mu R x) = 0) :
    ⟪x,sphericalGradient u x⟫ = 0 := by
  have hw := w_pos x
  rw [mu,map_smul,smul_eq_mul] at hn
  have hf := (mul_eq_zero.mp hn).resolve_left (by positivity)
  have hg : ⟪x,gradient u x⟫ = 0 := by
    rw [real_inner_comm (gradient u x) x, inner_gradient_left,hf]
  simp [sphericalGradient,hg,real_inner_smul_right]

theorem gradSq_conormal (hR : 0 < R) (hc : ContDiffAt ℝ 2 u x)
    (hn : ∀ y, ‖y‖ = R → fderiv ℝ u y (mu R y) = 0) (hx : ‖x‖ = R) :
    fderiv ℝ (gradSq u) x (mu R x) = -2 * R⁻¹ * gradSq u x := by
  have ha := neumann_tangent hR (hn x hx)
  rw [gradSq_deriv hc,neumann_covHess hR hc hn hx ha,gradSq,RankEquation.gradient_pair]
  ring

theorem psi_diff (hR : 0 < R) (hc : ContDiffAt ℝ 2 u x) (hp : 0 < u x) (γ : ℝ) :
    DifferentiableAt ℝ (psi R γ u) x := by
  have he := (cd2_diff (ell_cd2 R x)).rpow_const (p:=2-γ) (Or.inl (ell_pos hR x).ne')
  have hu := (cd2_diff hc).rpow_const (p:=γ) (Or.inl hp.ne')
  have hq : (fun y => u y ^ γ) x ≠ 0 := (Real.rpow_pos_of_pos hp γ).ne'
  unfold psi
  simp only [div_eq_mul_inv]
  exact (he.mul (gradSq_diff hc)).mul (hu.inv hq)

theorem gradSq_pos_of_psi_pos (hR : 0 < R) (hp : 0 < u x) (hpos : 0 < psi R γ u x) :
    0 < gradSq u x := by
  have hs := Real.rpow_pos_of_pos (ell_pos hR x) (2-γ)
  rw [psi, lt_div_iff₀ (Real.rpow_pos_of_pos hp _), zero_mul,
    mul_pos_iff_of_pos_left hs] at hpos
  exact hpos

/-- The first variation of the logarithm of the auxiliary function. -/
theorem log_psi_deriv (hR : 0 < R) (hc : ContDiffAt ℝ 2 u x)
    (hp : 0 < u x) (hpos : 0 < psi R γ u x) (a : E n) :
    fderiv ℝ (fun y => Real.log (psi R γ u y)) x a =
      fderiv ℝ (gradSq u) x a / gradSq u x +
      (2-γ) * (fderiv ℝ (ell R) x a / ell R x) - γ * (fderiv ℝ u x a / u x) := by
  have he := ell_pos hR x
  have hg := gradSq_pos_of_psi_pos hR hp hpos
  have he' := cd2_diff (ell_cd2 R x)
  have hg' := gradSq_diff hc
  have hu' := cd2_diff hc
  have hh : (fun y => Real.log (psi R γ u y)) =ᶠ[𝓝 x]
      fun y => Real.log (gradSq u y) + (2-γ) * Real.log (ell R y) - γ * Real.log (u y) := by
    filter_upwards [he'.continuousAt.eventually (lt_mem_nhds he),
      hg'.continuousAt.eventually (lt_mem_nhds hg),hu'.continuousAt.eventually (lt_mem_nhds hp)]
      with y h₁ h₂ h₃
    rw [psi,Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) h₂.ne',Real.log_rpow h₁,Real.log_rpow h₃,add_comm]
  have hw := ((hg'.hasFDerivAt.log hg.ne').add
    ((he'.hasFDerivAt.log he.ne').const_smul (2-γ))).sub
    ((hu'.hasFDerivAt.log hp.ne').const_smul γ)
  rw [hh.fderiv_eq]
  simp only [div_eq_inv_mul]
  exact congrArg (fun L : E n →L[ℝ] ℝ => L a) hw.fderiv

theorem log_psi_conormal (hR : 0 < R) (hc : ContDiffAt ℝ 2 u x)
    (hn : ∀ y, ‖y‖ = R → fderiv ℝ u y (mu R y) = 0)
    (hx : ‖x‖ = R) (hp : 0 < u x) (hpos : 0 < psi R γ u x) :
    fderiv ℝ (fun y => Real.log (psi R γ u y)) x (mu R x) = -γ * R⁻¹ := by
  have he : fderiv ℝ (ell R) x (mu R x) = R⁻¹ * ell R x :=
    support_robin hR (model_cap n R) hx
  rw [log_psi_deriv hR hc hp hpos,gradSq_conormal hR hc hn hx,he,hn x hx,
    mul_div_cancel_right₀ _ (gradSq_pos_of_psi_pos hR hp hpos).ne',
    mul_div_cancel_right₀ _ (ell_pos hR x).ne',zero_div]
  ring

/-- On an acute cap the logarithmic conormal derivative would have both
signs at a positive boundary maximum of the auxiliary function. -/
theorem boundary_exclusion (hR : 0 < R) (hγ : 0 < γ) (hu : Cap R v)
    (hx : ‖x‖ = R) (hp : 0 < ratio R v x) (hpos : 0 < psi R γ (ratio R v) x)
    (hm : IsMaxOn (psi R γ (ratio R v)) (disk n R) x) : False := by
  have hx' := mem_disk.mpr hx.le
  have hc := ratio_cd2 hR (hu.reg _ hx')
  have hd := psi_diff hR hc hp γ
  have h := min_radial_nonpos hd.neg hx' (fun _ hz => neg_le_neg (hm hz))
  rw [fderiv_neg] at h
  change -fderiv ℝ (psi R γ (ratio R v)) x x ≤ 0 at h
  rw [neg_nonpos] at h
  have hl : 0 ≤ fderiv ℝ (fun y => Real.log (psi R γ (ratio R v) y)) x (mu R x) := by
    rw [log_derivative hd hpos,mu,map_smul,smul_eq_mul]
    have := w_pos x
    exact div_nonneg (mul_nonneg (by positivity) h) hpos.le
  rw [log_psi_conormal hR hc (fun _ hy => ratio_neumann hR hu hy) hx hp hpos] at hl
  exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hγ) (inv_pos.mpr hR)).not_ge hl

end CapillaryCurvature
