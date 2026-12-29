import CapillaryCurvature.TraceNormal
import CapillaryCurvature.TraceCompare
import CapillaryLp.RankLog

/-! # The radial derivative of the logarithmic quotient at the rim -/

noncomputable section

open Set Metric Filter Topology Matrix CapillaryLp CapillaryLp.TraceEstimate
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Quotient

variable {n k : ℕ} {R p r : ℝ} {u φ : E n → ℝ} {x : E n}

theorem log_rim (hR : 0 < R) (hkn : k ≤ n) (hu : Solution R k p φ u)
    (hx : ‖x‖ = R) (hc : C3 R u) (hf : ContDiffAt ℝ 2 φ x) (hφ : Positive R φ) :
    w x ^ 2 * (fderiv ℝ (area n u) x x / area n u x -
      fderiv ℝ (area (n-k) u) x x / area (n-k) u x) =
        p-1 + w x ^ 2 * (fderiv ℝ φ x x / φ x) := by
  have hy := mem_disk.mpr hx.le
  have hs := support_pos hu.pos _ hy
  have hp := hφ _ hy
  have hs' := cd2_diff (support_cd2 (hu.cap.reg _ hy))
  have hf' := cd2_diff hf
  have ha (j : ℕ) := (cd3_area (hc x hy) j).differentiableAt one_ne_zero
  have hl (j : ℕ) := (ha j).log (area_pos hu.cap j hy).ne'
  let G y := Real.log (area n u y) - Real.log (area (n-k) u y)
  have he : EqOn (logData k p φ u) G (disk n R) :=
    fun _ hz => logData_area hkn hu hz (hφ _ hz)
  have hd : DifferentiableAt ℝ G x := (hl n).sub (hl (n-k))
  have h := congrArg (fun L : E n →L[ℝ] ℝ => L x)
    (disk_deriv_eq hR hy (cd2_diff (logData_cd k p (hu.cap.reg _ hy) hs hf hp)) hd he)
  have hj := (((hs'.hasFDerivAt.log hs.ne').const_smul (p-1)).add
    (hf'.hasFDerivAt.log hp.ne')).add_const (Real.log (n.choose k:ℝ))
  have hj' : fderiv ℝ (logData k p φ u) x x =
      (p-1) * ((support u x)⁻¹ * fderiv ℝ (support u) x x) + (φ x)⁻¹ * fderiv ℝ φ x x :=
    congrArg (fun L : E n →L[ℝ] ℝ => L x) hj.fderiv
  have hg : fderiv ℝ G x x =
      fderiv ℝ (area n u) x x / area n u x -
      fderiv ℝ (area (n-k) u) x x / area (n-k) u x := by
    unfold G
    rw [fderiv_fun_sub (hl n) (hl (n-k)),
      ← RankEquation.log_derivative (ha n) (area_pos hu.cap n hy),
      ← RankEquation.log_derivative (ha (n-k)) (area_pos hu.cap (n-k) hy)]
    rfl
  have hw := support_robin hR hu.cap hx
  rw [mu,map_smul,smul_eq_mul] at hw
  change fderiv ℝ (logData k p φ u) x x = fderiv ℝ G x x at h
  rw [← hg,← h,hj']
  have hu' : w x ^ 2 * fderiv ℝ (support u) x x = support u x := by
    field_simp at hw
    exact hw
  field_simp
  linarith only [congrArg (fun a => (p-1)*φ x*a) hu']

private theorem radial_algebra {w X Y m d a b c e B η : ℝ}
    (hw : 0 < w) (hd : 0 < d) (hm : 0 < m) (hkn : k ≤ n)
    (h₁ : X + η*d = n * (B*a + (1/w) * (r*b-d)))
    (h₂ : Y + η*m = ((n-k:ℕ):ℝ) * (B*c + (1/w) * (r*e-m))) :
    w*B * (n*a/d - ((n-k:ℕ):ℝ)*c/m) + r * (n*b/d - ((n-k:ℕ):ℝ)*e/m) =
      w * (X/d - Y/m) + k := by
  rw [Nat.cast_sub hkn] at h₂ ⊢
  rw [show X = _ from eq_sub_of_add_eq h₁,show Y = _ from eq_sub_of_add_eq h₂]
  field_simp
  ring

theorem rim_formula (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hu : Solution R k p φ u) (hx : ‖x‖ = R) (hc : C3 R u)
    (hf : ContDiffAt ℝ 2 φ x) (hφ : Positive R φ)
    (hm : IsMaxOn (sigma 1 u) (disk n R) x) :
    ∃ r Z : ℝ, 0 < r ∧ act (Hess u x) x = r • act (Hess w x) x ∧
      sigma 1 u x - n * r ≤ Z ∧
      Z * linear k (Hess u x) (Hess w x) (normalPart x) +
        r * linear k (Hess u x) (Hess w x) (Hess w x) =
        (p-1 + w x ^ 2 * (fderiv ℝ φ x x / φ x)) + k := by
  have hn := hk.trans hkn.le
  have hy := mem_disk.mpr hx.le
  have hx' : x ≠ 0 := norm_pos_iff.mp (hR.trans_eq hx.symm)
  have hd := D2_w_pos x hx'
  let r := D2 u x x x / D2 w x x x
  have hr : 0 < r := div_pos (hu.cap.pos _ hy _ hx') hd
  have he : D2 u x x x = r * D2 w x x x := (div_mul_cancel₀ _ hd.ne').symm
  obtain ⟨B,hB⟩ := area_derivative hR hu.cap hc hx he
  refine ⟨r,w x^2 * B,hr,principal hR hu.cap hx he,?_,?_⟩
  · have hh := maximum_derivative hn (hc _ hy) hy hm
    rw [hB 1 le_rfl hn,Nat.cast_one,one_mul] at hh
    exact coefficient_lower hn hx' hh
  · have h₁ := hB n hn le_rfl
    have h₂ := hB (n-k) (by omega) (by omega)
    rw [← log_rim hR hkn.le hu hx hc hf hφ]
    rw [show area n u x = (Hess u x).det from md_top _ _] at h₁ ⊢
    exact radial_algebra (sq_pos_of_pos (w_pos x)) (hu.cap.Hess_posDef hy).det_pos
      (area_pos hu.cap (n-k) hy) hkn.le h₁ h₂

end CapillaryCurvature.Quotient
