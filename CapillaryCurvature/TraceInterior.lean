import CapillaryCurvature.TraceCompare
import CapillaryCurvature.TraceContraction
import CapillaryCurvature.GradientProduct

/-! # The bound at an interior maximum of the sum of the principal radii -/

noncomputable section

open Set Metric Filter Topology Matrix CapillaryLp CapillaryLp.TraceEstimate
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Quotient

variable {n k : ℕ} {R p A B D : ℝ} {u φ f : E n → ℝ} {x : E n}

theorem log_laplace (hf : ContDiffAt ℝ 2 f x) (hp : 0 < f x) :
    laplace (fun y => Real.log (f y)) x = laplace f x / f x - gradSq f x / f x ^ 2 := by
  have hh := centered_cd hf
  have hp' : 0 < (f ∘ recenter x) 0 := by simpa
  have hi := hf.log hp.ne'
  have he : covMatrix (fun y => Real.log (f y)) x =
      (f x)⁻¹ • covMatrix f x - (f x ^ 2)⁻¹ • outer (gradient f x) (gradient f x) := by
    rw [centered_matrix hi,centered_matrix hf]
    refine diag_ext (isHermitian_hessianMatrix (centered_cd hi))
      (((isHermitian_hessianMatrix hh).smul (star_trivial _)).sub
        ((outer_psd _).isHermitian.smul (star_trivial _))) fun b => ?_
    rw [form_Hess (centered_cd hi),form_sub,form_smul,form_smul,form_Hess hh,outer_form,
      inner_gradient_left]
    have hj := jet_log (Jet.along hh b) (by simpa using hp')
    have h := (Jet.along (centered_cd hi) b).unique hj
    simp only [zero_smul,add_zero,Function.comp_apply,recenter_zero,centered_first hf] at h
    change DD _ 0 b b = _
    erw [h]
    unfold DD D2
    field_simp
  rw [laplace,he,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,gradSq_eq_gradPair,
    gradPair,symOuter,map_add,laplace]
  ring

theorem logData_laplace (hn : 1 ≤ n) (hu : ContDiffAt ℝ 2 u x) (hs : 0 < support u x)
    (hf : ContDiffAt ℝ 2 φ x) (hp : 0 < φ x) :
    laplace (logData k p φ u) x =
      (p-1) * (sigma 1 u x / support u x - n - gradSq (support u) x / support u x ^ 2) +
        laplace (fun y => Real.log (φ y)) x := by
  let f y := Real.log (support u y)
  let g y := Real.log (φ y)
  have hc : ContDiffAt ℝ 2 f x := (support_cd2 hu).log hs.ne'
  have hd : ContDiffAt ℝ 2 g x := hf.log hp.ne'
  have he : covMatrix (logData k p φ u) x = (p-1) • covMatrix f x + covMatrix g x := by
    rw [centered_matrix (logData_cd k p hu hs hf hp),centered_matrix hc,centered_matrix hd]
    have hE : logData k p φ u ∘ recenter x =
        ((p-1) • (f ∘ recenter x) + (g ∘ recenter x)) +
        (fun _ => Real.log (n.choose k:ℝ)) := rfl
    have h₀ : Hess (fun _ : E n => Real.log (n.choose k:ℝ)) 0 = 0 := by
      ext i j
      simp
    have hj : ContDiffAt ℝ 2 ((p-1) • (f ∘ recenter x)) 0 :=
      contDiffAt_const.smul (centered_cd hc)
    have hsum : ContDiffAt ℝ 2 ((p-1) • (f ∘ recenter x) + (g ∘ recenter x)) 0 :=
      hj.add (centered_cd hd)
    rw [hE,Hess_add hsum (contDiffAt_const (c:=Real.log (n.choose k:ℝ))),h₀,add_zero,
      Hess_add hj (centered_cd hd),Hess_smul (centered_cd hc)]
  rw [laplace,he,map_add,map_smul,smul_eq_mul]
  change (p-1) * laplace (fun y => Real.log (support u y)) x + laplace g x = _
  rw [log_laplace (support_cd2 hu) hs,laplace_support hn hu,sub_div,
    mul_div_cancel_right₀ _ hs.ne']

theorem trace_nonneg (hn : 1 ≤ n) (hu : Cap R u) (hx : x ∈ disk n R) :
    0 ≤ sigma 1 u x := by
  have := area_pos hu 1 hx
  have := (Hess_w_pos x).det_pos
  rw [sigma,Nat.choose_one_right]
  positivity

theorem interior (hk : 1 ≤ k) (hkn : k < n) (hp : 1 ≤ p) (hu : Solution R k p φ u)
    (hx : ‖x‖ < R) (hc : ContDiffAt ℝ 4 u x) (hf : ContDiffAt ℝ 2 φ x)
    (hφ : Positive R φ) (hA : 1 ≤ A)
    (ha : (Hess u x).det ≤ A * area (n-k) u x)
    (hb : gradSq (support u) x / support u x ^ 2 ≤ B)
    (hd : -D ≤ laplace (fun y => Real.log (φ y)) x)
    (hm : IsMaxOn (sigma 1 u) (disk n R) x) :
    sigma 1 u x ≤ A * (n * (k:ℝ) + (p-1)*(n+B) + D) := by
  have hn := hk.trans hkn.le
  have hy := mem_disk.mpr hx.le
  have hh := hu.cap.Hess_posDef hy
  have hw := Hess_w_pos x
  have hs := support_pos hu.pos _ hy
  have h₀ := hu.cap.reg _ hy
  have hi := trace_contraction hk hkn hu.cap hx hc (logData_cd k p h₀ hs hf (hφ _ hy))
    (logData_second hk hkn.le hu hx hc hφ)
  rw [logData_laplace hn h₀ hs hf (hφ _ hy)] at hi
  have hl := linear_nn hk hkn.le hh hw (at_max hn hx hc hm)
  have hl' : linear k (Hess u x) (Hess w x) (covMatrix (sigma 1 u) x) ≤ 0 := by
    simp only [linear,map_neg,mul_neg,neg_div] at hl ⊢
    linarith only [hl]
  have hσ := trace_nonneg hn hu.cap hy
  have h₁ := linear_trace hk hkn hh hw hA ha
  have h₂ : linear k (Hess u x) (Hess w x) (Hess w x) * sigma 1 u x ≤
      n * (k:ℝ) + (p-1)*(n+B) + D := by
    linarith only [hi,hd,mul_nonpos_of_nonneg_of_nonpos (w_pos x).le hl',
      mul_nonneg (sub_nonneg.mpr hp) (div_nonneg hσ hs.le),
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp)]
  have he := le_mul_of_one_le_left hσ h₁
  rw [mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hA))

end CapillaryCurvature.Quotient
