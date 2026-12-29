import CapillaryCurvature.BaseDefs
import CapillaryLp.BaseFace
import CapillaryLp.Touch

/-! # The support function of the base and Lemma 3.2 -/
noncomputable section

open CapillaryLp Set Metric
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature

variable {n : ℕ} {R θ γ C M : ℝ} {u : E n → ℝ} {v x : E n}

/-- An extension of the support function of the base from the unit sphere. -/
def baseSupport (R : ℝ) (u : E n → ℝ) (v : E n) := u (R • v) / R

/-- Orthogonal projection of the gradient to the tangent space of the unit sphere. -/
def baseGrad (R : ℝ) (u : E n → ℝ) (v : E n) :=
  let g := gradient (baseSupport R u) v
  g - ⟪g,v⟫ • v

theorem rim_norm (hR : 0 < R) (hv : ‖v‖ = 1) : ‖R • v‖ = R := by
  rw [norm_smul,hv,mul_one,Real.norm_of_nonneg hR.le]

theorem rim_mem (hR : 0 < R) (hv : ‖v‖ = 1) : R • v ∈ disk n R :=
  mem_disk.mpr (rim_norm hR hv).le

theorem base_pos (hR : 0 < R) (hu : Positive R u) (hv : ‖v‖ = 1) :
    0 < baseSupport R u v :=
  div_pos (hu _ (rim_mem hR hv)) hR

theorem base_pair (hR : 0 < R) (hu : Cap R u) (hv : ‖v‖ = 1) :
    ⟪gradient u (R • v), v⟫ = baseSupport R u v := by
  have hh := hu.robin _ (rim_norm hR hv)
  rw [← inner_gradient_left,real_inner_smul_right] at hh
  rw [baseSupport,eq_div_iff hR.ne',mul_comm,hh]

theorem base_le (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hx : x ∈ disk n R)
    (hv : ‖v‖ = 1) : ⟪gradient u x, v⟫ ≤ baseSupport R u v := by
  have h := hu.le hx (rim_mem hR hv)
  simp only [plane,point,real_inner_smul_right] at h
  rw [baseSupport,le_div_iff₀ hR,mul_comm]
  exact (le_add_of_nonneg_right (hu.height_nn hn hx)).trans h

/-- The footprint is the horizontal face by CapillaryLp.base_mem. -/
theorem base_support_isGreatest (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hv : ‖v‖ = 1) :
    IsGreatest ((fun y => ⟪y,v⟫) '' footprint R u) (baseSupport R u v) := by
  refine ⟨⟨_,mem_image_of_mem _ (rim_mem hR hv),base_pair hR hu hv⟩,?_⟩
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact base_le hn hR hu hx hv

theorem base_gradient (hR : 0 < R) (hu : Cap R u) (hv : ‖v‖ = 1) :
    gradient (baseSupport R u) v = gradient u (R • v) := by
  have hd := ((hu.reg.diff (rim_mem hR hv)).hasFDerivAt.comp v
    ((hasFDerivAt_id (𝕜 := ℝ) v).const_smul R)).const_smul R⁻¹
  have he : baseSupport R u = R⁻¹ • (u ∘ (fun a : E n => R • a)) := by
    funext a
    simp [baseSupport,div_eq_mul_inv,mul_comm]
  apply ext_inner_right ℝ
  intro b
  rw [inner_gradient_left,inner_gradient_left,he,hd.fderiv]
  simp [hR.ne']

theorem base_grad_sq (hR : 0 < R) (hu : Cap R u) (hv : ‖v‖ = 1) :
    ‖baseGrad R u v‖ ^ 2 = ‖gradient u (R • v)‖ ^ 2 - baseSupport R u v ^ 2 := by
  simp only [baseGrad,base_gradient hR hu hv,base_pair hR hu hv]
  rw [norm_sub_sq_real,real_inner_smul_right,base_pair hR hu hv,norm_smul,hv,mul_one,
    Real.norm_eq_abs,sq_abs]
  ring

theorem sin_acute (hθ : Acute θ) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos,hθ.2])

theorem support_rim (hθ : Acute θ) (u : E n → ℝ) (hv : ‖v‖ = 1) :
    support u (Real.tan θ • v) = Real.sin θ * baseSupport (Real.tan θ) u v := by
  have h := hθ.tan_pos
  have ha : Real.tan θ * Real.cos θ = Real.sin θ := by
    rw [Real.tan_eq_sin_div_cos,div_mul_cancel₀ _ hθ.cos_pos.ne']
  rw [support,div_eq_mul_inv,inv_w_eq (rim_norm h hv),Real.inv_sqrt_one_add_tan_sq hθ.cos_pos,
    baseSupport,← ha]
  field_simp

/-- Lemma 3.2. The constant on the base contains the factor sin(θ)^γ. -/
theorem lemma_3_2 (hn : 0 < n) (hθ : Acute θ) (hu : Cap (Real.tan θ) u)
    (he : EvenOn (Real.tan θ) u) (hg : GradientBound (Real.tan θ) γ C M u)
    (hv : ‖v‖ = 1) :
    ‖baseGrad (Real.tan θ) u v‖ ^ 2 / baseSupport (Real.tan θ) u v ^ γ ≤
      C * Real.sin θ ^ γ * M ^ (2 - γ) := by
  have h := hθ.tan_pos
  have hp := base_pos h (fun _ hx => hu.support_pos hn h he hx) hv
  have hs := sin_acute hθ
  have hb := hg _ (rim_mem h hv)
  rw [height_boundary hu.robin (rim_norm h hv),support_rim hθ u hv,
    Real.mul_rpow hs.le hp.le,div_le_iff₀ (by positivity)] at hb
  rw [div_le_iff₀ (by positivity),base_grad_sq h hu hv]
  have hw : Real.sin θ * baseSupport (Real.tan θ) u v ≤ baseSupport (Real.tan θ) u v :=
    mul_le_of_le_one_left hp.le (Real.sin_le_one _)
  have hh := pow_le_pow_left₀ (mul_pos hs hp).le hw 2
  linarith only [hb,hh]

end CapillaryCurvature
