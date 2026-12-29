import CapillaryCurvature.WideBaseSupport
import CapillaryCurvature.WideBaseDifferential

/-! # Differentiating the ordinary support function of the base -/

noncomputable section

open Set Metric Filter Topology CapillaryLp CapillaryLp.Wide
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature.BasePlane

variable {n : ℕ} {θ : ℝ} {Γ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {v y : E (n+1)}

/-- Project the gradient of the one-homogeneous support function
to the tangent space of the horizontal unit sphere. -/
def baseGradient (K : Solid (n+1)) (v : E (n+1)) :=
  gradient (support K) v - ⟪gradient (support K) v,v⟫ • v

private def hor (v : E (n+1)) := v - ⟪v,vertical n⟫ • vertical n

private def unitHor (v : E (n+1)) := ‖hor v‖⁻¹ • hor v

private theorem unit_mem (hv : hor v ≠ 0) : unitHor v ∈ directions n := by
  have he : ⟪hor v,vertical n⟫ = 0 := by
    rw [hor,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      vertical_unit,one_pow,mul_one,sub_self]
  constructor
  · change ⟪unitHor v,vertical n⟫ = 0
    rw [unitHor,real_inner_smul_left,he,mul_zero]
  · rw [unitHor,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private theorem unit_inner (v : E (n+1)) (hy : y ∈ ground n) :
    ⟪y,unitHor v⟫ = ‖hor v‖⁻¹ * ⟪y,v⟫ := by
  rw [unitHor,real_inner_smul_right,hor,inner_sub_right,real_inner_smul_right,
    show ⟪y,vertical n⟫ = 0 from hy,mul_zero,sub_zero]

private theorem hor_max (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hv : hor v ≠ 0) :
    IsGreatest ((fun y => ⟪y,v⟫) '' face K) ⟪contactPoint θ Γ ν (unitHor v),v⟫ := by
  have hu := unit_mem hv
  have hx := (contact_mem h hθ hu).2
  refine ⟨mem_image_of_mem _ hx,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have hh : ⟪y,unitHor v⟫ ≤ ⟪contactPoint θ Γ ν (unitHor v),unitHor v⟫ :=
    (contact_max h hθ hu).2 (mem_image_of_mem _ hy)
  rw [unit_inner _ hy.2,unit_inner _ hx.2] at hh
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr (norm_pos_iff.mpr hv))).mp hh

private theorem continuous_hor : Continuous (hor (n:=n)) := by
  unfold hor
  fun_prop

private theorem continuous_contact (h : CapillarySurface θ Γ K ν) (hθ : Angle θ)
    (hv' : hor v ≠ 0) : ContinuousAt (contactPoint θ Γ ν ∘ unitHor) v := by
  have hc : ContinuousAt hor v := continuous_hor.continuousAt
  have hc' : ContinuousAt unitHor v := (hc.norm.inv₀ (norm_ne_zero_iff.mpr hv')).smul hc
  let g (y : E (n+1)) := Real.sin θ • unitHor y
  have hg : ContinuousAt g v := by
    exact (continuousAt_const (y := Real.sin θ)).smul hc'
  have hl : Tendsto g (𝓝 v) (𝓝[unitCap n θ] (g v)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hg.tendsto,?_⟩
    filter_upwards [hc.eventually_ne hv'] with y hy
    exact rim θ (unit_mem hy)
  exact ((inverse_smooth h hθ).continuousOn (g v) (rim θ (unit_mem hv'))).tendsto.comp hl

/-- At each horizontal unit vector, the derivative of the ordinary
support function is represented by the contact point of the cap. -/
theorem derivative_support (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hv : v ∈ directions n) :
    HasFDerivAt (support K) (innerSL ℝ (contactPoint θ Γ ν v)) v := by
  have he : hor v = v := by
    rw [hor,show ⟪v,vertical n⟫ = 0 from hv.1,zero_smul,sub_zero]
  have hev : unitHor v = v := by rw [unitHor,he,hv.2,inv_one,one_smul]
  have hn : ‖hor v‖ ≠ 0 := by rw [he,hv.2]; norm_num
  have hv' := norm_ne_zero_iff.mp hn
  have hc : ContinuousAt hor v := continuous_hor.continuousAt
  have hh : ∀ᶠ y in 𝓝 v, hor y ≠ 0 := hc.eventually_ne hv'
  let X := contactPoint θ Γ ν ∘ unitHor
  have hX : ContinuousAt X v := continuous_contact h hθ hv'
  have heX : X v = contactPoint θ Γ ν v := by simp [X,hev]
  rw [← heX, ← hasFDerivWithinAt_univ]
  apply derivative_of_contact hX.continuousWithinAt
  rw [nhdsWithin_univ]
  filter_upwards [hh] with y hy
  have hy' : support K y = ⟪X y,y⟫ := (hor_max h hθ hy).csSup_eq
  have hv'' : support K v = ⟪X v,v⟫ := (hor_max h hθ hv').csSup_eq
  have h₁ : ⟪X v,y⟫ ≤ ⟪X y,y⟫ :=
    (hor_max h hθ hy).2 (mem_image_of_mem _ (contact_mem h hθ (unit_mem hv')).2)
  have h₂ : ⟪X y,v⟫ ≤ ⟪X v,v⟫ :=
    (hor_max h hθ hv').2 (mem_image_of_mem _ (contact_mem h hθ (unit_mem hy)).2)
  rw [inner_sub_right,inner_sub_right,hy',hv'']
  exact ⟨sub_le_sub_right h₁ _,sub_le_sub_left h₂ _⟩

theorem gradient_eq (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hv : v ∈ directions n) :
    gradient (support K) v = contactPoint θ Γ ν v := by
  apply ext_inner_right ℝ
  intro z
  rw [inner_gradient_left,(derivative_support h hθ hv).fderiv]
  rfl

theorem base_gradient_eq (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hv : v ∈ directions n) :
    baseGradient K v = contactPoint θ Γ ν v - support K v • v := by
  rw [baseGradient,gradient_eq h hθ hv,support_eq h hθ hv]

/-- The gradient is horizontal, tangent to the sphere and represents
the differential of the restriction of the support to the sphere. -/
theorem base_gradient (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hv : v ∈ directions n) :
    baseGradient K v ∈ ground n ∧ ⟪baseGradient K v,v⟫ = 0 ∧
    HasFDerivWithinAt (support K) (innerSL ℝ (baseGradient K v)) (directions n) v := by
  rw [base_gradient_eq h hθ hv]
  refine ⟨?_,?_,?_⟩
  · change ⟪contactPoint θ Γ ν v - support K v • v,vertical n⟫ = 0
    rw [inner_sub_left,real_inner_smul_left,show ⟪v,vertical n⟫ = 0 from hv.1,mul_zero,sub_zero]
    exact (contact_mem h hθ hv).2.2
  · rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hv.2,one_pow,mul_one,
      support_eq h hθ hv,sub_self]
  · have hh (y) (hy : y ∈ directions n) : ‖y + 0‖ = 1 := by rw [add_zero,hy.2]
    simpa using tangent_derivative hv hh (derivative_support h hθ hv).hasFDerivWithinAt

end CapillaryCurvature.BasePlane
