import CapillaryLp.TranslatedGauss

/-! # The spherical gradients of support functions

The derivative is the scalar product with the supporting point.
Projection to the tangent space yields the gradient in the round metric.
The argument applies up to the boundary of the translated cap. -/

noncomputable section

open Set Metric Filter Topology CapillaryLp CapillaryLp.Wide
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature.BasePlane

variable {n : ℕ} {S : Set (E n)} {x a b : E n} {f : E n → ℝ} {X : E n → E n}

/-- Differentiate the maximum of the scalar product along a continuous
choice of supporting points. -/
theorem derivative_of_contact (hX : ContinuousWithinAt X S x)
    (hy : ∀ᶠ y in 𝓝[S] x, ⟪X x,y-x⟫ ≤ f y - f x ∧ f y - f x ≤ ⟪X y,y-x⟫) :
    HasFDerivWithinAt f (innerSL ℝ (X x)) S x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hh := hX.tendsto.eventually (eventually_mem_set.mpr (ball_mem_nhds (X x) hε))
  filter_upwards [hh,hy] with y h h'
  rw [mem_ball,dist_eq_norm] at h
  change ‖f y - f x - ⟪X x,y-x⟫‖ ≤ ε * ‖y-x‖
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h'.1)]
  refine (sub_le_sub_right h'.2 _).trans ?_
  rw [← inner_sub_left]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))

/-- The normal covector vanishes on the translated unit sphere. -/
private theorem normal_derivative (hx : x ∈ S) (hs : ∀ y ∈ S, ‖y+a‖ = 1) :
    HasFDerivWithinAt (fun _ => (0:ℝ)) (innerSL ℝ (x+a)) S x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (show 0 < 2 * ε by positivity))] with y hy h
  rw [mem_ball,dist_eq_norm] at h
  have hh := norm_add_sq_real (x+a) (y-x)
  rw [show x+a+(y-x) = y+a by abel,hs y hy,hs x hx] at hh
  change ‖(0:ℝ) - 0 - ⟪x+a,y-x⟫‖ ≤ ε * ‖y-x‖
  rw [show (0:ℝ) - 0 - ⟪x+a,y-x⟫ = ‖y-x‖^2 / 2 by linarith,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h.le (norm_nonneg (y-x))]

/-- Subtracting the normal component preserves the differential on the sphere. -/
theorem tangent_derivative (hx : x ∈ S) (hs : ∀ y ∈ S, ‖y+a‖ = 1)
    (hf : HasFDerivWithinAt f (innerSL ℝ b) S x) :
    HasFDerivWithinAt f (innerSL ℝ (b - f x • (x+a))) S x := by
  have hd := hf.sub ((normal_derivative hx hs).const_smul (f x))
  have he : innerSL ℝ (b - f x • (x+a)) =
      innerSL ℝ b - f x • innerSL ℝ (x+a) := by
    ext z
    change ⟪b - f x • (x+a),z⟫ = ⟪b,z⟫ - f x * ⟪x+a,z⟫
    rw [inner_sub_left,real_inner_smul_left]
  rw [he]
  exact hd.congr (by intro y _; simp) (by simp)

variable {θ : ℝ} {Γ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {q : E (n+1)}

/-- The tangent component of the inverse capillary Gauss map. -/
def capGradient (θ : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) (q : E (n+1)) :=
  inverseNormal θ Γ ν q - capSupport θ Γ ν q • translate θ q

theorem cap_gradient (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hq : q ∈ unitCap n θ) :
    ⟪capGradient θ Γ ν q,translate θ q⟫ = 0 ∧
    HasFDerivWithinAt (capSupport θ Γ ν) (innerSL ℝ (capGradient θ Γ ν q)) (unitCap n θ) q := by
  have hs (y) (hy : y ∈ unitCap n θ) : ‖translate θ y‖ = 1 := (mem_unitCap.mp hy).2
  constructor
  · rw [capGradient,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      hs _ hq,one_pow,mul_one,capSupport,sub_self]
  unfold capGradient translate
  apply tangent_derivative (a:=Real.cos θ • vertical n) hq hs
  apply derivative_of_contact (X:=inverseNormal θ Γ ν) ((inverse_smooth h hθ).continuousOn q hq)
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h₁ := (support_max h hθ hy).1.2
    (mem_image_of_mem _ (inverse_right h hθ hq).1)
  have h₂ := (support_max h hθ hq).1.2
    (mem_image_of_mem _ (inverse_right h hθ hy).1)
  rw [show y-q = translate θ y - translate θ q by simp [translate],
    inner_sub_right,inner_sub_right]
  constructor
  · exact sub_le_sub_right h₁ (capSupport θ Γ ν q)
  · exact sub_le_sub_left h₂ (capSupport θ Γ ν y)

end CapillaryCurvature.BasePlane
