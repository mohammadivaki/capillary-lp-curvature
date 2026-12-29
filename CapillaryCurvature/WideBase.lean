import CapillaryCurvature.WideBaseGradient
import CapillaryLp.WideMixed

/-! # Lemma 3.2 at every contact angle -/

noncomputable section

open Set Metric Filter Topology CapillaryLp CapillaryLp.Wide
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature

variable {n : ℕ} {θ C γ : ℝ} {Γ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {v : E (n+1)}

namespace BasePlane

theorem support_maximum (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) :
    IsGreatest ((capSupport θ Γ ν) '' unitCap n θ)
      (sSup ((capSupport θ Γ ν) '' unitCap n θ)) := by
  obtain ⟨x,hx⟩ := h.connected.nonempty
  have hn := (translated_normal_bijective h hθ).mapsTo hx
  obtain ⟨q,hq,hm⟩ := (unitCap_compact n hθ).exists_isMaxOn
    ⟨_,hn⟩ (support_smooth h hθ).continuousOn
  have he : IsGreatest ((capSupport θ Γ ν) '' unitCap n θ) (capSupport θ Γ ν q) :=
    ⟨mem_image_of_mem _ hq,by rintro _ ⟨y,hy,rfl⟩; exact hm hy⟩
  rw [he.csSup_eq]
  exact he

private theorem projected_norm {x a : E (n+1)} (ha : ‖a‖ = 1) {s : ℝ} (hs : ⟪x,a⟫ = s) :
    ‖x - s • a‖^2 = ‖x‖^2 - s^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,hs,norm_smul,ha,mul_one,Real.norm_eq_abs,sq_abs]
  ring

/-- At the rim the two inverse Gauss maps have the same value.
Only the directions of the two projections differ. -/
theorem gradient_comparison (h : CapillarySurface θ Γ K ν) (hθ : Angle θ)
    (hv : v ∈ directions n) :
    ‖baseGradient K v‖ ^ 2 ≤ ‖capGradient θ Γ ν (Real.sin θ • v)‖ ^ 2 := by
  rw [base_gradient_eq h hθ hv,projected_norm hv.2 (support_eq h hθ hv).symm,
    capGradient,projected_norm (s:=capSupport θ Γ ν (Real.sin θ • v))
      (x:=inverseNormal θ Γ ν (Real.sin θ • v)) (mem_unitCap.mp (rim θ hv)).2 rfl,
    cap_support_eq h hθ hv,mul_pow]
  unfold contactPoint
  apply sub_le_sub_left
  exact mul_le_of_le_one_left (sq_nonneg _)
    (by nlinarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (Real.cos θ)])

end BasePlane

/-- Lemma 3.2 for 0 < θ < π. The estimate holds for every real γ.
The two gradients are tangent to their respective spheres and represent
the differentials by BasePlane.cap_gradient and BasePlane.base_gradient. -/
theorem lemma_3_2_all_angles (hθ : Angle θ) (h : CapillarySurface θ Γ K ν) (he : EvenSurface Γ)
    (hg : ∀ q ∈ unitCap n θ,
      ‖BasePlane.capGradient θ Γ ν q‖ ^ 2 / capSupport θ Γ ν q ^ γ ≤
        C * (sSup ((capSupport θ Γ ν) '' unitCap n θ)) ^ (2 - γ))
    (hv : v ∈ BasePlane.directions n) :
    ‖BasePlane.baseGradient K v‖ ^ 2 / BasePlane.support K v ^ γ ≤
      C * Real.sin θ ^ γ * (sSup ((capSupport θ Γ ν) '' unitCap n θ)) ^ (2 - γ) := by
  have hp := BasePlane.support_pos h hθ he hv
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hb := hg _ (BasePlane.rim θ hv)
  rw [BasePlane.cap_support_eq h hθ hv,Real.mul_rpow hs.le hp.le,
    div_le_iff₀ (by positivity)] at hb
  rw [div_le_iff₀ (by positivity)]
  exact (BasePlane.gradient_comparison h hθ hv).trans (hb.trans_eq (by ring))

end CapillaryCurvature
