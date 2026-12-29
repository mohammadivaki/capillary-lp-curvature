import CapillaryCurvature.ConvexDefs

/-! # Inverting the two forms in the mixed discriminant -/

noncomputable section

open CapillaryLp Matrix Set Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.QuotientEK

variable {n k : ℕ} {X Y P Q : Mat n}

theorem value_inverse (k : ℕ) (hx : X.PosDef) (hp : P.PosDef) :
    value k X P = md k X⁻¹ P⁻¹ * P.det := by
  have he := mixedDiscriminant_mul_left_right (copies n k P X) X⁻¹ P⁻¹
  have hm : (fun i ↦ X⁻¹ * copies n k P X i * P⁻¹) = copies n k X⁻¹ P⁻¹ := by
    funext i
    by_cases hi : i.val < k
    · simp [copies,hi,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne')]
    simp [copies,hi,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx.det_pos.ne')]
  rw [hm,det_nonsing_inv,det_nonsing_inv,Ring.inverse_eq_inv,Ring.inverse_eq_inv] at he
  rw [value,md,md,he]
  have hx' := hx.det_pos
  have hp' := hp.det_pos
  field_simp

end CapillaryCurvature.QuotientEK
