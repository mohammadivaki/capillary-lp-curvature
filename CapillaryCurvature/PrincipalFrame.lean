import CapillaryCurvature.InteriorChart
import CapillaryLp.Diagonal

/-! # A spherical orthonormal frame of principal directions -/

noncomputable section

open CapillaryLp Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Interior

variable {n : ℕ}

private theorem transpose_inner (J : Mat n) (a b : E n) :
    ⟪act J a,b⟫ = ⟪a,act Jᵀ b⟫ := by
  rw [inner_act,form,dotProduct_mulVec,← mulVec_transpose,
    EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  rfl

private theorem diagonal_action (r : Fin n → ℝ) (i : Fin n) :
    act (diagonal r) (e i) = r i • e i := by
  ext j
  by_cases he : j = i
  · subst j
    simp [act,e]
  · simp [act,e,he]

private theorem metric_inner (x a b : E n) : metric x a b = ⟪act (gMat x) a,b⟫ := by
  rw [metric_eq,inner_act,gMat_eq,form_smul,form_Hess (w_cd2 x),div_eq_inv_mul]

/-- At each point of strict convexity, the principal radii are positive.
The frame is orthonormal in the round metric of the cap. -/
theorem principal_frame {u : E n → ℝ} {x : E n} (hu : (Hess u x).PosDef) :
    ∃ (V : Fin n → E n) (r : Fin n → ℝ), Ortho x V ∧ (∀ i, 0 < r i) ∧
      (∀ i, act (Hess u x) (V i) = r i • act (Hess w x) (V i)) := by
  have hw := inv_pos.mpr (w_pos x)
  have ht := hu.smul hw
  obtain ⟨J,r,hg,hr,_⟩ := simultaneous (gMat_pos x) ht.isHermitian
  have hd : IsUnit Jᵀ.det := by
    have hh : IsUnit (J.det * Jᵀ.det) := by
      rw [← det_mul,← hg]
      exact isUnit_iff_ne_zero.mpr (gMat_pos x).det_pos.ne'
    exact isUnit_of_mul_isUnit_right hh
  let V (i : Fin n) := act (Jᵀ)⁻¹ (e i)
  have he (i : Fin n) : act Jᵀ (V i) = e i := by
    rw [show V i = _ from rfl,← act_mul,Matrix.mul_nonsing_inv _ hd,act_one]
  have hv (i : Fin n) : act (gMat x) (V i) = act J (e i) := by
    rw [hg,act_mul,he]
  have ho : Ortho x V := by
    intro i j
    rw [metric_inner,hv,transpose_inner,he]
    simp [e,eq_comm]
  have hh (i : Fin n) : act ((w x)⁻¹ • Hess u x) (V i) = r i • act (gMat x) (V i) := by
    rw [hr,act_mul,he,act_mul,diagonal_action,hv]
    simp [act,mulVec_smul]
  refine ⟨V,r,ho,fun i => ?_,fun i => ?_⟩
  · have hn : V i ≠ 0 := by
      intro hz
      have h := congrArg (fun y : E n => y i) (he i)
      simp [hz,act,e] at h
    have hp : 0 < form ((w x)⁻¹ • Hess u x) (V i) (V i) := by
      simpa only [form,star_trivial] using
        ht.dotProduct_mulVec_pos (show (V i).ofLp ≠ 0 by simpa)
    rw [← inner_act,hh,real_inner_smul_left,← metric_inner,ho i i,ite_eq_left rfl,mul_one] at hp
    exact hp
  · have hs := hh i
    rw [gMat_eq,act_smul,act_smul,smul_comm (r i)] at hs
    exact smul_right_injective (E n) hw.ne' hs

end CapillaryCurvature.Interior
