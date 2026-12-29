import CapillaryCurvature.Domain
import CapillaryLp.LLNCoefficient

/-! # Strict ellipticity of the quotient on the positive definite cone -/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate CapillaryLp.DiskSpace
  CapillaryLp.DiskSpace.HolderModel Set Filter Topology Matrix
open scoped NNReal ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace CapillaryCurvature.Continuation.Symbol

open Interior Interior.Ortho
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
private theorem matrix_frame {H : Mat n} {x : E n} (hu : H.PosDef) :
    ∃ (V : Fin n → E n) (r : Fin n → ℝ), Ortho x V ∧ (∀ i, 0 < r i) ∧
      (∀ i, act H (V i) = r i • act (Hess w x) (V i)) := by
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
  have hh (i : Fin n) : act ((w x)⁻¹ • H) (V i) = r i • act (gMat x) (V i) := by
    rw [hr,act_mul,he,act_mul,diagonal_action,hv]
    simp [act,mulVec_smul]
  refine ⟨V,r,ho,fun i => ?_,fun i => ?_⟩
  · have hn : V i ≠ 0 := by
      intro hz
      have h := congrArg (fun y : E n => y i) (he i)
      simp [hz,act,e] at h
    have hp : 0 < form ((w x)⁻¹ • H) (V i) (V i) := by
      simpa only [form,star_trivial] using
        ht.dotProduct_mulVec_pos (show (V i).ofLp ≠ 0 by simpa)
    rw [← inner_act,hh,real_inner_smul_left,← metric_inner,ho i i,ite_eq_left rfl,mul_one] at hp
    exact hp
  · have hs := hh i
    rw [gMat_eq,act_smul,act_smul,smul_comm (r i)] at hs
    exact smul_right_injective (E n) hw.ne' hs

variable {k : ℕ} {x b : E n} {H : Mat n} {t : ℝ}

/-- The diagonal coefficients of the cleared quotient are positive. -/
theorem weight_pos (hk : 1 ≤ k) (hkn : k < n) (hh : H.PosDef)
    (ht : 0 < t) (he : md n H (Hess w x) = t * md (n-k) H (Hess w x))
    {a : E n} {d : ℝ} (ha : metric x a a = 1)
    (hr : act H a = d • act (Hess w x) a) (hd : 0 < d) :
    0 < weight k t H x a := by
  have hn : dual x a ≠ 0 := by
    intro hz
    rw [← dual_pair, hz, inner_zero_left] at ha
    exact zero_ne_one ha
  have hw := Hess_w_pos x
  have hl := slot_pos_weak hk hkn hw.posSemidef hh (md_pos hw hh k) hn
  apply pos_of_mul_pos_right _ hd.le
  rw [← link_weight hkn.le hh he hr, B_apply]
  exact mul_pos (mul_pos ht (by positivity)) hl

theorem cleared_pos (hk : 1 ≤ k) (hkn : k < n) (hh : H.PosDef)
    (ht : 0 < t) (he : md n H (Hess w x) = t * md (n-k) H (Hess w x))
    (hb : b ≠ 0) : 0 < Interior.A k t H (Hess w x) (outer b b) := by
  obtain ⟨V,d,ho,hpos,hr⟩ := matrix_frame (x:=x) hh
  have hi : ∃ i, ⟪b,V i⟫ ≠ 0 := by
    by_contra! hz
    have hg := congrArg (fun y : E n ↦ ⟪b,y⟫) (ho.expand b)
    simp only [inner_sum,real_inner_smul_right,hz,mul_zero,Finset.sum_const_zero] at hg
    exact hb (inner_self_eq_zero.mp hg.symm)
  obtain ⟨i,hi⟩ := hi
  rw [ho.diagonal_sum (outer_psd b).isHermitian _ (fun j => A_zero hkn hh (hr j))]
  have hv (j : Fin n) := weight_pos hk hkn hh ht he
    (by rw [ho j j, ite_eq_left rfl]) (hr j) (hpos j)
  simp only [outer_form, ← pow_two]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hv j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (hv i) (sq_pos_of_ne_zero hi)⟩

end CapillaryCurvature.Continuation.Symbol
