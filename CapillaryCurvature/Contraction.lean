import CapillaryCurvature.InteriorFrame
import CapillaryLp.AdaptedFrame

/-! # Contraction in a principal frame
Adapted from the boundary frame computation in CapillaryLp.AdaptedFrame. -/
noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Interior.Ortho

variable {n : ℕ} {x : E n} {V : Fin n → E n}

def dual (x a : E n) := (w x)⁻¹ • act (Hess w x) a

theorem dual_pair (x v a : E n) : ⟪dual x v,a⟫ = metric x v a := by
  rw [dual,real_inner_smul_left,inner_act,form_Hess (w_cd2 x),metric_eq,inv_mul_eq_div]

variable {Y : Mat n}

private theorem self_adjoint (hY : Y.IsHermitian) (a b : E n) : ⟪act Y a,b⟫ = ⟪a,act Y b⟫ := by
  rw [real_inner_comm (act Y b) a,inner_act,inner_act,TraceEstimate.symm_form hY]

private theorem tensor_form (a b v z : E n) :
    form (symOuter a b) v z = ⟪b,v⟫ * ⟪a,z⟫ + ⟪a,v⟫ * ⟪b,z⟫ := by
  rw [symOuter,form_add,outer_form,outer_form]

private theorem tensor_ext {H Y : Mat n} (he : ∀ b c, form H b c = form Y b c) : H = Y := by
  ext i j
  simpa [form,e,Matrix.mulVec,dotProduct] using he (e j) (e i)

private theorem sym_expand (ho : Ortho x V) (hY : Y.IsHermitian) :
    ∑ i, symOuter (dual x (V i)) (act Y (V i)) = Y + Y := by
  have hs (a b : E n) :
      ∑ i, ⟪dual x (V i),a⟫ * ⟪act Y (V i),b⟫ = form Y a b := by
    simp_rw [dual_pair,self_adjoint hY]
    have hh := congrArg (fun z : E n => ⟪z,act Y b⟫) (ho.expand' a)
    simp only [sum_inner,real_inner_smul_left] at hh
    exact hh.trans ((self_adjoint hY _ _).symm.trans (inner_act _ _ _))
  apply tensor_ext
  intro a b
  rw [form_add]
  have hsum {ι : Type} [Fintype ι] (A : ι → Mat n) :
      form (∑ i, A i) a b = ∑ i, form (A i) a b := by
    simp only [form,Matrix.sum_mulVec,dotProduct_sum]
  rw [hsum]
  simp_rw [tensor_form,mul_comm ⟪act Y _,a⟫]
  rw [Finset.sum_add_distrib,hs,hs,TraceEstimate.symm_form hY b a]

/-- A linear form with vanishing mixed entries contracts against the diagonal
of a symmetric tensor in the orthonormal frame. -/
theorem diagonal_sum (ho : Ortho x V) (hY : Y.IsHermitian)
    (L : Mat n →L[ℝ] ℝ)
    (hc : ∀ i, ∀ b : E n, ⟪b,V i⟫ = 0 → L (symOuter (dual x (V i)) b) = 0) :
    L Y = ∑ i, L (outer (dual x (V i)) (dual x (V i))) * form Y (V i) (V i) := by
  have hh := congrArg L (ho.sym_expand hY)
  rw [map_sum,map_add] at hh
  have he (i : Fin n) :
      L (symOuter (dual x (V i)) (act Y (V i))) =
        2 * (L (outer (dual x (V i)) (dual x (V i))) * form Y (V i) (V i)) := by
    let a := V i
    let v := dual x (V i)
    have hz : ⟪act Y a - form Y a a • v,a⟫ = 0 := by
      rw [inner_sub_left,inner_act,real_inner_smul_left,dual_pair,show metric x (V i) (V i) = 1 by simp [ho i i],
        mul_one,sub_self]
    have hm := hc i _ hz
    have hs : symOuter v (act Y a - form Y a a • v) =
        symOuter v (act Y a) - form Y a a • (outer v v + outer v v) := by
      simp only [symOuter,outer,WithLp.ofLp_sub,WithLp.ofLp_smul,sub_vecMulVec,
        vecMulVec_sub,smul_vecMulVec,vecMulVec_smul,smul_add]
      abel
    change L (symOuter v (act Y a - form Y a a • v)) = 0 at hm
    rw [hs,map_sub,map_smul,map_add,smul_eq_mul] at hm
    change L (symOuter v (act Y a)) = 2 * (L (outer v v) * form Y a a)
    linear_combination hm
  simp_rw [he] at hh
  rw [← Finset.mul_sum] at hh
  linarith only [hh]


end CapillaryCurvature.Interior.Ortho
