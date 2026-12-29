import CapillaryCurvature.Derivative
import CapillaryCurvature.PrincipalFrame
import CapillaryLp.Fourth

/-! # Ellipticity and reflection of the differentiated curvature equation -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace Set Filter Topology Matrix
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Regularity

variable {n m k : ℕ} {R p : ℝ} {α : ℝ≥0} {u v φ : E n → ℝ}
    {x : E n} {V : E n → E n} {A : E n → DualMat n}

open CapillaryCurvature.Interior CapillaryCurvature.Interior.Ortho

theorem positive_symbol {t : ℝ} (hk : 1 ≤ k) (hkn : k < n)
    (hh : (Hess u x).PosDef) (ht : 0 < t)
    (he : md n (Hess u x) (Hess w x) = t * md (n-k) (Hess u x) (Hess w x))
    {b : E n} (hb : b ≠ 0) :
    0 < Interior.A k t (Hess u x) (Hess w x) (CapillaryLp.outer b b) := by
  obtain ⟨V,d,ho,hpos,hr⟩ := principal_frame hh
  have hw (i : Fin n) : 0 < Interior.weight k t (Hess u x) x (V i) := by
    have hn : dual x (V i) ≠ 0 := by
      intro h
      have hh' := dual_pair x (V i) (V i)
      simp [h,ho i i] at hh'
    apply pos_of_mul_pos_right _ (hpos i).le
    rw [← link_weight hkn.le hh he (hr i),B_apply]
    exact mul_pos (mul_pos ht (by positivity)) (slot_pos_outer hk hkn (Hess_w_pos x) hh hn)
  have hn : ∃ i, ⟪b,V i⟫ ≠ 0 := by
    by_contra! h
    have h₀ := congrArg (fun z : E n => ⟪b,z⟫) (ho.expand b)
    simp only [inner_sum,real_inner_smul_right,h,mul_zero,Finset.sum_const_zero] at h₀
    exact hb (inner_self_eq_zero.mp h₀.symm)
  obtain ⟨i,hi⟩ := hn
  rw [ho.diagonal_sum (outer_psd b).isHermitian _ (fun j => A_zero hkn hh (hr j))]
  simp_rw [outer_form,← sq]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (hw i) (sq_pos_of_ne_zero hi)⟩

def symbol (k : ℕ) (p : ℝ) (φ u : E n → ℝ) (x : E n) : DualMat n :=
  Interior.A k (rhs p φ u x * n.choose k) (Hess u x) (Hess w x)

def background (k : ℕ) (p : ℝ) (φ u : E n → ℝ) (x : E n) : DualMat n :=
  Interior.B k (rhs p φ u x * n.choose k) (Hess u x) (Hess w x)

theorem principal (hr : RangeCondition R α) (hk : 1 ≤ k) (hkn : k < n)
    (hφ : Positive R φ) (hu : CapillaryCurvature.Solution R k p φ u)
    (hs : Regular R α m (symbol k p φ u)) :
    PrincipalPart R α (symbol k p φ u) := by
  refine ⟨hs.holds,fun x hx b hb => ?_,fun x hx M => ?_⟩
  · have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
    have ht := mul_pos (mul_pos (Real.rpow_pos_of_pos (support_pos hu.pos _ hx) (p-1))
      (hφ _ hx)) hc
    exact positive_symbol hk hkn (hu.cap.Hess_posDef hx) ht (hu.quotient hkn.le hx) hb
  · have hn := outer_ne hr.pos (show x ∈ DiskSpace.outer n R from hx.ge)
    have h (j : ℕ) := slot_mirror hn j (Hess u x) (Hess (model R) x) M
    have hm := model_cap n R
    simp only [Hess_mirror hr.pos hu.cap.reg hu.cap.robin hx,
      Hess_mirror hr.pos hm.reg hm.robin hx] at h
    simp only [Hess_model R] at h
    rw [symbol,A_apply,A_apply,h,h]

end CapillaryCurvature.Regularity
