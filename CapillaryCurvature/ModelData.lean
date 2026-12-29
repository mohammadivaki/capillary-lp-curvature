import CapillaryCurvature.Equation
import CapillaryLp.Ratio

/-! # The initial datum and the model cap -/
noncomputable section

open CapillaryLp Set
open scoped ContDiff

namespace CapillaryCurvature

variable {n k : ℕ} {R p : ℝ} {u : E n → ℝ} {x : E n}

def modelData (k : ℕ) (R p : ℝ) (x : E n) :=
  (ell R x ^ (p-1) * (n.choose k : ℝ))⁻¹

theorem modelData_positive (hR : 0 < R) (hk : k ≤ n) (p : ℝ) :
    Positive R (modelData (n:=n) k R p) := by
  intro x _
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  exact inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos (ell_pos hR x) _) hc)

theorem modelData_contDiff (hR : 0 < R) (hk : k ≤ n) (p : ℝ) :
    ContDiff ℝ ∞ (modelData (n:=n) k R p) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have he : ContDiffAt ℝ ∞ (ell R) x :=
    (model_smooth R).contDiffAt.div w_smooth.contDiffAt (w_pos x).ne'
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  exact ((he.rpow_const_of_ne (p:=p-1) (ell_pos hR x).ne').mul
    (contDiffAt_const (c:=(n.choose k:ℝ)))).inv
    (mul_pos (Real.rpow_pos_of_pos (ell_pos hR x) _) hc).ne'

theorem modelData_smooth (hR : 0 < R) (hk : k ≤ n) (p : ℝ) :
    Smooth R (modelData (n:=n) k R p) :=
  fun _ _ => (modelData_contDiff hR hk p).contDiffAt

theorem modelData_even (n k : ℕ) (R p : ℝ) :
    EvenOn R (modelData (n:=n) k R p) := by
  intro x hx
  simp only [modelData,ell,support,model_even n R _ hx,w_neg]

theorem model_curvature (k : ℕ) (R : ℝ) (x : E n) :
    curvature k (model R) x = (n.choose k : ℝ) := by
  rw [curvature,mixedHess,Hess_model,md_self,mul_div_cancel_right₀ _ (Hess_w_pos x).det_pos.ne']

theorem model_solution (hR : 0 < R) (hk : k ≤ n) (p : ℝ) :
    Solution R k p (modelData (n:=n) k R p) (model R) := by
  refine ⟨model_cap _ _,model_positive n hR,fun x _ => ?_⟩
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [modelData,model_curvature,mul_assoc]
  exact inv_mul_cancel₀ (mul_pos (Real.rpow_pos_of_pos (ell_pos hR x) _) hc).ne'

/-- The normalized k-th mean curvature is the (1 − p)-th power of the
ratio of the two supports. In area coordinates its denominator is the determinant. -/
theorem Solution.model_area (h : Solution R k p (modelData k R p) u)
    (hR : 0 < R) (hk : k ≤ n) (hx : x ∈ disk n R) :
    area (n-k) u x = (u x / model R x) ^ (1-p) * area n u x := by
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hs := support_pos h.pos _ hx
  have he := ell_pos hR x
  have hd := (h.cap.Hess_posDef hx).det_pos
  have hq := h.eqn x hx
  rw [modelData,curvature,mixedHess,md_rev _ _ hk] at hq
  rw [← ratio_eq,ratio,show 1-p = -(p-1) by ring,Real.rpow_neg (div_pos hs he).le,
    Real.div_rpow hs.le he.le,area,area,mixedHess,mixedHess,md_top]
  field_simp at hq ⊢
  linarith only [hq]

end CapillaryCurvature
