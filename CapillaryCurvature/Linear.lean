import CapillaryCurvature.Equation
import CapillaryLp.PrincipalSlot
import CapillaryLp.MdOrder

/-! # The two partial derivatives of the cleared curvature equation -/
noncomputable section

open CapillaryLp Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Interior

variable {n k : ℕ} {t r : ℝ} {H P : Mat n} {a b : E n}

/-- Derivative with respect to the Hessian of the affine lift. -/
def A (k : ℕ) (t : ℝ) (H P : Mat n) : Mat n →L[ℝ] ℝ :=
  (n:ℝ) • slot n H P - (t * ((n-k:ℕ):ℝ)) • slot (n-k) H P

/-- Negative derivative with respect to the background Hessian. -/
def B (k : ℕ) (t : ℝ) (H P : Mat n) : Mat n →L[ℝ] ℝ :=
  (t * (k:ℝ)) • slot k P H

theorem A_apply (k : ℕ) (t : ℝ) (H P Y : Mat n) :
    A k t H P Y = n * slot n H P Y - t * ((n-k:ℕ):ℝ) * slot (n-k) H P Y := by
  simp [A]

theorem B_apply (k : ℕ) (t : ℝ) (H P Y : Mat n) :
    B k t H P Y = t * k * slot k P H Y := by simp [B]

theorem A_euler (hk : k < n) (he : md n H P = t * md (n-k) H P) :
    A k t H P H = k * (t * md (n-k) H P) := by
  rw [A_apply,slot_left (by omega) le_rfl,slot_left (by omega) (by omega),he,Nat.cast_sub hk.le]
  ring

theorem A_cross (hk : k < n) (hh : H.IsHermitian) (hp : P.IsHermitian)
    (he : act H a = r • act P a) (hb : ⟪b,a⟫ = 0) :
    A k t H P (symOuter (act P a) b) = 0 := by
  rw [A_apply,(slot_cross le_rfl hh hp he hb).resolve_right (by omega),
    (slot_cross (Nat.sub_le n k) hh hp he hb).resolve_right (by omega)]
  ring

/-- Infinitesimal covariance under congruence, in a principal direction.
This identity also proves the sign of the curvature linearization. -/
theorem AB_link (hk : k ≤ n) (hh : H.IsHermitian) (hp : P.IsHermitian)
    (he : md n H P = t * md (n-k) H P) (hr : act H a = r • act P a) (b : E n) :
    r * A k t H P (symOuter (act P a) b) = B k t H P (symOuter (act P a) b) := by
  have hn := md_outer (le_refl n) hh hp a b
  have hj := md_outer (Nat.sub_le n k) hh hp a b
  rw [hr,symOuter_smul,map_smul,smul_eq_mul,he,Nat.sub_self,Nat.cast_zero] at hn
  rw [hr,symOuter_smul,map_smul,smul_eq_mul,Nat.sub_sub_self hk] at hj
  rw [A_apply,B_apply]
  linear_combination hn - t * hj

theorem B_nonneg (ht : 0 ≤ t) (hh : H.PosDef) (hp : P.PosDef) (b : E n) :
    0 ≤ B k t H P (outer b b) := by
  rw [B_apply]
  exact mul_nonneg (by positivity) (slot_nn hp.posSemidef hh.posSemidef (outer_psd b) k)

end CapillaryCurvature.Interior
