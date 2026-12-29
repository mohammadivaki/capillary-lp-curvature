import CapillaryCurvature.AprioriPath
import CapillaryCurvature.ConvexDefs
import CapillaryLp.PathHolder

/-! # Uniform lower bounds and Lipschitz estimates for Evans–Krylov -/

noncomputable section

open CapillaryLp Matrix Set Filter Topology
open scoped NNReal ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace CapillaryCurvature.QuotientEK

variable {n k : ℕ} {R p a b d B t : ℝ} {u φ f : E n → ℝ} {x : E n}

/-- The nonzero lower support bound also bounds the affine lift from below. -/
theorem lift_between (ha : 0 < a) (hb : 0 < b) (hx : x ∈ disk n R)
    (hu : a ≤ support u x ∧ support u x ≤ b) :
    a ≤ u x ∧ u x ≤ b * Real.sqrt (1 + R^2) := by
  have hw := w_pos x
  exact ⟨(le_mul_of_one_le_right ha.le (one_le_w x)).trans
    ((le_div_iff₀ hw).mp hu.1), ((div_le_iff₀ hw).mp hu.2).trans
      (mul_le_mul_of_nonneg_left (w_le hx) hb.le)⟩

theorem first_bound (hR : 0 < R) (hu : C2 R u) (he : EvenOn R u)
    (hB : 0 < B) (h₂ : ∀ x ∈ disk n R, ‖D2 u x‖ ≤ B) (hx : x ∈ disk n R) :
    ‖fderiv ℝ u x‖ ≤ B * R := by
  have hz := zero_mem_disk n hR.le
  have hg := even_grad hR hu he hz
  rw [neg_zero] at hg
  have h₀ : fderiv ℝ u 0 = 0 := by
    ext v
    have h := congrArg (fun y : E n ↦ ⟪y,v⟫) hg
    simp only [inner_neg_left] at h
    rw [← inner_gradient_left]
    exact neg_eq_self.mp h.symm
  have hl : LipschitzOnWith ⟨B,hB.le⟩ (fderiv ℝ u) (disk n R) :=
    (disk_convex _ _).lipschitzOnWith_of_nnNorm_fderiv_le (fun _ hx => hu.diffD hx)
      (fun _ hx => NNReal.coe_le_coe.mp (h₂ _ hx))
  have hh := hl.dist_le_mul x hx 0 hz
  rw [h₀,dist_zero_right,dist_zero_right] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (mem_disk.mp hx) hB.le)

/-- Convert a lower bound for each principal radius into a lower bound
for the determinant of the affine Hessian. -/
theorem area_lower (n : ℕ) (R : ℝ) (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : E n → ℝ, ∀ x ∈ disk n R,
      (Hess u x - d • Hess w x).PosSemidef → δ ≤ area n u x := by
  have hc : ContinuousOn (fun x : E n ↦ (Hess w x).det) (disk n R) :=
    (continuous_iff_continuousAt.mpr fun x ↦ by
      simp_rw [det_Hess_w]
      exact ((w_diff x).continuousAt.pow _).inv₀ (pow_ne_zero _ (w_pos x).ne')).continuousOn
  obtain ⟨r,hr,h⟩ := compact_positive (disk_compact n R) hc (fun x _ ↦ (Hess_w_pos x).det_pos)
  refine ⟨d^n * r, mul_pos (pow_pos hd _) hr,fun u x hx hl ↦ ?_⟩
  have hh := radius_determinant_lower hd hl
  rw [sigma,Nat.choose_self,Nat.cast_one,one_mul,le_div_iff₀ (Hess_w_pos x).det_pos] at hh
  exact (mul_le_mul_of_nonneg_left (h _ hx) (pow_pos hd _).le).trans hh

end CapillaryCurvature.QuotientEK
