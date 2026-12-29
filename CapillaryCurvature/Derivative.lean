import CapillaryCurvature.Covariant
import CapillaryLp.BoundaryEstimate

/-! # Differentiation of the prescribed curvature equation -/
noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate Matrix Set
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Interior

variable {n k : ℕ} {u φ : E n → ℝ} {x : E n} {R p : ℝ}

theorem rhs_diff (p : ℝ) (hu : ContDiffAt ℝ 2 u x) (hs : 0 < support u x)
    (hf : DifferentiableAt ℝ φ x) : DifferentiableAt ℝ (rhs p φ u) x :=
  ((cd2_diff (support_cd2 hu)).rpow_const (p := p-1) (Or.inl hs.ne')).mul hf

theorem rhs_D (p : ℝ) (hu : ContDiffAt ℝ 2 u x) (hs : 0 < support u x)
    (hf : DifferentiableAt ℝ φ x) (v : E n) :
    fderiv ℝ (rhs p φ u) x v =
      (p-1) * (support u x ^ (p-2) * φ x) * fderiv ℝ (support u) x v +
      support u x ^ (p-1) * fderiv ℝ φ x v := by
  have hd := (fderiv_line (rhs_diff p hu hs hf) v).unique
    (((fderiv_line (cd2_diff (support_cd2 hu)) v).rpow_const (p:=p-1)
      (Or.inl (by simp only [zero_smul,add_zero]; exact hs.ne'))).mul (fderiv_line hf v))
  simp only [zero_smul,add_zero,show p-1-1 = p-2 by ring] at hd
  rw [hd]
  ring

def denominator (k : ℕ) (u : E n → ℝ) (x : E n) : ℝ :=
  n.choose k * area (n-k) u x

theorem denominator_pos (hk : k ≤ n) (hu : (Hess u x).PosDef) :
    0 < denominator k u x :=
  mul_pos (by exact_mod_cast Nat.choose_pos hk) (md_pos hu (Hess_w_pos x) _)

theorem equation_D (hR : 0 < R) (hk : k ≤ n) (h : Solution R k p φ u)
    (hx : x ∈ disk n R) (hc : ContDiffAt ℝ 3 u x) (hf : DifferentiableAt ℝ φ x)
    (v : E n) :
    A k (rhs p φ u x * n.choose k) (Hess u x) (Hess w x) (fderiv ℝ (Hess u) x v) -
    B k (rhs p φ u x * n.choose k) (Hess u x) (Hess w x) (fderiv ℝ (Hess w) x v) =
      denominator k u x * fderiv ℝ (rhs p φ u) x v := by
  have hs := rhs_diff p (cd3_to2 hc) (support_pos h.pos _ hx) hf
  have he : EqOn (area n u) (fun y => rhs p φ u y * n.choose k * area (n-k) u y)
      (disk n R) := fun _ hy => h.quotient hk hy
  have h₁ := (cd3_area hc n).differentiableAt one_ne_zero
  have h₂ := (cd3_area hc (n-k)).differentiableAt one_ne_zero
  have hz := disk_deriv_eq hR hx h₁ ((hs.mul_const _).mul h₂) he
  have hd := (fderiv_line ((hs.mul_const (n.choose k : ℝ)).mul h₂) v).unique
    (((fderiv_line hs v).mul_const (n.choose k : ℝ)).mul (fderiv_line h₂ v))
  rw [← hz] at hd
  rw [A_apply,B_apply,denominator]
  simp only [zero_smul,add_zero,D_area hc (le_refl n),D_area hc (Nat.sub_le n k),
    Nat.sub_self,Nat.sub_sub_self hk,Nat.cast_zero] at hd
  linarith only [hd]
end CapillaryCurvature.Interior
