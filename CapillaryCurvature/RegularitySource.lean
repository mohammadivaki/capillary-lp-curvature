import CapillaryCurvature.RegularityCoefficients
import CapillaryCurvature.RegularityStep

/-! # The right hand side of the differentiated curvature equation -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace Set Filter Topology Matrix
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Regularity

variable {n m k : ℕ} {R p : ℝ} {α : ℝ≥0} {u v φ : E n → ℝ}
    {x : E n} {V : E n → E n} {A : E n → DualMat n}

open CapillaryCurvature.Interior

theorem field_source (hr : RangeCondition R α) (hk : k ≤ n) (hu : C3 R u)
    (hc : CapillaryCurvature.Solution R k p φ u) (hf : Smooth R φ)
    (hreg : Regular R α (m+3) u) (hV : Smooth R V) :
    Regular R α (m+1) (linearOp (symbol k p φ u) (fun x => fderiv ℝ u x (V x))) := by
  obtain ⟨hA,hB,hd⟩ := coefficients hr hk hu.c2 hreg hc.pos hf p
  have hw : Smooth R (w (n:=n)) := fun _ _ => w_smooth.contDiffAt
  have hD := regular_smooth hr.high.le (smooth_d hw.hessian) (m+1)
  have hq := regular_rhs hr hreg.down hc.pos hf p
  have hdq := hq.diff hr.pos (fun x hx =>
    rhs_diff p (hu.c2 x hx) (support_pos hc.pos _ hx) ((hf _ hx).differentiableAt (by simp)))
  have hv := regular_smooth hr.high.le hV (m+1)
  have h₁ := hd.mul (hdq.ap hv hr.low) hr.low
  have h₂ := Regular.ap (X:=Mat n) (Y:=ℝ) hB (hD.ap hv hr.low) hr.low
  have h₃ := Regular.ap (X:=Mat n) (Y:=ℝ) hA
    ((comm hr hV hu hreg).linear (matOf n)) hr.low
  refine ((h₁.add h₂).add h₃).congr ?_
  intro x hx
  let f (y : E n) := fderiv ℝ u y (V y)
  let L := symbol k p φ u x
  have he : L (fderiv ℝ (Hess u) x (V x)) -
      background k p φ u x (fderiv ℝ (Hess w) x (V x)) =
      denominator k u x * fderiv ℝ (rhs p φ u) x (V x) :=
    equation_D hr.pos hk hc hx (hu _ hx) ((hf _ hx).differentiableAt (by simp)) _
  have hid : matOf n (D2 f x - D3 u x (V x)) =
      Hess f x - fderiv ℝ (Hess u) x (V x) := by
    rw [D_Hess (hu _ hx)]
    exact map_sub (matOf n) _ _
  change denominator k u x * fderiv ℝ (rhs p φ u) x (V x) +
    background k p φ u x (fderiv ℝ (Hess w) x (V x)) +
    L (matOf n (D2 f x - D3 u x (V x))) = L (Hess f x)
  rw [hid,map_sub L]
  linarith only [he]

end CapillaryCurvature.Regularity
