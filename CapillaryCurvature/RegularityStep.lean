import CapillaryCurvature.RegularityGain

/-! # Recovery of ordinary derivatives from tangential derivatives -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace Set Filter Topology Matrix
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Regularity

variable {n m k : ℕ} {R p : ℝ} {α : ℝ≥0} {u v φ : E n → ℝ}
    {x : E n} {V : E n → E n} {A : E n → DualMat n}

/-- The tangential derivatives have the Robin condition. After gaining
one derivative for these, the equation supplies the missing normal derivative
of each coordinate derivative of u. -/
theorem step (hr : RangeCondition R α) (hn : 0 < n) (ha : PrincipalPart R α A)
    (hs : Regular R α (m+1) A) (hd : ∀ x ∈ disk n R, DifferentiableAt ℝ A x)
    (hu : C3 R u) (hb : Robin R u) (hf : Regular R α (m+3) u)
    (hg : ∀ V, Smooth R V → Regular R α (m+1)
      (linearOp A (fun x => fderiv ℝ u x (V x)))) : Regular R α (m+4) u := by
  have hc := hu.c2
  have hdir (a : E n) : Regular R α (m+3) (fun x => fderiv ℝ u x (dir R a x)) := by
    have ht := dir_tangent R a
    refine linear_gain hr hn ha hs hd ?_ (ht.robin hr.pos hc hb)
      ((hf.grad hr.pos hc).ap (regular_smooth hr.high.le ht.reg (m+2)) hr.low) (hg _ ht.reg)
    exact fun x hx => ((hu x hx).fderiv_right (m:=2) (by norm_num)).clm_apply
      ((ht.reg _ hx).of_le (by simp))
  have hg' (a : E n) : Regular R α (m+3) (fun x => fderiv ℝ u x a) := by
    refine recover hr ha hs ?_ ((hf.grad hr.pos hc).eval a) ?_
      (hg (fun _ => a) (fun _ _ => contDiffAt_const))
    · exact fun x hx => ((hu x hx).fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const
    · intro b
      refine ((mixed_reg hr hc hf (dir_tangent R b).reg (hdir b)).eval a).congr ?_
      intro x hx
      exact (D_direction (hc _ hx) a (dir R b x)).symm
  exact ⟨hf.holds,fderiv ℝ u,Regular.clm hr.high.le hg',
    fun _ hx => (hc.diff hx).hasFDerivAt.hasFDerivWithinAt⟩

end CapillaryCurvature.Regularity
