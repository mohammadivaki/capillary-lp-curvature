import CapillaryCurvature.SymbolChart
import CapillaryCurvature.SymbolSmooth

/-! # Hölder bounds for the principal coefficients of the normalized quotient -/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate CapillaryLp.DiskSpace
  CapillaryLp.DiskSpace.HolderModel Set Filter Topology Matrix
open scoped NNReal ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace CapillaryCurvature.Continuation.Symbol

open Wide

variable {n k : ℕ} {R θ C c δ B : ℝ} {α : ℝ≥0} {x z b : E n} {H : Mat n}
    {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}

theorem affine_regular (k : ℕ) (O : Operators M N n) {a : ℝ} (ha : 0 < a) (C c δ : ℝ) :
    UniformRegular (Real.tan θ) α 2 (fun s : closure (O.domain C c δ) ↦
      fun x ↦ regularized k a (x,matrixField M (O.W s.val) x)) := by
  let S := closure (O.domain C c δ)
  choose V hV _ _ he using fun i : S => M.representative O.range (by decide) (O.W i.val)
  have hb (i : S) : ‖O.W i.val‖ ≤ ‖O.W.toContinuousLinearMap‖ * C :=
    (O.W.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (Operators.closed_bounds i.property).1 (norm_nonneg _))
  have hv : UniformRegular (Real.tan θ) α 4 V :=
    (UniformRegular.even_bound M O.range (z:=fun i : S => O.W i.val) hb).congr he
  have hf : UniformRegular (Real.tan θ) α 2 (fun i : S => matrixField M (O.W i.val)) :=
    (Frozen.uniform_hess O.range.pos hv hV).congr fun i =>
      (matrixField_eq M O.range.pos (he i) (hV i)).symm
  have hi : UniformRegular (Real.tan θ) α 2 (fun _ : S => (id : E n → E n)) :=
    UniformRegular.fixed (regular_smooth O.range.high.le (fun _ _ => contDiffAt_id) 2) O.range.low
  exact @UniformRegular.post S n (Real.tan θ) α _ (DualMat n) _ _ _ _ 2 _ _
    (inferInstanceAs (FiniteDimensional ℝ (DualMat n))) (hi.prod hf) _ (regularized_smooth n k ha)

theorem A_regular (O : Operators M N n) (D : Operators M N (n-k))
    (hθ : Acute θ) (hδ : 0 < δ) (C c : ℝ) :
    UniformRegular (radius θ) α 2 (fun s : closure (O.domain C c δ) => A k O D s.val) := by
  obtain ⟨a,ha,hlow⟩ := jet_lower n k (Real.tan θ) (O.hessianBound C) hδ
  have hg : Smooth (radius θ) (inverseChangeChart (n:=n)) :=
    fun _ hz => inverseChangeChart_smooth hθ hz
  have hv := @LLN.uniformRegular_pre n (Real.tan θ) α _ (DualMat n) _ _ 2 (radius θ)
    _ inverseChangeChart (inferInstanceAs (FiniteDimensional ℝ (DualMat n)))
    (affine_regular k O ha C c δ) O.range.low O.range.high.le hg
    (fun _ hz => inverseChangeChart_region hθ hz)
  apply hv.congr
  intro i z hz
  rw [A_eq_chart k O D hθ i.val hz]
  have hx := inverseChangeChart_region hθ hz
  have hh := hlow _ (Operators.closed_jet i.property ⟨_,hx⟩)
  exact regularized_eq k ha hh

end CapillaryCurvature.Continuation.Symbol
