import CapillaryCurvature.SymbolLower
import CapillaryCurvature.SymbolCutoff

/-! # Smooth extension of the symbol off the compact set of jets -/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate CapillaryLp.DiskSpace
  CapillaryLp.DiskSpace.HolderModel Set Filter Topology Matrix
open scoped NNReal ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace CapillaryCurvature.Continuation.Symbol

open Wide

variable {n k : ℕ} {R θ C c δ B : ℝ} {α : ℝ≥0} {x z b : E n} {H : Mat n}
    {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}

def regularized (k : ℕ) (a : ℝ) (p : E n × Mat n) : DualMat n :=
  let v := reciprocal a (jetValue (n-k) p.1 p.2)
  (n.choose k:ℝ) • (v • LLN.chartSymbol n p -
    (jetValue n p.1 p.2 * v ^ 2) • LLN.chartSymbol (n-k) p)

theorem regularized_smooth (n k : ℕ) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (regularized (n:=n) k a) := by
  have hd := (reciprocal_smooth ha).comp (jetValue_smooth n (n-k))
  have hp := Frozen.scale_smooth (Y:=DualMat n) hd (LLN.chartSymbol_smooth n n)
  have hq := Frozen.scale_smooth (Y:=DualMat n) ((jetValue_smooth n n).mul (hd.pow 2))
    (LLN.chartSymbol_smooth n (n-k))
  exact Frozen.scale_smooth (Y:=DualMat n) (contDiff_const (c:=(n.choose k:ℝ))) (hp.sub hq)

theorem regularized_eq (k : ℕ) {a : ℝ} (ha : 0 < a)
    (hv : a < jetValue (n-k) x H) :
    regularized k a (x,H) = chart k (x,H) := by
  simp only [regularized,chart,ratioSymbol,reciprocal_eq ha hv,
    div_eq_mul_inv,one_mul,inv_pow]

end CapillaryCurvature.Continuation.Symbol
