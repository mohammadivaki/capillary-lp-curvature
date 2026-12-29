import CapillaryCurvature.Domain
import CapillaryLp.LLNCoefficient

/-! # Principal symbols of the normalized quotient equation -/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate CapillaryLp.DiskSpace
  CapillaryLp.DiskSpace.HolderModel Set Filter Topology Matrix
open scoped NNReal ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace CapillaryCurvature.Continuation.Symbol

open Wide

variable {n k : ℕ} {R θ C c δ B : ℝ} {α : ℝ≥0} {x z b : E n} {H : Mat n}
    {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}

/-- Quotient rule applied to the two symbols of the symmetric functions. -/
def ratioSymbol (k : ℕ) (u v : ℝ) (P Q : DualMat n) : DualMat n :=
  (n.choose k : ℝ) • ((1 / v) • P - (u / v ^ 2) • Q)

def A (k : ℕ) (O : Operators M N n) (D : Operators M N (n-k)) (s : M.Even) (z : E n) :
    DualMat n :=
  ratioSymbol k (N.function (O.S s) (inverseChangeChart z))
    (N.function (D.S s) (inverseChangeChart z)) (LLN.A O s z) (LLN.A D s z)

def affine (k : ℕ) (x : E n) (H : Mat n) : DualMat n :=
  ratioSymbol k (jetValue n x H) (jetValue (n-k) x H)
    (jetSymbol n x H) (jetSymbol (n-k) x H)

def chart (k : ℕ) (p : E n × Mat n) : DualMat n :=
  ratioSymbol k (jetValue n p.1 p.2) (jetValue (n-k) p.1 p.2)
    (LLN.chartSymbol n p) (LLN.chartSymbol (n-k) p)

end CapillaryCurvature.Continuation.Symbol
