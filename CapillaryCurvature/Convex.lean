import CapillaryCurvature.ConvexSegment
import CapillaryCurvature.ConvexDerivative

/-! # The supporting inequality for the inverse Hessian quotient -/

noncomputable section

open CapillaryLp Matrix Set Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.QuotientEK

variable {n k : ℕ} {X Y P Q : Mat n}

/-- The negative inverse quotient is concave on positive definite matrices. -/
theorem support (hk : 1 ≤ k) (hkn : k < n) (hx : X.PosDef) (hy : Y.PosDef)
    (hp : P.PosDef) : plane k X P (X - Y) ≤ value k Y P - value k X P := by
  obtain ⟨a,ha,hb⟩ := segment_supported (by omega) k hx hy hp
  have he := ha.unique (direction hkn.le hx hp (hy.isHermitian.sub hx.isHermitian))
  dsimp only at hb
  rw [he, ← map_neg,neg_sub,one_smul,add_sub_cancel,zero_smul,add_zero] at hb
  exact hb

end CapillaryCurvature.QuotientEK
