import CapillaryCurvature.Linear
import CapillaryLp.Supporting

/-! # The inverse curvature quotient and its supporting plane -/

noncomputable section

open CapillaryLp Matrix Set Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.QuotientEK

variable {n k : ℕ} {X Y P Q : Mat n}

def value (k : ℕ) (X P : Mat n) := md k P X / X.det

/-- The derivative of the negative inverse quotient, restricted to the symmetric part. -/
def plane (k : ℕ) (X P : Mat n) : DualMat n :=
  (md k P X / X.det ^ 2) •
    ((Interior.A k (X.det / md k P X) X P).comp (CapillaryLp.EK.symm n))

theorem plane_apply (k : ℕ) (X P : Mat n) (hy : Y.IsHermitian) :
    plane k X P Y = (md k P X / X.det ^ 2) * Interior.A k (X.det / md k P X) X P Y := by
  simp [plane,CapillaryLp.EK.symm_eq hy]

end CapillaryCurvature.QuotientEK
