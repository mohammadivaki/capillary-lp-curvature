import CapillaryCurvature.SymbolChart
import CapillaryCurvature.SymbolSmooth

/-! # Continuity of the symbol in the support -/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate CapillaryLp.DiskSpace
  CapillaryLp.DiskSpace.HolderModel Set Filter Topology Matrix
open scoped NNReal ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace CapillaryCurvature.Continuation.Symbol

open Wide

variable {n k : ℕ} {R θ C c δ B : ℝ} {α : ℝ≥0} {x z b : E n} {H : Mat n}
    {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}

theorem A_continuous (O : Operators M N n) (D : Operators M N (n-k))
    (hθ : Acute θ) (hδ : 0 < δ) (C c : ℝ) (z : disk n (radius θ)) :
    Continuous (fun t : closure (O.domain C c δ) => A k O D t.val z) := by
  let U := closure (O.domain C c δ)
  let x : disk n (Real.tan θ) :=
    ⟨inverseChangeChart z, inverseChangeChart_region hθ z.property⟩
  have ha (j : ℕ) (E : Operators M N j) :
      Continuous (fun t : U => LLN.A E t.val z) :=
    (LLN.A_continuous E hθ).comp (f:=fun t : U => (t.val,z))
      (continuous_subtypeVal.prodMk continuous_const)
  have he (j : ℕ) (E : Operators M N j) :
      Continuous (fun t : U => N.function (E.S t.val) x) :=
    (N.joint O.range.low).comp (f:=fun t : U => (E.S t.val,x))
      ((E.smooth.continuous.comp continuous_subtypeVal).prodMk continuous_const)
  have hp (t : U) : N.function (D.S t.val) x ≠ 0 :=
    (closed_sigma D (Nat.sub_le n k) hδ t.property _ x.property).ne'
  exact (continuous_const (y := (n.choose k:ℝ))).smul
    ((((continuous_const (y := (1:ℝ))).div (he _ D) hp).smul (ha _ O)).sub
      (((he _ O).div ((he _ D).pow 2) (fun t ↦ pow_ne_zero _ (hp t))).smul (ha _ D)))

end CapillaryCurvature.Continuation.Symbol
