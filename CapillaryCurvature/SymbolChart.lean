import CapillaryCurvature.SymbolLower

/-! # Evaluation in the affine chart -/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate CapillaryLp.DiskSpace
  CapillaryLp.DiskSpace.HolderModel Set Filter Topology Matrix
open scoped NNReal ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace CapillaryCurvature.Continuation.Symbol

open Wide

variable {n k : ℕ} {R θ C c δ B : ℝ} {α : ℝ≥0} {x z b : E n} {H : Mat n}
    {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}

theorem operator_eq (O : Operators M N n) (D : Operators M N k)
    (s : M.Even) : D.W s = O.W s := by
  apply M.ext_even O.range.pos
  exact (D.affine s).trans (O.affine s).symm

theorem A_eq_chart (k : ℕ) (O : Operators M N n) (D : Operators M N (n-k))
    (hθ : Acute θ) (s : M.Even) (hz : z ∈ disk n (radius θ)) :
    A k O D s z = chart k
      (inverseChangeChart z, matrixField M (O.W s) (inverseChangeChart z)) := by
  have hx := inverseChangeChart_region hθ hz
  rw [A, sigma_eq_jet O O s hx, sigma_eq_jet O D s hx]
  simp only [LLN.A, LLN.affineA, operator_eq O D, chart]

theorem A_even (k : ℕ) (O : Operators M N n) (D : Operators M N (n-k))
    (hθ : Acute θ) (s : M.Even) (hz : z ∈ disk n (radius θ)) :
    A k O D s (-z) = A k O D s z := by
  have hx := inverseChangeChart_region hθ hz
  rw [A,A, inverseChangeChart_neg, LLN.A_even O hθ s hz, LLN.A_even D hθ s hz]
  obtain ⟨_,_,_,hp,he⟩ := N.representative O.range (by decide) (O.S s)
  obtain ⟨_,_,_,hp',he'⟩ := N.representative O.range (by decide) (D.S s)
  have hn : -inverseChangeChart z ∈ disk n (Real.tan θ) := by simpa using hx
  rw [he hn, he hx, he' hn, he' hx, hp _ hx, hp' _ hx]

end CapillaryCurvature.Continuation.Symbol
