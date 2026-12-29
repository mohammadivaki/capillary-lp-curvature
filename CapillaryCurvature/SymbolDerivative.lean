import CapillaryCurvature.SymbolDefs

/-! # The stereographic derivative of the normalized quotient -/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate CapillaryLp.DiskSpace
  CapillaryLp.DiskSpace.HolderModel Set Filter Topology Matrix
open scoped NNReal ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace CapillaryCurvature.Continuation.Symbol

open Wide

variable {n k : ℕ} {R θ C c δ B : ℝ} {α : ℝ≥0} {x z b : E n} {H : Mat n}
    {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}

theorem ratio_derivative (k : ℕ) {f g : Mat n → ℝ} {P Q : DualMat n}
    (hf : HasFDerivAt f P H) (hg : HasFDerivAt g Q H) (hp : 0 < g H) (t : ℝ) :
    HasFDerivAt (fun D ↦ (n.choose k:ℝ) * (f D / g D - t))
      (ratioSymbol k (f H) (g H) P Q) H := by
  have hd := (hasDerivAt_inv hp.ne').comp_hasFDerivAt _ hg
  have hh := ((hf.fun_mul hd).sub_const t).const_mul (n.choose k:ℝ)
  simp only [Function.comp_def] at hh
  have he : ratioSymbol k (f H) (g H) P Q =
      (n.choose k:ℝ) • (f H • (-(g H ^ 2)⁻¹) • Q + (g H)⁻¹ • P) := by
    ext Y
    simp [ratioSymbol,div_eq_mul_inv]
    ring
  rw [he]
  simp only [div_eq_mul_inv]
  exact hh

theorem A_derivative (k : ℕ) (O : Operators M N n) (D : Operators M N (n-k))
    (hθ : Acute θ) {s : M.Even} {u : E n → ℝ} (hu : C2 (radius θ) u)
    (he : EqOn (M.function s) (u ∘ changeChart) (disk n (Real.tan θ)))
    (hz : z ∈ disk n (radius θ)) (hp : 0 < N.function (D.S s) (inverseChangeChart z)) (t : ℝ) :
    HasFDerivAt (fun Y ↦ (n.choose k:ℝ) *
      (jetValue n (inverseChangeChart z)
        (LLN.chartHessian (inverseChangeChart z) (u z) (fderiv ℝ u z) Y) /
       jetValue (n-k) (inverseChangeChart z)
        (LLN.chartHessian (inverseChangeChart z) (u z) (fderiv ℝ u z) Y) - t))
      (A k O D s z) (Hess u z) := by
  have hh := LLN.A_derivative O hθ hu he hz 0
  have hd := LLN.A_derivative D hθ hu he hz 0
  simp only [sub_zero] at hh hd
  rw [A,LLN.interior_value O hθ hu he hz, LLN.interior_value D hθ hu he hz]
  rw [LLN.interior_value D hθ hu he hz] at hp
  exact ratio_derivative k hh hd hp t

end CapillaryCurvature.Continuation.Symbol
