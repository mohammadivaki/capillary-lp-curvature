import CapillaryCurvature.SymbolPositive
import CapillaryCurvature.SymbolChart
import CapillaryCurvature.SymbolSmooth

/-! # Uniform ellipticity of the stereographic coefficients -/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate CapillaryLp.DiskSpace
  CapillaryLp.DiskSpace.HolderModel Set Filter Topology Matrix
open scoped NNReal ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace CapillaryCurvature.Continuation.Symbol

open Wide

variable {n k : ℕ} {R θ C c δ B : ℝ} {α : ℝ≥0} {x z b : E n} {H : Mat n}
    {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}

theorem chart_elliptic (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hδ : 0 < δ) (R B : ℝ) :
    ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ z ∈ jetSet n R n B δ,
      EllipticBounds l L (chart k (z.1.val,z.2)) := by
  obtain ⟨a,ha,hlow⟩ := jet_lower n k R B hδ
  let f (z : disk n R × Mat n) := regularized k a (z.1.val,z.2)
  have hc : Continuous f :=
    (regularized_smooth n k ha).continuous.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  have he (z : disk n R × Mat n) (hz : z ∈ jetSet n R n B δ) :
      f z = chart k (z.1.val,z.2) := regularized_eq k ha (hlow z hz)
  obtain ⟨l,L,hl,hL,hb⟩ := compact_elliptic ((jetSet_compact n R n B δ).image hc) (by
    rintro _ ⟨z,hz,rfl⟩ b hn
    rw [he z hz]
    exact chart_pos hθ hk hkn _ (jet_posDef hδ hz) hn)
  refine ⟨l,L,hl,hL,fun z hz ↦ ?_⟩
  rw [← he z hz]
  exact hb _ (mem_image_of_mem f hz)

theorem A_elliptic (O : Operators M N n) (D : Operators M N (n-k))
    (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n) (hδ : 0 < δ) (C c : ℝ) :
    ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ s ∈ closure (O.domain C c δ),
      ∀ z ∈ disk n (radius θ), EllipticBounds l L (A k O D s z) := by
  obtain ⟨l,L,hl,hL,hb⟩ := chart_elliptic hθ hk hkn hδ (Real.tan θ) (O.hessianBound C)
  refine ⟨l,L,hl,hL,fun s hs z hz ↦ ?_⟩
  rw [A_eq_chart k O D hθ s hz]
  have hx := inverseChangeChart_region hθ hz
  have hh := hb _ (Operators.closed_jet hs ⟨_,hx⟩)
  exact hh

end CapillaryCurvature.Continuation.Symbol
