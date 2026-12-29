import CapillaryCurvature.GeneralRadii
import CapillaryCurvature.MainLemma

/-! # Lemma 3.1 for general symmetric homogeneous elliptic curvature functions -/

noncomputable section

open CapillaryLp Set

namespace CapillaryCurvature

variable {n : ℕ} {R k p γ : ℝ} {φ : E n → ℝ}

/-- The gradient estimate is uniform over the curvature functions of
a fixed degree. The proof does not use evenness of the solution. -/
theorem lemma_3_1_general (hR : 0 < R) (hn : 1 ≤ n) (hk : 0 < k)
    (hpk : p < k+1) (hg : 0 < γ) (hg' : γ < 2*(p-1)/k)
    (hφ : Positive R φ) (hf : Smooth R φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : CurvatureFunction n k) (u : E n → ℝ),
      GeneralSolution R p F φ u → Smooth R u →
      GradientBound R γ C (sSup (support u '' disk n R)) u := by
  have hgap := (lt_div_iff₀ hk).mp hg'
  rw [mul_comm] at hgap
  have hγ : γ < 2 := hg'.trans ((div_lt_iff₀ hk).mpr (by linarith))
  obtain ⟨C,hC,h⟩ := lemma_3_1_of_local hR hn hg hγ hgap hφ
    (fun x hx ↦ (hf _ hx).of_le (by simp))
  refine ⟨C,hC,?_⟩
  intro F u hu hs
  exact h u _ hu.cap hu.pos (maximum hR hu.cap)
    ((hu.linearized hs hf).at_max hR hs hu.pos hf hφ)

end CapillaryCurvature
