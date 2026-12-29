import CapillaryCurvature.MainLemma
import CapillaryCurvature.Radii
import CapillaryCurvature.Bounds
import CapillaryCurvature.Path

/-! # Theorem 3.3, with the gradient estimate derived from the equation -/
noncomputable section

open CapillaryLp Set

namespace CapillaryCurvature
variable {n k : ℕ} {θ p γ : ℝ} {φ : E n → ℝ}

theorem theorem_3_3 (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hp : 1 < p) (hpk : p < (k:ℝ)+1) (hg : 0 < γ) (hg' : γ < 2*(p-1)/k)
    (hφ : Positive (Real.tan θ) φ) (hf : Smooth (Real.tan θ) φ) :
    ∃ B : ℝ, 0 < B ∧ ∀ u, Solves (Real.tan θ) k p φ u → Smooth (Real.tan θ) u →
      EvenOn (Real.tan θ) u → Between (Real.tan θ) B⁻¹ B (support u) := by
  obtain ⟨l,H,hl,hH,hh⟩ := path_bounds hφ hφ hf hf
  have hb : Between (Real.tan θ) l H φ := by
    simpa only [Between,path_zero] using hh 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨L,hL⟩ := log_gradient_bounded hφ (fun x hx => (hf _ hx).of_le (by simp))
  obtain ⟨C,hC,h⟩ := lemma_3_1_uniform hθ.tan_pos (n:=n) (by omega) hk hpk hg hg' L
  obtain ⟨B,hB,hb'⟩ := bounds_of_gradient hθ hk hkn hp hpk hg (gamma_lt_two hk hpk hg')
    hC.le hl hH
  refine ⟨B,hB,?_⟩
  intro u hu hs he
  have hm := maximum hθ.tan_pos hu.cap
  exact hb' φ u _ hu hs he hb hm
    (h φ u _ hφ hf hL hu.cap hu.pos hs hm (Radii.linearized hu hθ.tan_pos hk hkn hs hf))

end CapillaryCurvature
