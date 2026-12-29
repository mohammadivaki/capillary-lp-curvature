import CapillaryCurvature.Path
import CapillaryCurvature.Gradient
import CapillaryCurvature.ModelData

/-! # Uniform estimates along the homotopy from the model cap -/

noncomputable section

open Set CapillaryLp

namespace CapillaryCurvature

variable {n k : ℕ} {R p γ : ℝ} {f g φ : E n → ℝ}

/-- The gradient constant can be chosen independently of the parameter. -/
theorem path_gradient_of_local {d : ℝ} (hR : 0 < R) (hn : 1 ≤ n) (hγ : 0 < γ) (hγ' : γ < 2)
    (hgap : d * γ < 2 * (p - 1)) (hf : Positive R f) (hg : Positive R g)
    (hf' : Smooth R f) (hg' : Smooth R g) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ (v : E n → ℝ) (M : ℝ),
      Cap R v → Positive R v → IsGreatest (support v '' disk n R) M →
      LocalEstimate R d p γ (path f g t) v → GradientBound R γ C M v := by
  obtain ⟨L,_,hL⟩ := path_gradSq_bound hn hf hg hf' hg'
  obtain ⟨C,hC,hh⟩ := lemma_3_1_uniform_of_local hR hn hγ hγ' hgap L
  exact ⟨C,hC,fun t ht v M => hh (path f g t) v M (hL t ht)⟩

/-- Uniform two-sided and first derivative estimates for the data from the
model cap to the prescribed endpoint. -/
theorem path_model_bounds (hR : 0 < R) (hn : 1 ≤ n) (hk : k ≤ n) (p : ℝ)
    (hp : Positive R φ) (hs : Smooth R φ) (he : EvenOn R φ) :
    let F := path (modelData k R p) φ
    ∃ a b L : ℝ, 0 < a ∧ 0 < b ∧ 0 < L ∧ ∀ t ∈ Icc (0:ℝ) 1,
      Positive R (F t) ∧ Smooth R (F t) ∧ EvenOn R (F t) ∧
      (∀ x ∈ disk n R, a ≤ F t x ∧ F t x ≤ b) ∧
      (∀ x ∈ disk n R, gradSq (F t) x / F t x ^ 2 ≤ L) := by
  have hp' := modelData_positive hR hk p
  have hs' := modelData_smooth hR hk p
  have he' := modelData_even n k R p
  obtain ⟨a,b,ha,hb,hb'⟩ := path_bounds hp' hp hs' hs
  obtain ⟨L,hL,hL'⟩ := path_gradSq_bound hn hp' hp hs' hs
  exact ⟨a,b,L,ha,hb,hL,fun t ht => ⟨path_pos hp' hp ht,path_smooth hs' hs t,
    path_even he' he t,hb' t ht,hL' t ht⟩⟩

end CapillaryCurvature
