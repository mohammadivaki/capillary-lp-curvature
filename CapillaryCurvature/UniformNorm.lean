import CapillaryCurvature.UniformDerivatives
import CapillaryLp.ClosedInclusion

/-! # The norm of the even support function in any of the Hölder models -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace Set Matrix
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Estimates

variable {ι : Type} {n k m : ℕ} {R p a b δ B : ℝ} {α : ℝ≥0}
    {U Φ : ι → E n → ℝ} {T : ι → ℝ} {φ : E n → ℝ} {V : E n → E n} {d : Orders n}

namespace Family

variable (h : Family R α k p Φ U)
include h

theorem derivatives (m : ℕ) :
    ∃ B : ℝ≥0, ∀ j, ∀ β : ℝ≥0, β ≤ 1 → DerivativeBounds R β B m (support (U j)) := by
  choose K C hc using h.support_bound
  let D (i : ℕ) := C (i+1) + 2*C i
  let B := 1 + (Finset.range (m+1)).sup D
  refine ⟨B,?_⟩
  intro j β ha i hi
  have hs := h.smooth j
  have hD : D i ≤ B := le_trans (Finset.le_sup (f:=D)
    (Finset.mem_range.mpr (by omega))) (le_add_of_nonneg_left zero_le_one)
  have he' (i : ℕ) := (hc i j).2
  have hd : C i ≤ B := by
    refine le_trans ?_ hD
    unfold D
    exact le_trans (by rw [two_mul]; exact le_add_of_nonneg_right (by positivity) : C i ≤ 2*C i)
      (le_add_of_nonneg_left (by positivity))
  have hi' := iterated_holder h.range.pos (smooth_support hs) ha (he' i) (he' (i+1))
  refine ⟨HolderOnWith.of_dist_le fun _ hx _ hy =>
    (hi'.dist_le hx hy).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hD)
      (by positivity)),?_⟩
  intro x hx
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (disk_unique n h.range.pos)
    ((smooth_support hs _ hx).of_le (by simp)) hx]
  exact (he' i _ hx).trans (NNReal.coe_le_coe.mpr hd)

theorem norm_bound {β : ℝ≥0} (M : HolderModel n R β m ℝ) (hr : RangeCondition R β) :
    ∃ K : ℝ, ∀ i z, EqOn (M.function z) (support (U i)) (disk n R) → ‖z‖ ≤ K := by
  obtain ⟨B,hB⟩ := h.derivatives m
  obtain ⟨K,_,hK⟩ := M.norm_bound hr B
  exact ⟨K,fun i z hz => (hK z ((hB i β hr.high.le).congr hz.symm)).le⟩

end Family

end CapillaryCurvature.Estimates
