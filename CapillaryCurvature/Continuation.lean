import CapillaryCurvature.Frozen
import CapillaryCurvature.Regularity
import CapillaryCurvature.TraceBounds

/-! # Continuation from the spherical cap to the prescribed datum -/
noncomputable section

open Set Metric Filter Topology
open scoped NNReal ContDiff
open CapillaryLp CapillaryLp.DiskSpace CapillaryLp.Wide CapillaryLp.DiskSpace.HolderModel
open CapillaryLp.DiskSpace.LLN

namespace CapillaryCurvature.Continuation

variable {n k : ℕ} {R p θ : ℝ} {α : ℝ≥0} {φ : E n → ℝ}

theorem regularity (hr : RangeCondition R α) (hk : 1 ≤ k) (hkn : k < n)
    (hp : 1 < p) (hpk : p < (k:ℝ)+1) (hφ : Positive R φ)
    (hs : Smooth R φ) (he : EvenOn R φ) : Regularity R α k p φ := by
  intro t ht u hu hev hreg
  exact smooth_representative hr hk hkn hp hpk
    (path_smooth (modelData_smooth hr.pos hkn.le p) hs t)
    (path_pos (modelData_positive hr.pos hkn.le p) hφ ht)
    (path_even (modelData_even n k R p) he t) hreg hu hev

theorem solve_with_estimates (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hp : 1 < p) (hpk : p < (k:ℝ)+1) (hφ : Positive (Real.tan θ) φ)
    (hs : Smooth (Real.tan θ) φ) (he : EvenOn (Real.tan θ) φ)
    (hr : RangeCondition (Real.tan θ) α)
    (M : HolderModel n (Real.tan θ) α 4 ℝ) (N : HolderModel n (Real.tan θ) α 2 ℝ)
    (H : HolderModel n (Real.tan θ) α 3 ℝ) (hH : HigherEstimate M k p φ) :
    ∃ u, Solution (Real.tan θ) k p φ u ∧ Smooth (Real.tan θ) u ∧ EvenOn (Real.tan θ) u := by
  obtain ⟨O⟩ := operators_nonempty M N n hr
  obtain ⟨F⟩ := family M N H hr hk hkn hp hs hφ he
  obtain ⟨C,c,δ,hc,hδ,hm⟩ := margin_exists O hθ hk hkn hp hpk hφ hs he
    (model_upper_trace hθ.tan_pos hk hkn hp.le hφ hs) hH
  obtain ⟨t,Q,hQ⟩ := Quotient.shifted O F.multiplier.D hθ (diskModel _ _ _ 4)
    (diskModel _ _ _ 0) (diskModel _ _ _ 1) hk hkn hδ C c
  obtain ⟨D,hD⟩ := J_exists (diskModel _ _ _ 2) (diskModel _ _ _ 3) (diskModel _ _ _ 0)
    (diskModel _ _ _ 1) (stereoRange O hθ)
  exact F.solve hk hkn hp hpk hc hδ (regularity hr hk hkn hp hpk hφ hs he) hm
    (Quotient.reduction O F hD hQ hk hkn hc hδ hs he)

end CapillaryCurvature.Continuation
