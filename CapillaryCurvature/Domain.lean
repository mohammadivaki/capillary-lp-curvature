import CapillaryCurvature.Linearized
import CapillaryLp.PowerEquation

/-! # The admissible set for the curvature quotient

Using a positive lower bound for σₙ in the definition of the open set
ensures strict convexity throughout its closure. -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace CapillaryLp.DiskSpace.HolderModel Set Filter Topology
open scoped NNReal ContDiff

namespace CapillaryCurvature.Continuation

variable {n k : ℕ} {R p C c δ : ℝ} {α : ℝ≥0} {φ f g s : E n → ℝ} {x : E n}
    {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {z z₀ : M.Even} {O : Operators M N n}


theorem closed_pd (hδ : 0 < δ) (hz : z ∈ closure (O.domain C c δ))
    (hs : C2 R s) (he : EqOn (M.function z) s (disk n R)) (hx : x ∈ disk n R) :
    (Hess (CapillaryLp.lift s) x).PosDef := by
  obtain ⟨_,hv,hd⟩ := Operators.closed_values hz he hs x hx
  have hc : ContDiffAt ℝ 2 (CapillaryLp.lift s) x := (w_cd2 x).mul (hs _ hx)
  have hp : (Hess (CapillaryLp.lift s) x).PosSemidef := by
    refine psd_form (Matrix.isHermitian_hessianMatrix hc) ?_
    intro b
    rw [form_Hess hc]
    have hb := hv b
    rw [tau_eq (hs _ hx)] at hb
    simpa only [zero_mul] using (le_div_iff₀ (w_pos x)).mp hb
  apply hp.posDef_iff_det_ne_zero.mpr
  rw [sigma,area,mixedHess,md_top,Nat.choose_self,Nat.cast_one,one_mul] at hd
  exact ((div_pos_iff_of_pos_right (Hess_w_pos x).det_pos).mp (hδ.trans_le hd)).ne'

theorem positive_sigma (hk : k ≤ n) (hu : (Hess s x).PosDef) :
    0 < sigma k s x := by
  have hC : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  exact div_pos (mul_pos hC (md_pos hu (Hess_w_pos x) _)) (Hess_w_pos x).det_pos

theorem closed_sigma (D : Operators M N k) (hk : k ≤ n)
    (hδ : 0 < δ) (hz : z ∈ closure (O.domain C c δ)) :
    Positive R (N.function (D.S z)) := by
  obtain ⟨s,hs,_,_,he⟩ := M.representative O.range (by decide) z
  intro x hx
  rw [D.symmetric z s hs he hx]
  exact positive_sigma hk (closed_pd hδ hz hs he hx)

end CapillaryCurvature.Continuation
