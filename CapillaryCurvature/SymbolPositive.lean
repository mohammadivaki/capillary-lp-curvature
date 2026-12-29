import CapillaryCurvature.SymbolLower
import CapillaryCurvature.SymbolStrict

/-! # Positivity of the principal symbol in the affine and stereographic charts -/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate CapillaryLp.DiskSpace
  CapillaryLp.DiskSpace.HolderModel Set Filter Topology Matrix
open scoped NNReal ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace CapillaryCurvature.Continuation.Symbol

open Wide

variable {n k : ℕ} {R θ C c δ B : ℝ} {α : ℝ≥0} {x z b : E n} {H : Mat n}
    {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}

theorem affine_apply (k : ℕ) (x : E n) (hh : H.PosDef) (Y : Mat n) :
    affine k x H Y = (n.choose k:ℝ) / jetValue (n-k) x H *
      (w x * (sigmaFactor n x * Interior.A k (md n H (Hess w x) / md (n-k) H (Hess w x))
        H (Hess w x) Y)) := by
  have hm := md_pos hh (Hess_w_pos x) (n-k)
  have hc := sigmaFactor_pos (Nat.sub_le n k) x
  simp [affine, ratioSymbol, jetSymbol_apply (le_refl n), jetSymbol_apply (Nat.sub_le n k),
    jetValue, Interior.A_apply]
  field_simp

theorem affine_pos (hk : 1 ≤ k) (hkn : k < n) (x : E n) (hh : H.PosDef) (hb : b ≠ 0) :
    0 < affine k x H (outer b b) := by
  have hm := md_pos hh (Hess_w_pos x) (n-k)
  have ht := div_pos (md_pos hh (Hess_w_pos x) n) hm
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
  rw [affine_apply k x hh]
  exact mul_pos (div_pos hc (jetValue_pos (Nat.sub_le n k) _ hh))
    (mul_pos (w_pos _) (mul_pos (sigmaFactor_pos le_rfl _)
      (cleared_pos hk hkn hh ht (div_mul_cancel₀ _ hm.ne').symm hb)))

theorem chart_apply (k : ℕ) (x : E n) (B Y : Mat n) :
    chart k (x,B) Y = affine k x B ((changeMatrix x)ᵀ * Y * changeMatrix x) := rfl

theorem chart_pos (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (x : E n) (hh : H.PosDef) (hb : b ≠ 0) : 0 < chart k (x,H) (outer b b) := by
  rw [chart_apply]
  have he : (changeMatrix x)ᵀ * outer b b * changeMatrix x =
      outer (act (changeMatrix x)ᵀ b) (act (changeMatrix x)ᵀ b) := by
    simp only [CapillaryLp.outer,mul_vecMulVec,vecMulVec_mul,act,WithLp.ofLp_toLp,mulVec_transpose]
  rw [he]
  refine affine_pos hk hkn _ hh ?_
  intro h
  have hd : (changeMatrix x)ᵀ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨b.ofLp,by simpa using hb,congrArg WithLp.ofLp h⟩
  exact changeMatrix_det hθ x ((det_transpose _).symm.trans hd)

end CapillaryCurvature.Continuation.Symbol
