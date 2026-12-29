import CapillaryCurvature.Compact
import CapillaryCurvature.SymbolCoefficient
import CapillaryLp.LLNUniform

/-! # The uniform shift for the fourth-order quotient operators -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open CapillaryLp CapillaryLp.DiskSpace CapillaryLp.Wide CapillaryLp.DiskSpace.HolderModel
open CapillaryLp.DiskSpace.LLN

namespace CapillaryCurvature.Continuation.Quotient

variable {ι : Type} {n k : ℕ} {θ δ c C p q r t a : ℝ} {α : ℝ≥0}
    {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}
    {H : HolderModel n (Real.tan θ) α 3 ℝ} {O : Operators M N n} {B : Operators M N (n-k)}
    {U : HolderModel n (radius θ) α 4 ℝ} {V : HolderModel n (radius θ) α 2 ℝ}
    {W : HolderModel n (radius θ) α 3 ℝ} {G : HolderModel n (radius θ) α 0 ℝ}
    {L : HolderModel n (radius θ) α 1 ℝ}
    {D : Input V W →L[ℝ] Output G L} {Q : M.Even → U.Even →L[ℝ] Output G L}
    {φ u v : E n → ℝ} {F : Family M N H k p φ} {z : E n}

theorem shifted (O : Operators M N n) (B : Operators M N (n-k)) (hθ : Acute θ)
    (U : HolderModel n (radius θ) α 4 ℝ) (G : HolderModel n (radius θ) α 0 ℝ)
    (L : HolderModel n (radius θ) α 1 ℝ) (hk : 1 ≤ k) (hkn : k < n)
    (hδ : 0 < δ) (C c : ℝ) :
    ∃ (t : ℝ) (Q : M.Even → U.Even →L[ℝ] Output G L), Frozen O B hθ C c δ t Q := by
  obtain ⟨f,hf,he,hc,l,b,hl,hb,hell⟩ := Symbol.coefficient_exists O B hθ hk hkn hδ C c
  have hr := stereoRange O hθ
  let S := closure (O.domain C c δ)
  let I := closure (f '' S)
  have ha : UniformRegular (radius θ) α 2 (fun i : I => coeff i.val) :=
    coefficients_closed hr (a:=f) (S:=S) ((Symbol.A_regular O B hθ hδ C c).congr
      (fun i => (he i.val i.property).symm))
  obtain ⟨t,ht,hs⟩ := uniform_iso (by omega) hr
    (inv_pos.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 (Wide.of_acute hθ).2)) I _ l b hl hb ha
    (fun i x _ => coeff_even _ x) (fun i => hell _ i.property) U G L
  obtain ⟨V,hV,hv⟩ := family_P U G L (stereoRange O hθ) (Real.sin θ)⁻¹ t
  let e := stereoPull M U hθ O.range.low O.range.high.le
  let F (a : Coeff n (radius θ) α) := V a ∘L e.toContinuousLinearMap
  have hF : Continuous F := hV.clm_comp continuous_const
  have hi (a) (ha : a ∈ closure (f '' S)) : (F a).IsInvertible := by
    have hp := hs t le_rfl ⟨a,ha⟩ (V a) (hv a)
    obtain ⟨A,hA⟩ := hp
    exact ⟨e.trans A,by unfold F; rw [← hA]; rfl⟩
  refine ⟨t,V ∘ f,ht,fun s h => IsP.congr (hv _) (he s h),hF.comp_continuousOn hf,
    fun s h => hi _ (subset_closure ⟨s,h,rfl⟩),?_⟩
  have hd : ContinuousOn (fun a => (F a).inverse) (closure (f '' S)) := fun a ha =>
    (((hi a ha).contDiffAt_map_inverse (n:=0)).continuousAt.comp hF.continuousAt).continuousWithinAt
  have hk' := hc.image_of_continuousOn hd
  refine hk'.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk'.isClosed)
  rintro _ ⟨s,h,rfl⟩
  exact ⟨f s,subset_closure ⟨s,h,rfl⟩,rfl⟩


end CapillaryCurvature.Continuation.Quotient
