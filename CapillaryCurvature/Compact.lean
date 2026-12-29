import CapillaryCurvature.Remainder
import CapillaryCurvature.Lower
import CapillaryCurvature.Degree
import CapillaryLp.LLNSectionSix

/-! # Joint compactness of the order reduction for the quotient -/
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

open CapillaryLp.LLN

variable (O : Operators M N n) (F : Family M N H k p φ) {hθ : Acute θ}
    (hD : IsJ D) (hQ : Frozen O F.multiplier.D hθ C c δ t Q)
include hD hQ

set_option maxHeartbeats 600000 in
theorem principal_compact (hδ : 0 < δ) :
    IsCompact (closure (principal O F hθ D Q '' closure (O.domain C c δ))) := by
  obtain ⟨a,ha,hgap⟩ := Symbol.sigma_lower O F.multiplier.D hδ C c
  let S := closure (O.domain C c δ)
  let Y (i : S) := principal O F hθ D Q i.val
  let e := transfer O U hθ
  have hr := stereoRange O hθ
  let w (i : S) := rep U hr (e i.val)
  have hc (i : S) : C4 (radius θ) (w i) := rep4 hr _
  have he (i : S) : EqOn (U.function (e i.val)) (w i) (disk n (radius θ)) := rep_eq hr _
  have hv (i : S) := transfer_eq hθ (s:=i.val) (he i)
  have hb (i : S) : ‖e i.val‖ ≤ ‖e.toContinuousLinearMap‖ * C :=
    (e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (Operators.closed_bounds i.property).1 (norm_nonneg _))
  have hu : UniformRegular (radius θ) α 4 w := uniform_rep hr (s:=fun i : S => e i.val) hb
  have hi := S₁_remainder_regular O F.multiplier.D hθ ha (fun i : S => hgap i.val i.property) hc hv hu t
  have hi' := UniformRegular.compact_range
    ((hi.congr (F':=fun i => G.function (Y i).1)
      (fun i => (principal_first O F hθ ha hgap hD hQ i.property (hc i) (he i)).symm)).even_total
      G hr (z:=fun i => (Y i).1))
  have hx (i : S) := principal_edge O F hθ ha hgap hD hQ i.property (hc i) (he i)
  have hj := S₂_remainder_regular O F.multiplier.D hθ ha (fun i : S => hgap i.val i.property) hc hv hu
  have hj' := UniformRegular.compact_range (hj.trace_total L hr
    (z:=fun i => (Y i).2.1) (fun i x => congrArg Prod.fst (hx i x)))
  obtain ⟨B,hB,hb'⟩ := uniform_boundary_cancellation hθ hc hu t
  have hk' := UniformRegular.compact_range (hB.trace_total L hr
    (z:=fun i => (Y i).2.2)
    (fun i x => (congrArg Prod.snd (hx i x)).trans (hb' i _ x.2).symm))
  have ht := hi'.prod (hj'.prod hk')
  refine ht.of_isClosed_subset isClosed_closure (closure_minimal ?_ ht.isClosed)
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨subset_closure ⟨⟨z,hz⟩,rfl⟩,subset_closure ⟨⟨z,hz⟩,rfl⟩,subset_closure ⟨⟨z,hz⟩,rfl⟩⟩

theorem remainder_compact (hk : k ≤ n) (hc : 0 < c) (hδ : 0 < δ)
    (hs : Smooth (Real.tan θ) φ) (he : EvenOn (Real.tan θ) φ) :
    IsCompact (closure (remainder F.equation (chartJ O H hθ D) (chartP O hθ Q) ''
      (Icc 1 2 ×ˢ closure (O.domain C c δ)))) := by
  have hp := lower_compact (C:=C) O F hk hc hδ hs he
  let J := chartJ O H hθ D
  let f (z : Output G L × N.Even) := z.1 - J (z.2,0)
  have ht := ((principal_compact O F hD hQ hδ).prod hp).image (f:=f) (by unfold f; fun_prop)
  refine ht.of_isClosed_subset isClosed_closure (closure_minimal ?_ ht.isClosed)
  rintro _ ⟨⟨q,s⟩,hs,rfl⟩
  refine ⟨(principal O F hθ D Q s,lower O F (q,s)),⟨subset_closure ⟨s,hs.2,rfl⟩,
    subset_closure ⟨(q,s),hs,rfl⟩⟩,?_⟩
  change J (F.multiplier.op s (O.S s),F.start.boundary s) - chartP O hθ Q s s -
      J (lower O F (q,s),0) =
    J (F.equation (q,s)) - chartP O hθ Q s s
  rw [sub_right_comm,← map_sub]
  congr 2
  exact Prod.ext (sub_sub_cancel _ _) (sub_zero _)

theorem K_compact (hk : k ≤ n) (hc : 0 < c) (hδ : 0 < δ)
    (hs : Smooth (Real.tan θ) φ) (he : EvenOn (Real.tan θ) φ) :
    IsCompact (closure (K F.equation (chartJ O H hθ D) (chartP O hθ Q) ''
      (Icc 1 2 ×ˢ closure (O.domain C c δ)))) := by
  let f (z : (Output G L →L[ℝ] M.Even) × Output G L) := z.1 z.2
  have ht := (hQ.inverses.prod (remainder_compact O F hD hQ hk hc hδ hs he)).image
    (f:=f) (continuous_fst.clm_apply continuous_snd)
  refine ht.of_isClosed_subset isClosed_closure (closure_minimal ?_ ht.isClosed)
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨((chartP O hθ Q z.2).inverse,remainder F.equation (chartJ O H hθ D) (chartP O hθ Q) z),
    ⟨subset_closure ⟨z.2,hz.2,rfl⟩,subset_closure ⟨z,hz,rfl⟩⟩,rfl⟩


theorem reduction (hk : 1 ≤ k) (hkn : k < n) (hc : 0 < c) (hδ : 0 < δ)
    (hs : Smooth (Real.tan θ) φ) (he : EvenOn (Real.tan θ) φ) :
    Reduction F (O.domain C c δ) (chartJ O H hθ D) (chartP O hθ Q) :=
  ⟨hQ.cont,chartJ_iso O H hθ (auxiliary_iso O hθ (by omega) hD),
    hQ.iso,K_compact O F hD hQ hkn.le hc hδ hs he⟩

end CapillaryCurvature.Continuation.Quotient
