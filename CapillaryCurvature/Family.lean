import CapillaryCurvature.Normalize
import CapillaryCurvature.Stage
import CapillaryCurvature.StartIso

/-! # The quotient operator and the Robin boundary condition

The continuation parameter q ranges from 1 to 2. Thus t = q − 1 ranges
from 0 to 1. The factor multiplying the interior equation is one at
the model cap, where the residual vanishes. -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace CapillaryLp.DiskSpace.HolderModel Set Filter Topology
open scoped NNReal ContDiff

namespace CapillaryCurvature.Continuation

variable {n k : ℕ} {R p C c δ : ℝ} {α : ℝ≥0} {φ f g s : E n → ℝ} {x : E n}
    {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {z z₀ : M.Even} {O : Operators M N n}


structure Family (M : HolderModel n R α 4 ℝ) (N : HolderModel n R α 2 ℝ)
    (J : HolderModel n R α 3 ℝ) (k : ℕ) (p : ℝ) (φ : E n → ℝ) where
  start : Start.System M N J k p (modelData k R p)
  finish : Start.System M N J k p φ
  multiplier : Normalizer M N k

theorem family (M : HolderModel n R α 4 ℝ) (N : HolderModel n R α 2 ℝ)
    (J : HolderModel n R α 3 ℝ) (hr : RangeCondition R α)
    (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p)
    (hf : Smooth R φ) (hφ : Positive R φ) (he : EvenOn R φ) :
    Nonempty (Family M N J k p φ) := by
  obtain ⟨F⟩ := Start.system_nonempty M N J hr hk hkn hp.le
    (modelData_smooth hr.pos hkn.le p) (modelData_positive hr.pos hkn.le p)
    (modelData_even n k R p)
  obtain ⟨G⟩ := Start.system_nonempty M N J hr hk hkn hp.le hf hφ he
  obtain ⟨L⟩ := normalizer_nonempty M N hr k
  exact ⟨F,G,L⟩

namespace Family
variable (F : Family M N J k p φ)

def equation (a : ℝ × M.Even) : N.Even × J.Boundary :=
  (F.multiplier.op a.2 ((stage F.start F.finish (a.1-1)).interior a.2),
    F.start.boundary a.2)

theorem equation_cont (hc : 0 < c) (hδ : 0 < δ) :
    ContinuousOn F.equation (Icc 1 2 ×ˢ closure (O.domain C c δ)) := by
  rintro ⟨q,z⟩ hz
  have hp := FamilySystem.closed_pos hc hz.2
  have hd := closed_sigma F.multiplier.D (Nat.sub_le n k) hδ hz.2
  have hl : ContinuousAt (fun w : ℝ × M.Even => F.multiplier.op w.2) (q,z) :=
    (F.multiplier.smooth z hd).continuousAt.comp continuousAt_snd
  apply ContinuousAt.continuousWithinAt
  exact ((hl.clm_apply (stage_cont F.start F.finish hp)).prodMk_nhds
    (F.start.boundary.continuous.continuousAt.comp continuousAt_snd))

theorem zeros {q : ℝ} (hk : k ≤ n) (hδ : 0 < δ)
    (hz : z ∈ closure (O.domain C c δ)) :
    F.equation (q,z) = 0 ↔ (stage F.start F.finish (q-1)).equation z = 0 := by
  constructor
  · intro h
    have hb : F.start.boundary z = 0 := congrArg Prod.snd h
    exact Prod.ext (F.multiplier.inj hk
      (closed_sigma F.multiplier.D (Nat.sub_le n k) hδ hz) _
      (congrArg Prod.fst h)) hb
  · intro h
    have hb : F.start.boundary z = 0 := congrArg Prod.snd h
    have hh : (stage F.start F.finish (q-1)).interior z = 0 := congrArg Prod.fst h
    refine Prod.ext ?_ hb
    change F.multiplier.op z ((stage F.start F.finish (q-1)).interior z) = 0
    rw [hh,map_zero]

theorem start_zero (hk : k ≤ n) (he : EqOn (M.function z₀) (ell R) (disk n R)) :
    F.start.equation z₀ = 0 :=
  (F.start.equation_zero_iff hk (model_cap n R) (model_positive n F.start.range.pos) he).mpr
    (model_solution F.start.range.pos hk p)

theorem derivative (hk : k ≤ n) (he : EqOn (M.function z₀) (ell R) (disk n R)) :
    HasFDerivAt (fun z => F.equation (1,z)) (F.start.linearization z₀) z₀ := by
  obtain ⟨hl,hop⟩ := F.multiplier.model hk he
  have hh : F.start.interior z₀ = 0 := congrArg Prod.fst (F.start_zero hk he)
  have hp := Start.model_positive_at F.start.range.pos he
  have hd := ((F.multiplier.smooth z₀ hl).differentiableAt (by simp)).hasFDerivAt.clm_apply
    ((F.start.smooth z₀ hp).differentiableAt (by simp)).hasFDerivAt
  rw [hop,hh,map_zero,add_zero,ContinuousLinearMap.id_comp] at hd
  simpa only [equation,sub_self,stage,sub_zero,one_smul,zero_smul,add_zero,
    Start.System.linearization] using hd.prodMk F.start.boundary.hasFDerivAt

end Family
end CapillaryCurvature.Continuation
