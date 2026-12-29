import CapillaryCurvature.Family
import CapillaryCurvature.Model

/-! # Zeros in the closure and uniqueness of the starting zero -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace CapillaryLp.DiskSpace.HolderModel Set Filter Topology
open scoped NNReal ContDiff

namespace CapillaryCurvature.Continuation

variable {n k : ℕ} {R p C c δ : ℝ} {α : ℝ≥0} {φ f g s : E n → ℝ} {x : E n}
    {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {z z₀ : M.Even} {O : Operators M N n}


namespace Family
variable (F : Family M N J k p φ) {q : ℝ}

theorem closed_solution (hk : k ≤ n) (hc : 0 < c) (hδ : 0 < δ)
    (hz : z ∈ closure (O.domain C c δ)) (hz' : F.equation (q,z) = 0) :
    ∃ u, Solution R k p (path (modelData k R p) φ (q-1)) u ∧ EvenOn R u ∧
      Regular R α 4 (support u) ∧ EqOn (M.function z) (support u) (disk n R) := by
  obtain ⟨s,hs,hr,he,hv⟩ := M.representative O.range (by decide) z
  have hp := FamilySystem.closed_pos hc hz
  have hzero := (F.zeros hk hδ hz).mp hz'
  have hb : F.start.boundary z = 0 := congrArg Prod.snd hzero
  have hv' : EqOn (M.function z) (support (CapillaryLp.lift s)) (disk n R) := by
    rwa [support_lift]
  have hc' : Cap R (CapillaryLp.lift s) := by
    have hu : C2 R (CapillaryLp.lift s) := fun x hx => (w_cd2 x).mul (hs x hx)
    refine ⟨hu,fun x hx => posAt_of_pd (hu x hx) (closed_pd hδ hz hs hv hx),?_⟩
    intro x hx
    have hd := F.start.boundary_value hs hv (⟨x,hx⟩ : Rim n R)
    rw [hb,map_zero] at hd
    exact (mu_iff O.range.pos (hs.diff (mem_disk.mpr hx.le))).mp (sub_eq_zero.mp hd.symm)
  have hpos : Positive R (CapillaryLp.lift s) := fun x hx =>
    mul_pos (w_pos x) ((hp x hx).trans_eq (hv hx))
  refine ⟨CapillaryLp.lift s,((stage F.start F.finish (q-1)).equation_zero_iff hk hc' hpos hv').mp
    hzero,?_,(M.function_reg z).congr hv',hv'⟩
  intro x hx
  rw [CapillaryLp.lift,CapillaryLp.lift,w_neg,he _ hx]

theorem unique (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < (k:ℝ)+1)
    (hc : 0 < c) (hδ : 0 < δ) (he : EqOn (M.function z₀) (ell R) (disk n R))
    (hz : z ∈ O.domain C c δ) (hz' : F.equation (1,z) = 0) : z = z₀ := by
  obtain ⟨u,hu,_,_,hv⟩ := F.closed_solution hkn.le hc hδ (subset_closure hz) hz'
  rw [sub_self,path_zero] at hu
  have heq := model_unique O.range.pos hk hkn hp hpk hu
  apply M.ext_even O.range.pos
  intro x hx
  rw [hv hx,he hx,ell,support,support,heq hx]

theorem model_zero (hk : k ≤ n) (hδ : 0 < δ)
    (hz : z₀ ∈ O.domain C c δ) (he : EqOn (M.function z₀) (ell R) (disk n R)) :
    F.equation (1,z₀) = 0 := by
  rw [F.zeros hk hδ (subset_closure hz),sub_self,stage_zero]
  exact F.start_zero hk he

end Family
end CapillaryCurvature.Continuation
