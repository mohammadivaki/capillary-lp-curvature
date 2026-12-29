import CapillaryCurvature.StartSystem
import CapillaryCurvature.PathGradient

/-! # The prescribed data along the degree homotopy -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace CapillaryLp.DiskSpace.HolderModel Set Filter Topology
open scoped NNReal ContDiff

namespace CapillaryCurvature.Continuation

variable {n k : ℕ} {R p C c δ : ℝ} {α : ℝ≥0} {φ f g s : E n → ℝ} {x : E n}
    {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {z z₀ : M.Even} {O : Operators M N n}


open Start
variable (F : Start.System M N J k p f) (G : Start.System M N J k p g)

def stage (t : ℝ) : Start.System M N J k p (path f g t) where
  range := F.range
  interior z := (1-t) • F.interior z + t • G.interior z
  boundary := F.boundary
  smooth z hz := ((contDiffAt_const (c:=1-t)).smul (F.smooth _ hz)).add
    ((contDiffAt_const (c:=t)).smul (G.smooth _ hz))
  value z s hz hc he := by
    intro x hx
    rw [← N.atPoint_apply ⟨x,hx⟩,map_add,map_smul,map_smul,N.atPoint_apply,N.atPoint_apply,
      F.value z s hz hc he hx,G.value z s hz hc he hx]
    simp only [Start.residual,CapillaryCurvature.path,smul_eq_mul]
    ring
  robin := F.robin

theorem stage_zero (z : M.Even) : (stage F G 0).equation z = F.equation z := by
  simp [stage,Start.System.equation]

theorem stage_cont {q : ℝ} (hz : Positive R (M.function z)) :
    ContinuousAt (fun w : ℝ × M.Even => (stage F G (w.1-1)).interior w.2) (q,z) :=
  by
    have hh : ContinuousAt (fun w : ℝ × M.Even => w.1 - 1) (q,z) :=
      continuousAt_fst.sub continuousAt_const
    have h₁ : ContinuousAt (fun w : ℝ × M.Even => F.interior w.2) (q,z) :=
      (F.smooth z hz).continuousAt.comp continuousAt_snd
    have h₂ : ContinuousAt (fun w : ℝ × M.Even => G.interior w.2) (q,z) :=
      (G.smooth z hz).continuousAt.comp continuousAt_snd
    exact (((continuousAt_const (y := (1:ℝ))).sub hh).smul h₁).add (hh.smul h₂)

end CapillaryCurvature.Continuation
