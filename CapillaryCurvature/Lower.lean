import CapillaryCurvature.Family
import CapillaryLp.LLNPower

/-! # Compactness of the prescribed power along the entire path -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace CapillaryLp.DiskSpace.HolderModel Set Filter Topology
open scoped NNReal ContDiff

namespace CapillaryCurvature.Continuation

variable {n k : ℕ} {R p C c δ : ℝ} {α : ℝ≥0} {φ f g s : E n → ℝ} {x : E n}
    {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {z z₀ : M.Even} {O : Operators M N n}


variable (O : Operators M N n) (F : Family M N J k p φ)

def lower (w : ℝ × M.Even) :=
  F.multiplier.op w.2 (O.S w.2) - (F.equation w).1

theorem lower_value (_hk : k ≤ n) (hc : 0 < c) (hδ : 0 < δ)
    (hz : z ∈ closure (O.domain C c δ)) (q : ℝ) (hx : x ∈ disk n R) :
    N.function (lower O F (q,z)) x =
      (n.choose k : ℝ) * (M.function z x ^ (p-1) * path (modelData k R p) φ (q-1) x) := by
  obtain ⟨s,hs,_,_,he⟩ := M.representative O.range (by decide) z
  have hp := FamilySystem.closed_pos hc hz
  have hd := closed_sigma F.multiplier.D (Nat.sub_le n k) hδ hz
  change N.function (F.multiplier.op z (O.S z) -
    F.multiplier.op z ((stage F.start F.finish (q-1)).interior z)) x = _
  rw [← map_sub,F.multiplier.value _ hd _ _ hx,← N.atPoint_apply ⟨x,hx⟩
      (O.S z - (stage F.start F.finish (q-1)).interior z),map_sub,N.atPoint_apply,
    N.atPoint_apply,O.symmetric z s hs he hx,
    (stage F.start F.finish (q-1)).value _ s hp hs he hx,Start.residual,he hx]
  have hdn := (hd _ hx).ne'
  rw [← F.multiplier.D.symmetric z s hs he hx]
  field_simp
  ring

theorem lower_compact (hk : k ≤ n) (hc : 0 < c) (hδ : 0 < δ)
    (hs : Smooth R φ) (he : EvenOn R φ) :
    IsCompact (closure (lower O F '' (Icc 1 2 ×ˢ closure (O.domain C c δ)))) := by
  obtain ⟨L,hL⟩ := M.lowerMap N O.range (by decide)
  obtain ⟨y,hy⟩ := N.of_even O.range.low (regular_smooth O.range.high.le hs 2) he
  obtain ⟨W,hW⟩ := N.power_exists O.range
  obtain ⟨A,hA⟩ := N.bilinear O.range
  obtain ⟨m,hm⟩ := N.of_even O.range.low
    (regular_smooth O.range.high.le (modelData_smooth O.range.pos hk p) 2)
    (modelData_even n k R p)
  let S := closure (L '' closure (O.domain C c δ))
  have hs : IsCompact S := M.lower_compact N O.range (by decide) (S:=closure (O.domain C c δ)) (B:=C)
    (fun z hz => (Operators.closed_bounds hz).1) hL
  have hl (z) (hz : z ∈ S) : Positive R (N.function z) := by
    intro x hx
    let a : disk n R := ⟨x,hx⟩
    have hh : c ≤ 2 * N.atPoint a z := by
      refine closure_minimal (s:=L '' closure (O.domain C c δ))
        (t:={z | c ≤ 2 * N.atPoint a z}) ?_
        (isClosed_le continuous_const (continuous_const.mul (N.atPoint a).continuous)) hz
      rintro _ ⟨w,hw,rfl⟩
      change c ≤ 2 * N.atPoint a (L w)
      rw [N.atPoint_apply,hL w hx]
      exact ((Operators.closed_bounds hw).2 x hx).1
    rw [N.atPoint_apply] at hh
    change c ≤ 2 * N.function z x at hh
    linarith
  let f (z : ℝ × N.Even) := (p-1,z.2)
  let g (z : ℝ × N.Even) := (1-(z.1-1)) • m + (z.1-1) • y
  let B (z : ℝ × N.Even) := (n.choose k:ℝ) • A (W (f z)) (g z)
  have hB : ContinuousOn B (Icc 1 2 ×ˢ S) := by
    intro t ht
    have hf : Continuous f := continuous_const.prodMk continuous_snd
    have hg : Continuous g := by unfold g; fun_prop
    have h₁ := (hW.smooth (f t) (hl t.2 ht.2)).continuousAt.comp (f:=f) hf.continuousAt
    exact ((continuousAt_const (y := (n.choose k:ℝ))).smul
      ((A.continuous.continuousAt.comp h₁).clm_apply hg.continuousAt)).continuousWithinAt
  have hb := (isCompact_Icc.prod hs).image_of_continuousOn hB
  refine hb.of_isClosed_subset isClosed_closure (closure_minimal ?_ hb.isClosed)
  rintro _ ⟨⟨q,z⟩,⟨hq,hz⟩,rfl⟩
  have hz' : L z ∈ S := subset_closure ⟨z,hz,rfl⟩
  refine ⟨(q,L z),⟨hq,hz'⟩,N.ext_even O.range.pos fun x hx => ?_⟩
  rw [lower_value O F hk hc hδ hz q hx]
  unfold B
  rw [← N.atPoint_apply ⟨x,hx⟩,map_smul,N.atPoint_apply,hA _ _ hx]
  simp only [f,g,hW.apply _ _ (hl _ hz') hx,hL z hx,smul_eq_mul,path]
  simp only [← N.atPoint_apply ⟨x,hx⟩,map_add,map_smul,smul_eq_mul]
  simp only [N.atPoint_apply,hy hx,hm hx]

end CapillaryCurvature.Continuation
