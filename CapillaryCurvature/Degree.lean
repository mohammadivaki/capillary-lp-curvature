import CapillaryCurvature.Margin

/-! # The initial index and continuation for the curvature quotient -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace CapillaryLp.DiskSpace.HolderModel Set Filter Topology
open scoped NNReal ContDiff

namespace CapillaryCurvature.Continuation

variable {n k : ℕ} {R p C c δ : ℝ} {α : ℝ≥0} {φ f g s : E n → ℝ} {x : E n}
    {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {z z₀ : M.Even} {O : Operators M N n}


variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Analytic properties of the order reduction. The no-boundary-zero
condition is proved separately from the estimates. -/
structure Reduction (F : Family M N J k p φ) (U : Set M.Even)
    (D : N.Even × J.Boundary →L[ℝ] Z) (P : M.Even → M.Even →L[ℝ] Z) : Prop where
  cont : ContinuousOn P (closure U)
  aux : D.IsInvertible
  iso : ∀ x ∈ closure U, (P x).IsInvertible
  compact : IsCompact (closure (CapillaryLp.LLN.K F.equation D P '' (Icc 1 2 ×ˢ closure U)))

namespace Family
variable (F : Family M N J k p φ)
    {D : N.Even × J.Boundary →L[ℝ] Z} {P : M.Even → M.Even →L[ℝ] Z}

theorem smooth_zero (hk : k ≤ n) (hc : 0 < c) (hδ : 0 < δ)
    (hr : Regularity R α k p φ) {q : ℝ} (hq : q ∈ Icc 1 2)
    (hz : z ∈ closure (O.domain C c δ)) (hz' : F.equation (q,z) = 0) :
    ∃ u, Solution R k p (path (modelData k R p) φ (q-1)) u ∧
      Smooth R u ∧ EvenOn R u ∧ EqOn (M.function z) (support u) (disk n R) := by
  obtain ⟨u,hu,he,hs,hv⟩ := F.closed_solution hk hc hδ hz hz'
  have ht : q-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hq.1],by linarith [hq.2]⟩
  obtain ⟨v,hv',heq⟩ := hr _ ht u hu he hs
  obtain ⟨h₁,h₂,h₃⟩ := change_rep O.range.pos hu he hv' heq
  exact ⟨v,h₁,hv',h₂,hv.trans h₃.symm⟩

theorem homotopy (hk : k ≤ n) (hc : 0 < c) (hδ : 0 < δ)
    (hr : Regularity R α k p φ) (hm : Margin O k p φ C c δ)
    (ha : Reduction F (O.domain C c δ) D P) :
    CapillaryLp.LLN.Homotopy F.equation D P (O.domain C c δ) 2 := by
  refine ⟨O.domain_open,F.equation_cont hc hδ,ha.cont,ha.aux,ha.iso,ha.compact,?_⟩
  intro q hq z hz hz'
  obtain ⟨u,hu,hs,he,hv⟩ := F.smooth_zero hk hc hδ hr hq hz hz'
  exact hm (q-1) ⟨by linarith [hq.1],by linarith [hq.2]⟩ u hu hs he z hv

theorem initial_point (hk : k ≤ n) (hm : Margin O k p φ C c δ) :
    ∃ z ∈ O.domain C c δ, EqOn (M.function z) (ell R) (disk n R) := by
  have hs : Smooth R (model (n:=n) R) := fun _ _ => (model_smooth R).contDiffAt
  have he : EvenOn R (ell (n:=n) R) := by
    intro x hx
    simp only [ell,support,model_even n R _ hx,w_neg]
  obtain ⟨z,hz⟩ := M.of_even O.range.low
    (regular_smooth O.range.high.le (smooth_support hs) 4) he
  refine ⟨z,hm 0 (left_mem_Icc.mpr zero_le_one) (model R) ?_ hs (model_even n R) z hz,hz⟩
  rw [path_zero]
  exact model_solution O.range.pos hk p

theorem degree_nonzero (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < (k:ℝ)+1)
    (hc : 0 < c) (hδ : 0 < δ) (hr : Regularity R α k p φ) (hm : Margin O k p φ C c δ)
    (ha : Reduction F (O.domain C c δ) D P) :
    CapillaryLp.LLN.degree F.equation D P (O.domain C c δ) 1 ≠ 0 := by
  obtain ⟨z,hz,he⟩ := initial_point hkn.le hm
  have hh := F.homotopy hkn.le hc hδ hr hm ha
  have hi := hh.initial_index (by norm_num) hz (F.model_zero hkn.le hδ hz he)
    (fun _ hx h => F.unique hk hkn hp hpk hc hδ he hx h)
    (F.derivative hkn.le he) (F.start.initial_iso hk hkn hp hpk he)
  rcases hi with h|h <;> rw [h] <;> norm_num

theorem solve (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < (k:ℝ)+1)
    (hc : 0 < c) (hδ : 0 < δ) (hr : Regularity R α k p φ) (hm : Margin O k p φ C c δ)
    (ha : Reduction F (O.domain C c δ) D P) :
    ∃ u, Solution R k p φ u ∧ Smooth R u ∧ EvenOn R u := by
  have hh := F.homotopy hkn.le hc hδ hr hm ha
  have hi := F.degree_nonzero hk hkn hp hpk hc hδ hr hm ha
  have hq : (2:ℝ) ∈ Icc 1 2 := by norm_num
  obtain ⟨z,hz,he⟩ := hh.exists_zero hq hi
  obtain ⟨u,hu,hs,hv,_⟩ := F.smooth_zero hkn.le hc hδ hr hq (subset_closure hz) he
  rw [show (2:ℝ)-1 = 1 by norm_num,path_one] at hu
  exact ⟨u,hu,hs,hv⟩

end Family
end CapillaryCurvature.Continuation
