import CapillaryCurvature.SymbolDefs

/-! # A positive lower bound for the denominator on the closed admissible set -/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate CapillaryLp.DiskSpace
  CapillaryLp.DiskSpace.HolderModel Set Filter Topology Matrix
open scoped NNReal ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace CapillaryCurvature.Continuation.Symbol

open Wide

variable {n k : ℕ} {R θ C c δ B : ℝ} {α : ℝ≥0} {x z b : E n} {H : Mat n}
    {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {O : Operators M N n} {s : M.Even}

theorem jetValue_smooth (n k : ℕ) :
    ContDiff ℝ ∞ (fun z : E n × Mat n ↦ jetValue k z.1 z.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  apply ((sigmaFactor_cd n k).comp contDiff_fst).contDiffAt.mul
  exact md_cd contDiffAt_snd ((Frozen.hessian_smooth w_smooth).comp contDiff_fst).contDiffAt k

theorem jet_posDef {y : disk n R × Mat n} (hδ : 0 < δ) (hy : y ∈ jetSet n R n B δ) :
    y.2.PosDef := by
  have hv := hδ.trans_le hy.2.2
  rw [jetValue, md_top] at hv
  exact hy.2.1.posDef_iff_det_ne_zero.mpr
    (pos_of_mul_pos_right hv (sigmaFactor_pos le_rfl _).le).ne'

theorem jetValue_pos (hk : k ≤ n) (x : E n) (hh : H.PosDef) : 0 < jetValue k x H :=
  mul_pos (sigmaFactor_pos hk x) (md_pos hh (Hess_w_pos x) _)

theorem jet_lower (n k : ℕ) (R B : ℝ) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ y ∈ jetSet n R n B δ, a < jetValue (n-k) y.1 y.2 := by
  let f (z : disk n R × Mat n) := jetValue (n-k) z.1 z.2
  have hw₀ : Continuous (fun x : disk n R => Hess w x.val) :=
    continuousOn_iff_continuous_domRestrict.mp (w_reg n R).Hess_cont
  have hw := hw₀.comp (continuous_fst (Y:=Mat n))
  have hm : Continuous (fun z : Mat n × Mat n => md (n-k) z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun p => (md_pair_cd (n-k) p).continuousAt
  have ha : Continuous (fun z : disk n R × Mat n => z.1.val) :=
    continuous_subtypeVal.comp (continuous_fst (X:=↥(disk n R)) (Y:=Mat n))
  have hpair := (continuous_snd (X:=↥(disk n R)) (Y:=Mat n)).prodMk hw
  have hc := ((sigmaFactor_cd n (n-k)).continuous.comp ha).mul (hm.comp hpair)
  simp only [Function.comp_def] at hc
  have hf : Continuous f := hc
  rcases (jetSet n R n B δ).eq_empty_or_nonempty with he|he
  · exact ⟨1,one_pos,by simp [he]⟩
  obtain ⟨z,hz,hmin⟩ := (jetSet_compact n R n B δ).exists_isMinOn he hf.continuousOn
  have hp : 0 < f z := jetValue_pos (Nat.sub_le n k) _ (jet_posDef hδ hz)
  exact ⟨f z / 2,half_pos hp,fun _ hy ↦ (half_lt_self hp).trans_le (hmin hy)⟩

theorem sigma_eq_jet (O : Operators M N n) (D : Operators M N k)
    (s : M.Even) (hx : x ∈ disk n R) :
    N.function (D.S s) x = jetValue k x (matrixField M (O.W s) x) := by
  obtain ⟨u,hu,_,_,he⟩ := M.representative O.range (by decide) s
  have hv : C2 R (CapillaryLp.lift u) := fun y hy => (w_cd2 y).mul (hu _ hy)
  rw [matrixField_eq M O.range.pos (O.affine_eq he) hv hx, jetValue_hess, D.symmetric s u hu he hx]

theorem sigma_lower (O : Operators M N n) (D : Operators M N (n-k))
    (hδ : 0 < δ) (C c : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ s ∈ closure (O.domain C c δ),
      ∀ x ∈ disk n R, a < N.function (D.S s) x := by
  obtain ⟨a,ha,h⟩ := jet_lower n k R (O.hessianBound C) hδ
  refine ⟨a,ha,fun s hs x hx ↦ ?_⟩
  rw [sigma_eq_jet O D s hx]
  have hu := h _ (Operators.closed_jet hs ⟨x,hx⟩)
  exact hu

end CapillaryCurvature.Continuation.Symbol
