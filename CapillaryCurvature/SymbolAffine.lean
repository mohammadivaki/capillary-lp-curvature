import CapillaryCurvature.SymbolPositive
import CapillaryCurvature.SymbolSmooth
import CapillaryCurvature.SymbolDerivative

/-! # The uniform ellipticity estimate before the stereographic change of variables -/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate CapillaryLp.DiskSpace
  CapillaryLp.DiskSpace.HolderModel Set Filter Topology Matrix
open scoped NNReal ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace CapillaryCurvature.Continuation.Symbol

open Wide

variable {n k : ℕ} {R θ C c δ B : ℝ} {α : ℝ≥0} {x z b : E n} {H : Mat n}
    {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {O : Operators M N n} {s : M.Even}

theorem affine_derivative (k : ℕ) (x : E n) (hh : H.PosDef) (t : ℝ) :
    HasFDerivAt (fun D : Mat n ↦ (n.choose k:ℝ) *
      (jetValue n x (H + w x • D) / jetValue (n-k) x (H + w x • D) - t))
      (affine k x H) 0 := by
  have hn := jetSymbol_hasFDerivAt n x H 0
  have hd := jetSymbol_hasFDerivAt (n-k) x H 0
  simp only [sub_zero] at hn hd
  have hp : 0 < jetValue (n-k) x (H + w x • (0:Mat n)) := by
    simpa using jetValue_pos (Nat.sub_le n k) x hh
  simpa only [smul_zero,add_zero,affine] using ratio_derivative k hn hd hp t

private theorem extended (n k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ f : E n × Mat n → DualMat n, ContDiff ℝ ∞ f ∧
      ∀ p : E n × Mat n, a < jetValue (n-k) p.1 p.2 → f p = affine k p.1 p.2 := by
  have hs (j : ℕ) : ContDiff ℝ ∞ (fun z : E n × Mat n => jetSymbol j z.1 z.2) :=
    Frozen.scale_smooth (Y:=DualMat n) (w_smooth.comp contDiff_fst)
      (Frozen.scale_smooth (Y:=DualMat n) ((sigmaFactor_cd n j).comp contDiff_fst)
        ((principalMD_cd j n).comp
          (contDiff_snd.prodMk ((Frozen.hessian_smooth w_smooth).comp contDiff_fst))))
  have hd := (reciprocal_smooth ha).comp (jetValue_smooth n (n-k))
  have hp := Frozen.scale_smooth (Y:=DualMat n) hd (hs n)
  have hq := Frozen.scale_smooth (Y:=DualMat n) ((jetValue_smooth n n).mul (hd.pow 2)) (hs (n-k))
  refine ⟨_,Frozen.scale_smooth (Y:=DualMat n) (contDiff_const (c:=(n.choose k:ℝ))) (hp.sub hq),?_⟩
  intro p h
  simp only [Function.comp_def,affine,ratioSymbol,reciprocal_eq ha h,
    div_eq_mul_inv,one_mul,inv_pow]
  rfl

theorem affine_elliptic (hk : 1 ≤ k) (hkn : k < n)
    (hδ : 0 < δ) (R B : ℝ) :
    ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ z ∈ jetSet n R n B δ,
      EllipticBounds l L (affine k z.1.val z.2) := by
  obtain ⟨a,ha,hlow⟩ := jet_lower n k R B hδ
  obtain ⟨g,hg,hge⟩ := extended n k ha
  let f (z : disk n R × Mat n) := g (z.1.val,z.2)
  have hc : Continuous f :=
    hg.continuous.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  have he (z : disk n R × Mat n) (hz : z ∈ jetSet n R n B δ) :
      f z = affine k z.1.val z.2 := hge _ (hlow z hz)
  obtain ⟨l,L,hl,hL,hb⟩ := compact_elliptic ((jetSet_compact n R n B δ).image hc) (by
    rintro _ ⟨z,hz,rfl⟩ b hn
    rw [he z hz]
    exact affine_pos hk hkn _ (jet_posDef hδ hz) hn)
  refine ⟨l,L,hl,hL,fun z hz ↦ ?_⟩
  rw [← he z hz]
  exact hb _ (mem_image_of_mem f hz)

theorem uniform_elliptic (O : Operators M N n) (hk : 1 ≤ k) (hkn : k < n)
    (hδ : 0 < δ) (C c : ℝ) :
    ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ s ∈ closure (O.domain C c δ),
      ∀ u, C2 R u → EqOn (M.function s) u (disk n R) →
      ∀ x ∈ disk n R, EllipticBounds l L (affine k x (Hess (CapillaryLp.lift u) x)) := by
  obtain ⟨l,L,hl,hL,hb⟩ := affine_elliptic hk hkn hδ R (O.hessianBound C)
  refine ⟨l,L,hl,hL,fun s hs u hu he x hx ↦ ?_⟩
  have hv : C2 R (CapillaryLp.lift u) := fun y hy => (w_cd2 y).mul (hu _ hy)
  rw [← matrixField_eq M O.range.pos (O.affine_eq he) hv hx]
  have hh := hb _ (Operators.closed_jet hs ⟨x,hx⟩)
  exact hh

end CapillaryCurvature.Continuation.Symbol
