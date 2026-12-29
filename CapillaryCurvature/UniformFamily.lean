import CapillaryCurvature.UniformSymbol

/-! # The common Schauder estimate for a family of convex caps -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace Set Matrix
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Estimates

variable {ι : Type} {n k m : ℕ} {R p a b δ B : ℝ} {α : ℝ≥0}
    {U Φ : ι → E n → ℝ} {T : ι → ℝ} {φ : E n → ℝ} {V : E n → E n} {d : Orders n}

structure Family (R : ℝ) (α : ℝ≥0) (k : ℕ) (p : ℝ)
    (Φ U : ι → E n → ℝ) : Prop where
  range : RangeCondition R α
  low : 1 ≤ k
  high : k < n
  solves : ∀ i, CapillaryCurvature.Solution R k p (Φ i) (U i)
  smooth : ∀ i, Smooth R (U i)
  datum : ∀ i, Smooth R (Φ i)
  value : Uniform α U (disk n R)
  grad : Uniform α (fun i => fderiv ℝ (U i)) (disk n R)
  hess : Uniform α (fun i => D2 (U i)) (disk n R)
  lower : ∃ δ : ℝ, 0 < δ ∧ ∀ i x, x ∈ disk n R → (Hess (U i) x - δ • Hess w x).PosSemidef
  right : ∀ d, Bounded R α d U → Bounded R α d (fun i => rhs p (Φ i) (U i))

namespace Family

variable (h : Family R α k p Φ U)

def operator (k : ℕ) (p : ℝ) (Φ U : ι → E n → ℝ) (i : ι) :=
  Regularity.symbol k p (Φ i) (U i)

private theorem dualFinite : FiniteDimensional ℝ (DualMat n) :=
  inferInstanceAs (FiniteDimensional ℝ (DualMat n))

include h

theorem coefficients (hh : Bounded R α d (fun i => D2 (U i)))
    (hu : Bounded R α d U) :
    Bounded R α d (operator k p Φ U) ∧
    Bounded R α d (fun i => Regularity.background k p (Φ i) (U i)) ∧
    Bounded R α d (fun i => Interior.denominator k (U i)) := by
  have hw := weightFamily_bound (ι:=ι) h.range d
  have hC := invariant (ι:=ι) (n:=n) (f:=fun _ => (n.choose k:ℝ)) h.range
    (fun _ _ => contDiffAt_const) d
  have ht := (h.right _ hu).mul hC
  have ht' {F : ι → E n → DualMat n} (hF : Bounded R α d F) :=
    @Bounded.smul _ _ _ _ (DualMat n) _ _ _ _ dualFinite _ ht hF
  refine ⟨?_,?_,?_⟩
  · refine (@Bounded.sub _ _ _ _ (DualMat n) _ _ _ _ _ dualFinite
      (hh.coefficients hw n) (ht' (hh.coefficients hw (n-k)))).eq ?_
    intro i x
    rw [operator,Regularity.symbol_eq]
    rfl
  · refine (ht' (hw.coefficients hh k)).eq ?_
    intro i x
    rw [Regularity.background_eq h.high.le]
    rfl
  · have hc : ContDiff ℝ ∞ (fun z : Mat n × Mat n => md (n-k) z.1 z.2) :=
      contDiff_iff_contDiffAt.mpr (md_pair_cd (n-k))
    exact hC.mul ((hh.matrix.prod hw.matrix).post hc)

theorem common : Common R α (operator k p Φ U) := by
  have hh : Bounded R α .base (fun i => D2 (U i)) :=
    ⟨h.range,fun i => smooth_d (smooth_d (h.smooth i)),h.hess⟩
  have hu : Bounded R α .base U := ⟨h.range,h.smooth,h.value⟩
  refine ⟨(h.coefficients hh hu).1.uniform,?_,?_⟩
  · obtain ⟨δ,hδ,hl⟩ := h.lower
    obtain ⟨K,hK,hm⟩ := hh.matrix.uniform.image_compact
    have hc := state_compact hK (EK.weightSet_compact n R) δ
    refine ⟨_,hc.image_of_continuousOn (coefficient_cont hδ (EK.weightSet_pd (n:=n) (R:=R)) k),
      fun i x hx => ?_,?_⟩
    · refine ⟨(Hess (U i) x,Hess w x),⟨⟨hm i hx,⟨x,hx,rfl⟩⟩,hl i x hx⟩,?_⟩
      have hd := md_pos ((h.solves i).cap.Hess_posDef hx) (Hess_w_pos x) (n-k)
      rw [coefficient_eq,operator,Regularity.symbol]
      have he : multiplier k (Hess (U i) x,Hess w x) = rhs p (Φ i) (U i) x * n.choose k :=
        (div_eq_iff hd.ne').mpr ((h.solves i).quotient h.high.le hx)
      rw [he]
    · rintro _ ⟨⟨H,P⟩,⟨⟨_,⟨x,hx,rfl⟩⟩,hh'⟩,rfl⟩ v hv
      exact coefficient_pos x (state_pd hδ (Hess_w_pos x) hh') h.low h.high hv
  · intro i x hx M
    have hu := (h.solves i).cap
    have hn := outer_ne h.range.pos (show x ∈ DiskSpace.outer n R from hx.ge)
    have hc (j : ℕ) := slot_mirror hn j (Hess (U i) x) (Hess (model R) x) M
    have hm := model_cap n R
    simp only [Hess_mirror h.range.pos hu.reg hu.robin hx,
      Hess_mirror h.range.pos hm.reg hm.robin hx] at hc
    simp only [Hess_model R] at hc
    rw [operator,Regularity.symbol,Interior.A_apply,Interior.A_apply,hc,hc]

end Family

end CapillaryCurvature.Estimates
