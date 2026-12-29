import CapillaryCurvature.SymbolContinuous
import CapillaryCurvature.SymbolRegular
import CapillaryCurvature.SymbolElliptic

/-! # The compact family of LLN coefficients for the quotient

The compact parametrization and passage to the closure below are
adapted from the private lemmas of CapillaryLp.LLNCoefficient.
-/

noncomputable section

open CapillaryLp CapillaryLp.DiskSpace CapillaryLp.Wide Set Metric Filter Topology TauCeti
open CapillaryLp.DiskSpace.LLN (Coeff coeff coeff_continuous)
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Continuation.Symbol

variable {n k : ℕ} {R θ δ : ℝ} {α : ℝ≥0}

section Compact

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Y]
    {U : Set Y}

/-- On a compact set of Hölder functions, point evaluations determine the topology. -/
private theorem continuous_of_eval (M : HolderModel n R α 1 X)
    (hR : 0 < R) (f : Y → M.Carrier) (hc : IsCompact (closure (f '' U)))
    (he : ∀ x : disk n R, Continuous (fun t : U => raw (M.store (f t.val)) x)) :
    ContinuousOn f U := by
  let K := closure (f '' U)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let E₁ (u : K) (x : disk n R) := HolderSpace.evalCLM x (M.store u.val)
  have hec : Continuous E₁ := continuous_pi fun x =>
    (HolderSpace.evalCLM x).continuous.comp (M.store.continuous.comp continuous_subtypeVal)
  have hei : Function.Injective E₁ := by
    intro u v huv
    exact Subtype.ext (M.inj hR (HolderSpace.ext fun x => congrFun huv x))
  let F (t : U) : K := ⟨f t.val,subset_closure (mem_image_of_mem f t.property)⟩
  have hf : Continuous F := by
    apply (hec.isClosedEmbedding hei).isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro x
    have hh := he x
    simp only [raw_coe] at hh
    exact hh
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.comp hf)

private theorem parametrize [CompleteSpace X] [FiniteDimensional ℝ X]
    (hr : RangeCondition R α) (F : Y → E n → X)
    (hb : UniformRegular R α 2 (fun t : U => F t.val))
    (he : ∀ x : disk n R, Continuous (fun t : U => F t.val x)) :
    ∃ f : Y → (HolderModel.build n R α 1 X).Carrier, ContinuousOn f U ∧
      (∀ t ∈ U, EqOn (raw ((HolderModel.build n R α 1 X).store (f t))) (F t) (disk n R)) ∧
      IsCompact (closure (f '' U)) := by
  classical
  let M := HolderModel.build n R α 1 X
  choose g hg using fun t : U => M.represent hr.low (F t.val) (hb.down.regular t)
  let f (t : Y) := if ht : t ∈ U then g ⟨t,ht⟩ else 0
  have hf (t : Y) (ht : t ∈ U) : EqOn (raw (M.store (f t))) (F t) (disk n R) := by
    rw [show f t = g ⟨t,ht⟩ by simp [f,ht]]
    exact hg _
  have hc : IsCompact (closure (f '' U)) := by
    rw [image_eq_range]
    exact UniformRegular.compact_range (UniformRegular.build_total (X:=X) (m:=1) hr
      (z:=fun t : U => f t.val) (hb.lip.congr fun t => (hf _ t.property).symm))
  refine ⟨f,continuous_of_eval M hr.pos f hc ?_,hf,hc⟩
  intro x
  exact (he x).congr fun t => (hf t.val t.property x.property).symm

end Compact

private theorem elliptic_closure {l L : ℝ} {S : Set (Coeff n R α)}
    (hb : ∀ b ∈ S, ∀ x ∈ disk n R, EllipticBounds l L (coeff b x)) :
    ∀ b ∈ closure S, ∀ x ∈ disk n R, EllipticBounds l L (coeff b x) := by
  intro b hb' x hx
  have hc (v w : E n) :
      Continuous (fun a : Coeff n R α => form (principal n (coeff a x)) v w) := by
    simp_rw [← inner_act]
    exact (((action n).continuous.comp ((principal n).continuous.comp
      (coeff_continuous x hx))).clm_apply continuous_const).inner continuous_const
  constructor
  · intro v
    exact le_on_closure (fun a ha => (hb a ha x hx).1 v) continuousOn_const
      (hc v v).continuousOn hb'
  · intro v w
    exact le_on_closure (fun a ha => (hb a ha x hx).2 v w) (hc v w).abs.continuousOn
      continuousOn_const hb'

variable {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}

/-- The principal coefficients form a relatively compact set in the even
first-order Hölder space. The ellipticity bounds hold on its closure. -/
theorem coefficient_exists (O : Operators M N n) (D : Operators M N (n-k)) (hθ : Acute θ) (hk : 1 ≤ k)
    (hkn : k < n) (hδ : 0 < δ) (C c : ℝ) :
    ∃ f : M.Even → Coeff n (radius θ) α, ContinuousOn f (closure (O.domain C c δ)) ∧
      (∀ s ∈ closure (O.domain C c δ), EqOn (coeff (f s)) (A k O D s) (disk n (radius θ))) ∧
      IsCompact (closure (f '' closure (O.domain C c δ))) ∧
      ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ a ∈ closure (f '' closure (O.domain C c δ)),
        ∀ z ∈ disk n (radius θ), EllipticBounds l L (coeff a z) := by
  let U := closure (O.domain C c δ)
  have hr : RangeCondition (radius θ) α := ⟨radius_pos (of_acute hθ),O.range.low,O.range.high⟩
  have he (z : disk n (radius θ)) : Continuous (fun t : U => A k O D t.val z) :=
    A_continuous O D hθ hδ C c z
  obtain ⟨f,hf,hA,hc⟩ := @parametrize n (radius θ) α (DualMat n) M.Even _ _ _ U
    (by exact FiniteDimensional.completeSpace ℝ (DualMat n))
    (inferInstanceAs (FiniteDimensional ℝ (DualMat n))) hr (A k O D) (A_regular O D hθ hδ C c) he
  have hv (s : M.Even) (hs : s ∈ U) :
      EqOn (coeff (f s)) (A k O D s) (disk n (radius θ)) := by
    intro z hz
    unfold LLN.coeff
    rw [hA s hs hz,hA s hs (show -z ∈ disk n (radius θ) by simpa using hz),A_even k O D hθ s hz,
      ← two_smul ℝ,smul_smul,show (1/2:ℝ) * 2 = 1 by norm_num,one_smul]
  obtain ⟨l,L,hl,hL,hb⟩ := A_elliptic O D hθ hk hkn hδ C c
  refine ⟨f,hf,hv,hc,l,L,hl,hL,elliptic_closure ?_⟩
  rintro _ ⟨s,hs,rfl⟩ z hz
  rw [hv s hs hz]
  exact hb s hs z hz


end CapillaryCurvature.Continuation.Symbol
