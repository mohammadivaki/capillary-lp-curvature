import CapillaryCurvature.QuotientJet
import CapillaryCurvature.SymbolLower
import CapillaryLp.LLNRemainder

/-! # The three components of the Li–Liu–Nguyen remainder

The formulas use the normalizing multiplier on the interior equation.
The oblique boundary operator is independent of the prescribed datum. -/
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

structure Frozen (O : Operators M N n) (B : Operators M N (n-k)) (hθ : Acute θ) (C c δ t : ℝ)
    (Q : M.Even → U.Even →L[ℝ] Output G L) : Prop where
  pos : 0 < t
  formula : ∀ s ∈ closure (O.domain C c δ), IsP (Symbol.A k O B s) (stereoOblique θ) t (Q s)
  cont : ContinuousOn (chartP O hθ Q) (closure (O.domain C c δ))
  iso : ∀ s ∈ closure (O.domain C c δ), (chartP O hθ Q s).IsInvertible
  inverses : IsCompact (closure ((fun s => (chartP O hθ Q s).inverse) '' closure (O.domain C c δ)))


variable (O : Operators M N n) (F : Family M N H k p φ) (hθ : Acute θ)

def principal (D : Input V W →L[ℝ] Output G L)
    (Q : M.Even → U.Even →L[ℝ] Output G L) (s : M.Even) : Output G L :=
  chartJ O H hθ D (F.multiplier.op s (O.S s),F.start.boundary s) - chartP O hθ Q s s

variable {s : M.Even}

theorem transfer_boundary (W : HolderModel n (radius θ) α 3 ℝ)
    (hu : C4 (radius θ) u)
    (he : EqOn (U.function (transfer O U hθ s)) u (disk n (radius θ))) (x : Rim n (radius θ)) :
    W.boundaryAt x (stereoTrace H W hθ O.range.low O.range.high.le (F.start.boundary s)) =
      boundaryExpr θ u x := by
  have hb : W.boundaryAt x (stereoTrace H W hθ O.range.low O.range.high.le
      (F.start.boundary s)) =
      U.gradient (stereoPull M U hθ O.range.low O.range.high.le s) x (stereoOblique θ x) -
      Real.cot θ * U.function (stereoPull M U hθ O.range.low O.range.high.le s) x := by
    rw [stereoTrace_apply,F.start.robin,
      stereoPull_mu M U hθ O.range.low O.range.high.le (by decide) s x.property,
      stereoPull_apply M U hθ O.range.low O.range.high.le s (mem_disk.mpr x.property.le),
      show (Real.tan θ)⁻¹ = Real.cot θ by rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div]]
    rfl
  rw [hb]
  have hx := mem_disk.mpr x.2.le
  change U.gradient (transfer O U hθ s) x (stereoOblique θ x) -
    Real.cot θ * U.function (transfer O U hθ s) x = _
  rw [U.grad_eq (radius_pos (of_acute hθ)) (by decide) he hu.c3.c2 hx,he hx]
  rfl

variable (ha : 0 < a) (hb : ∀ s ∈ closure (O.domain C c δ),
  ∀ x ∈ disk n (Real.tan θ), a < N.function (F.multiplier.D.S s) x)
include ha hb

theorem transfer_interior (V : HolderModel n (radius θ) α 2 ℝ)
    (hs : s ∈ closure (O.domain C c δ)) (hu : C4 (radius θ) u)
    (he : EqOn (U.function (transfer O U hθ s)) u (disk n (radius θ))) :
    EqOn (V.function (stereoPull N V hθ O.range.low O.range.high.le
      (F.multiplier.op s (O.S s)))) (jet k a u) (disk n (radius θ)) := by
  intro z hz
  have hx := inverseChangeChart_region hθ hz
  have hd : Positive _ (N.function (F.multiplier.D.S s)) :=
    fun x hx => ha.trans (hb s hs x hx)
  have he' := transfer_eq hθ he
  have h₁ := interior_value O hθ hu.c3.c2 he' hz
  have h₂ := interior_value F.multiplier.D hθ hu.c3.c2 he' hz
  change _ = (n.choose k:ℝ) * (jetInterior n u z *
    Symbol.reciprocal a (jetInterior (n-k) u z))
  rw [stereoPull_apply N V hθ O.range.low O.range.high.le _ hz,
    F.multiplier.value _ hd _ _ hx]
  unfold jetInterior
  rw [← h₁,← h₂,Symbol.reciprocal_eq ha (hb s hs _ hx)]
  ring

variable (hD : IsJ D) (hQ : Frozen O F.multiplier.D hθ C c δ t Q)
include hD hQ

theorem principal_first (hs : s ∈ closure (O.domain C c δ)) (hu : C4 (radius θ) u)
    (he : EqOn (U.function (transfer O U hθ s)) u (disk n (radius θ))) :
    EqOn (G.function (principal O F hθ D Q s).1)
      (S₁ (jet k a u) - P₁ (Symbol.A k O F.multiplier.D s) t u) (disk n (radius θ)) := by
  intro z hz
  let y := stereoPull N V hθ O.range.low O.range.high.le (F.multiplier.op s (O.S s))
  let h := stereoTrace H W hθ O.range.low O.range.high.le (F.start.boundary s)
  let τ := transfer O U hθ s
  change G.function ((D (y,h)).1 - (Q s τ).1) z = _
  rw [← G.atPoint_apply ⟨z,hz⟩,map_sub,G.atPoint_apply,G.atPoint_apply]
  exact congrArg₂ (· - ·)
    (hD.first y h _ (jet_c2 ha hθ hu k) (transfer_interior O F hθ ha hb V hs hu he) hz)
    ((hQ.formula s hs).first τ u hu he hz)

theorem principal_edge (hs : s ∈ closure (O.domain C c δ)) (hu : C4 (radius θ) u)
    (he : EqOn (U.function (transfer O U hθ s)) u (disk n (radius θ))) (x : Rim n (radius θ)) :
    edge (principal O F hθ D Q s) x =
      (S₂ (radius θ) (jet k a u) x - P₂ (radius θ) (Symbol.A k O F.multiplier.D s) u x,
       T (radius θ) (boundaryExpr θ u) x - P₃ (radius θ) (stereoOblique θ) t u x) := by
  let y := stereoPull N V hθ O.range.low O.range.high.le (F.multiplier.op s (O.S s))
  let h := stereoTrace H W hθ O.range.low O.range.high.le (F.start.boundary s)
  let τ := transfer O U hθ s
  have hh : edge (D (y,h)) x =
      (S₂ (radius θ) (jet k a u) x,T (radius θ) (boundaryExpr θ u) x) :=
    Prod.ext (hD.second y h _ (jet_c2 ha hθ hu k) (transfer_interior O F hθ ha hb V hs hu he) x)
      (hD.third y h _ (boundaryExpr_c2 hu) (transfer_boundary O F hθ W hu he) x)
  have hv : edge (principal O F hθ D Q s) x = edge (D (y,h)) x - edge (Q s τ) x := by
    change edge (D (y,h) - Q s τ) x = _
    simp [CapillaryLp.DiskSpace.LLN.edge]
  rw [hv,hh,(hQ.formula s hs).boundary τ u hu he x]
  rfl

end CapillaryCurvature.Continuation.Quotient
