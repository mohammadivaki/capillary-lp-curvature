import CapillaryCurvature.SymbolDefs
import CapillaryCurvature.SymbolCutoff
import CapillaryCurvature.Family
import CapillaryLp.LLNCompact
set_option maxSynthPendingDepth 10

/-! # The quotient on stereographic jets and the fourth-order cancellation -/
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

open CapillaryLp.DiskSpace.LLN.Interior

def op (k : ℕ) (a : ℝ) (x : FirstJet n × Bil n) : ℝ :=
  n.choose k * (equation n x * Symbol.reciprocal a (equation (n-k) x))

theorem op_smooth (n k : ℕ) (ha : 0 < a) : ContDiff ℝ ∞ (op (n:=n) k a) :=
  contDiff_const.mul ((equation_smooth n n).mul
    ((Symbol.reciprocal_smooth ha).comp (equation_smooth n (n-k))))

def jet (k : ℕ) (a : ℝ) (u : E n → ℝ) :=
  op k a ∘ pair (first u) (D2 u)

theorem jet_c2 (ha : 0 < a) (hθ : Acute θ) (hu : C4 (radius θ) u) (k : ℕ) :
    C2 (radius θ) (jet k a u) := by
  intro z hz
  have hw := (first_c2 hθ hu hz).prodMk (cd4_D2 (hu _ hz))
  exact ((op_smooth n k ha).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp z hw

private theorem along {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {x : X} (hf : DifferentiableAt ℝ f x) (v : X) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
  hf.hasFDerivAt.hasLineDerivAt v

theorem op_derivative (k : ℕ) {x : FirstJet n × Bil n} (ha : 0 < a)
    (hx : a < equation (n-k) x) (v : FirstJet n × Bil n) :
    fderiv ℝ (op k a) x v =
      (n.choose k:ℝ) * (1 / equation (n-k) x * fderiv ℝ (equation n) x v -
      equation n x / equation (n-k) x ^ 2 * fderiv ℝ (equation (n-k)) x v) := by
  have he : op k a =ᶠ[𝓝 x] fun y => (n.choose k:ℝ) * (equation n y / equation (n-k) y) := by
    filter_upwards [((equation_smooth n (n-k)).continuous.continuousAt.eventually
      (lt_mem_nhds hx))] with y hy
    rw [op,Symbol.reciprocal_eq ha hy,div_eq_mul_inv]
  have h₁ := (equation_smooth n n).differentiable (by simp) x
  have h₂ := (equation_smooth n (n-k)).differentiable (by simp) x
  have h0 := (ha.trans hx).ne'
  have hdiv : DifferentiableAt ℝ (fun y => equation n y / equation (n-k) y) x := by
    simp only [div_eq_mul_inv]
    exact h₁.mul (h₂.inv h0)
  have hl := along (hdiv.const_mul (n.choose k : ℝ)) v
  have hd := hl.unique (((along h₁ v).div (along h₂ v)
    (by simpa using h0)).const_mul (n.choose k : ℝ))
  simp only [zero_smul,add_zero] at hd
  rw [he.fderiv_eq,hd]
  field_simp

theorem op_vertical (O : Operators M N n) (B : Operators M N (n-k))
    (hθ : Acute θ) (ha : 0 < a) {s : M.Even}
    (hu : C2 (radius θ) u)
    (he : EqOn (M.function s) (u ∘ changeChart) (disk n (Real.tan θ)))
    (hb : ∀ x ∈ disk n (Real.tan θ), a < N.function (B.S s) x)
    (hz : z ∈ disk n (radius θ)) (Y : Bil n) :
    CapillaryLp.DiskSpace.LLN.Interior.vertical (op k a) (pair (first u) (D2 u) z) Y = Symbol.A k O B s z (matOf n Y) := by
  let x := pair (first u) (D2 u) z
  have eval {j : ℕ} (T : Operators M N j) :
      N.function (T.S s) (inverseChangeChart z) = equation j x :=
    interior_value T hθ hu he hz
  have hx := (hb _ (inverseChangeChart_region hθ hz)).trans_eq (eval B)
  rw [CapillaryLp.DiskSpace.LLN.Interior.vertical,ContinuousLinearMap.comp_apply,op_derivative k ha hx]
  have aux {j : ℕ} (T : Operators M N j) :
      fderiv ℝ (equation j) x ((ContinuousLinearMap.inr ℝ (FirstJet n) (Bil n)) Y) =
        CapillaryLp.DiskSpace.LLN.A T s z (matOf n Y) := equation_vertical T hθ hu he hz Y
  rw [aux O,aux B,Symbol.A,eval O,eval B]
  simp [Symbol.ratioSymbol]

variable {f : ι → E n → ℝ} {S : ι → M.Even}
theorem S₁_remainder_regular (O : Operators M N n) (B : Operators M N (n-k))
    (hθ : Acute θ) (ha : 0 < a)
    (hb : ∀ i, ∀ x ∈ disk n (Real.tan θ), a < N.function (B.S (S i)) x)
    (hu : ∀ i, C4 (radius θ) (f i))
    (he : ∀ i, EqOn (M.function (S i)) (f i ∘ changeChart) (disk n (Real.tan θ)))
    (H : UniformRegular (radius θ) α 4 f) (d : ℝ) :
    UniformRegular (radius θ) 1 0 (fun i z =>
      S₁ (jet k a (f i)) z - P₁ (Symbol.A k O B (S i)) d (f i) z) := by
  have hf := first_regular hθ O.range.low O.range.high.le hu H
  have hg := second_regular hθ hu H
  have ht := shifted_trace_regular (radius_pos (of_acute hθ)) (op_smooth n k ha) hf hg
    (fun i _ hz => first_c2 hθ (hu i) hz) (fun i _ hz => cd4_D2 (hu i _ hz)) d
  refine ht.congr ?_
  intro i z hz
  dsimp only
  rw [P₁_fourth (hu i _ hz),jet]
  simp only [op_vertical O B hθ ha (hu i).c3.c2 (he i) (hb i) hz,matOf_Hess]

theorem S₂_remainder_regular (O : Operators M N n) (B : Operators M N (n-k))
    (hθ : Acute θ) (ha : 0 < a)
    (hb : ∀ i, ∀ x ∈ disk n (Real.tan θ), a < N.function (B.S (S i)) x)
    (hu : ∀ i, C4 (radius θ) (f i))
    (he : ∀ i, EqOn (M.function (S i)) (f i ∘ changeChart) (disk n (Real.tan θ)))
    (H : UniformRegular (radius θ) α 4 f) :
    UniformRegular (radius θ) 1 1 (fun i z =>
      S₂ (radius θ) (jet k a (f i)) z - P₂ (radius θ) (Symbol.A k O B (S i)) (f i) z) := by
  have hf := first_regular hθ O.range.low O.range.high.le hu H
  have hg := second_regular hθ hu H
  have ht := normal_regular (radius_pos (of_acute hθ)) (op_smooth n k ha) hf hg
    (fun i _ hz => first_c2 hθ (hu i) hz) (fun i _ hz => cd4_D2 (hu i _ hz))
  refine ht.congr ?_
  intro i z hz
  dsimp only
  rw [P₂,jet,op_vertical O B hθ ha (hu i).c3.c2 (he i) (hb i) hz]

end CapillaryCurvature.Continuation.Quotient
