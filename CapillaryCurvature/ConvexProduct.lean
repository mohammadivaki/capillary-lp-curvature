import CapillaryCurvature.ConvexDefs
import CapillaryLp.InverseExpansion

/-! # Tangent bound for sums of products of positive reciprocal factors -/

noncomputable section

open CapillaryLp Matrix Set Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.QuotientEK

variable {n k : ℕ} {X Y P Q : Mat n}

open Finset

/-- At the left endpoint the derivative is bounded by the secant slope. -/
def Supported (f : ℝ → ℝ) : Prop :=
  ∃ a : ℝ, HasDerivAt f a 0 ∧ a ≤ f 1 - f 0

def factor (d t : ℝ) := (1 + t * (d-1))⁻¹

theorem Supported.mul {f : ℝ → ℝ} (hf : Supported f) {r : ℝ} (hr : 0 ≤ r) :
    Supported (fun t ↦ f t * r) := by
  obtain ⟨a,ha,h⟩ := hf
  exact ⟨a*r,ha.mul_const _,by rw [← sub_mul]; exact mul_le_mul_of_nonneg_right h hr⟩

theorem Supported.sum {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ) (hf : ∀ i, Supported (f i)) :
    Supported (fun t ↦ ∑ i, f i t) := by
  unfold Supported at hf
  choose a ha hb using hf
  refine ⟨∑ i, a i,HasDerivAt.fun_sum fun i _ ↦ ha i,?_⟩
  rw [← Finset.sum_sub_distrib]
  exact sum_le_sum (fun i _ ↦ hb i)

theorem factor_deriv (d : ℝ) : HasDerivAt (factor d) (1-d) 0 := by
  have hh := (((hasDerivAt_id' (0:ℝ)).mul_const (d-1)).const_add 1).inv (by simp)
  simp only [one_mul,zero_mul,add_zero,one_pow,div_one,neg_sub] at hh
  exact hh

theorem product_deriv (s : Finset (Fin n)) (d : Fin n → ℝ) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, factor (d i) t) (∑ i ∈ s, (1-d i)) 0 := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0:ℝ) (1:ℝ)
  | @insert i s hi ih =>
    have hh := (factor_deriv (d i)).fun_mul ih
    have hz (r : ℝ) : factor r 0 = 1 := by simp [factor]
    simpa only [prod_insert hi,sum_insert hi,hz,prod_const_one,mul_one,one_mul] using hh

theorem Supported.product (s : Finset (Fin n)) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    Supported (fun t ↦ ∏ i ∈ s, factor (d i) t) := by
  refine ⟨_,product_deriv s d,?_⟩
  simp only [factor,zero_mul,add_zero,inv_one,prod_const_one,one_mul,add_sub_cancel]
  rw [le_sub_iff_add_le]
  apply (Real.add_one_le_exp _).trans
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
  intro i _
  rw [← neg_sub,Real.exp_neg]
  apply (inv_le_inv₀ (Real.exp_pos _) (hd i)).mpr
  exact (by linarith only [Real.add_one_le_exp (d i-1)])

end CapillaryCurvature.QuotientEK
