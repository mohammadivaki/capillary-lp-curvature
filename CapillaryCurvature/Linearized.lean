import CapillaryCurvature.Derivative
import CapillaryCurvature.PrincipalFrame

/-! # The linearized equation in an orthonormal frame -/
noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature

variable {n k : ℕ} {u φ : E n → ℝ} {x : E n} {R p : ℝ}

/-- The two contraction identities of a k-homogeneous elliptic equation,
written using the derivative of the prescribed right hand side. -/
def Linearized (R k p : ℝ) (φ u : E n → ℝ) : Prop :=
  ∀ x, ‖x‖ < R → ∃ (V : Fin n → E n) (F : Fin n → ℝ),
    Interior.Ortho x V ∧ (∀ i, 0 ≤ F i) ∧
    (∑ i, F i * tau (support u) x (V i) (V i)) = k * rhs p φ u x ∧
    ∀ v, (∑ i, F i * covTau (support u) x v (V i) (V i)) = fderiv ℝ (rhs p φ u) x v

open Interior

private theorem scale_contraction (F G : Fin n → ℝ) (w d r : ℝ)
    (hd : 0 < d) (he : (∑ i, F i * (w * G i)) = d * r) :
    (∑ i, F i * w / d * G i) = r := by
  simp_rw [div_mul_eq_mul_div, mul_assoc]
  rw [← Finset.sum_div,he,mul_div_cancel_left₀ _ hd.ne']

theorem Solution.linearized (h : Solution R k p φ u) (hR : 0 < R) (hk : k < n)
    (hc : Smooth R u) (hf : Smooth R φ) (hp : Positive R φ) :
    Linearized R k p φ u := by
  intro x hx
  have hm := mem_disk.mpr hx.le
  have hh := h.cap.Hess_posDef hm
  obtain ⟨V,d,ho,hpos,hr⟩ := principal_frame hh
  have hq := h.quotient hk.le hm
  have hd := denominator_pos hk.le hh
  have hs : ContDiffAt ℝ 3 u x := (hc x hm).of_le (by simp)
  have ht : 0 ≤ rhs p φ u x * n.choose k :=
    mul_nonneg (mul_pos (Real.rpow_pos_of_pos (support_pos h.pos _ hm) _) (hp _ hm)).le
      (Nat.cast_nonneg _)
  let F (i : Fin n) := Interior.weight k (rhs p φ u x * n.choose k) (Hess u x) x (V i)
  refine ⟨V,fun i => F i * w x / denominator k u x,ho,?_,?_,?_⟩
  · intro i
    exact div_nonneg (mul_nonneg (weight_nonneg hk.le hh ht hq (hr i) (hpos i)) (w_pos x).le)
      hd.le
  · apply scale_contraction F (fun i => tau (support u) x (V i) (V i)) _ _ _ hd
    rw [show (∑ i, F i * (w x * tau (support u) x (V i) (V i))) = _ from
      contract_euler hk hh (cd3_to2 hs) ho hq hr]
    unfold denominator area mixedHess
    ring
  · intro v
    exact scale_contraction F (fun i => covTau (support u) x v (V i) (V i)) _ _ _ hd
      ((contract_derivative hk hh hs ho hq hr v).symm.trans
        (equation_D hR hk.le h hm hs ((hf _ hm).differentiableAt (by simp)) v))

end CapillaryCurvature
