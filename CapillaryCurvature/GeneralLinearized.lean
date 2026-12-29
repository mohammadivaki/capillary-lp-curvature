import CapillaryCurvature.GeneralReflection

/-! # Linearization of the homogeneous curvature equation -/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate Matrix Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature

variable {n : ℕ} {R k p : ℝ} {u φ : E n → ℝ} {x : E n}
    {F : CurvatureFunction n k}

/-- General equation in Lemma 3.1. The affine lift u represents s = u/w.
The cap conditions impose strict convexity and the capillary boundary condition. -/
structure GeneralSolution (R p : ℝ) (F : CurvatureFunction n k) (φ u : E n → ℝ) : Prop where
  cap : Cap R u
  pos : Positive R u
  eqn : ∀ x ∈ disk n R, F.eval (Hess u x,Hess w x) = rhs p φ u x

open Interior Interior.Ortho

namespace CurvatureFunction

variable {V : Fin n → E n} {d : Fin n → ℝ} (F : CurvatureFunction n k)

def weight (u : E n → ℝ) (x a : E n) :=
  F.left (Hess u x) (Hess w x) (outer (dual x a) (dual x a)) * w x

theorem contract_euler (hh : (Hess u x).PosDef) (hu : ContDiffAt ℝ 2 u x)
    (ho : Ortho x V) (hp : ∀ i, 0 < d i)
    (hr : ∀ i, act (Hess u x) (V i) = d i • act (Hess w x) (V i)) :
    (∑ i, F.weight u x (V i) * tau (support u) x (V i) (V i)) =
      k * F.eval (Hess u x,Hess w x) := by
  have hc (i : Fin n) : metric x (V i) (V i) = 1 := by rw [ho i i, ite_eq_left rfl]
  rw [← F.euler hh (Hess_w_pos x), ho.diagonal_sum hh.isHermitian _
    (fun i _ hb ↦ F.dual_cross hh (hc i) (hr i) (hp i) hb)]
  simp only [weight, tau_support hu, form_Hess hu, mul_assoc,
    mul_div_cancel₀ _ (w_pos x).ne']

theorem contract_derivative (hh : (Hess u x).PosDef) (hu : ContDiffAt ℝ 3 u x)
    (ho : Ortho x V) (hp : ∀ i, 0 < d i)
    (hr : ∀ i, act (Hess u x) (V i) = d i • act (Hess w x) (V i)) (v : E n) :
    (∑ i, F.weight u x (V i) * covTau (support u) x v (V i) (V i)) =
      F.left (Hess u x) (Hess w x) (fderiv ℝ (Hess u) x v) +
      F.right (Hess u x) (Hess w x) (fderiv ℝ (Hess w) x v) := by
  have hc (i : Fin n) : metric x (V i) (V i) = 1 := by rw [ho i i, ite_eq_left rfl]
  have ha (i : Fin n) (b : E n) (hb : ⟪b,V i⟫ = 0) :=
    F.dual_cross hh (hc i) (hr i) (hp i) hb
  have hb (i : Fin n) (b : E n) (hz : ⟪b,V i⟫ = 0) :
      F.right (Hess u x) (Hess w x) (symOuter (dual x (V i)) b) = 0 := by
    rw [F.dual_link hh (hr i), ha i b hz, mul_zero, neg_zero]
  rw [ho.diagonal_sum (D_Hess_symm hu v) _ ha,
    ho.diagonal_sum (D_Hess_symm (w_cd3 x) v) _ hb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := F.dual_link hh (hr i) (dual x (V i))
  rw [symOuter, map_add, map_add] at h
  rw [weight, mul_assoc, covariant_D hu (hr i)]
  linear_combination -(form (fderiv ℝ (Hess w) x v) (V i) (V i) / 2) * h

end CurvatureFunction

theorem GeneralSolution.derivative (h : GeneralSolution R p F φ u) (hx : ‖x‖ < R)
    (hu : ContDiffAt ℝ 3 u x) (hf : DifferentiableAt ℝ φ x) (v : E n) :
    F.left (Hess u x) (Hess w x) (fderiv ℝ (Hess u) x v) +
      F.right (Hess u x) (Hess w x) (fderiv ℝ (Hess w) x v) =
    fderiv ℝ (rhs p φ u) x v := by
  have hm := mem_disk.mpr hx.le
  have hh := h.cap.Hess_posDef hm
  have hd := F.chain hh (Hess_w_pos x)
    (fderiv_line ((cd3_Hess hu).differentiableAt one_ne_zero) v)
    (fderiv_line ((cd3_Hess (w_cd3 x)).differentiableAt one_ne_zero) v) (by simp) (by simp)
  have he := rhs_diff p (cd3_to2 hu) (support_pos h.pos _ hm) hf
  apply hd.unique ((fderiv_line he v).congr_of_eventuallyEq _)
  have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (line_deriv x v 0).continuousAt.tendsto
  filter_upwards [ht.norm.eventually (gt_mem_nhds hx)] with t hs
  exact h.eqn _ (mem_disk.mpr hs.le)

theorem GeneralSolution.linearized (h : GeneralSolution R p F φ u)
    (hu : Smooth R u) (hf : Smooth R φ) : Linearized R k p φ u := by
  intro x hx
  have hm := mem_disk.mpr hx.le
  have hh := h.cap.Hess_posDef hm
  obtain ⟨V,d,ho,hpos,hr⟩ := principal_frame hh
  have hc : ContDiffAt ℝ 3 u x := (hu x hm).of_le (by simp)
  refine ⟨V,fun i ↦ F.weight u x (V i),ho,?_,?_,?_⟩
  · intro i
    exact mul_nonneg (F.left_nonneg hh (Hess_w_pos x) _) (w_pos x).le
  · rw [F.contract_euler hh (cd3_to2 hc) ho hpos hr, h.eqn _ hm]
  · intro v
    exact (F.contract_derivative hh hc ho hpos hr v).trans
      (h.derivative hx hc ((hf _ hm).differentiableAt (by simp)) v)

end CapillaryCurvature
