import CapillaryCurvature.RegularityLinear

/-! # Differentiating a linear Robin equation

We use the commutator identity from CapillaryLp.ClosedCommutator at
arbitrary finite order. Each tangential derivative again satisfies the
homogeneous Robin condition. -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace Set Filter Topology Matrix
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Regularity

variable {n m k : ℕ} {R p : ℝ} {α : ℝ≥0} {u v φ : E n → ℝ}
    {x : E n} {V : E n → E n} {A : E n → DualMat n}

theorem comm (hr : RangeCondition R α) (hV : Smooth R V)
    (hu : ∀ x ∈ disk n R, ContDiffAt ℝ 3 u x) (hf : Regular R α (m+2) u) :
    Regular R α m (fun x => D2 (fun y => fderiv ℝ u y (V y)) x - D3 u x (V x)) := by
  have hc : C2 R u := fun _ hx => cd3_to2 (hu _ hx)
  have hg := (hf.grad hr.pos hc).down
  have hh := hf.hess hr.pos hc
  apply Regular.clm hr.high.le
  intro a
  apply Regular.clm hr.high.le
  intro b
  have ha := regular_smooth hr.high.le (smooth_d hV) m
  have hb := regular_smooth hr.high.le (smooth_d (smooth_d hV)) m
  refine ((((hh.eval a).ap (ha.eval b) hr.low).add ((hh.eval b).ap (ha.eval a) hr.low)).add
    (hg.ap ((hb.eval a).eval b) hr.low)).congr ?_
  intro x hx
  change _ = D2 (fun y => fderiv ℝ u y (V y)) x a b - D3 u x (V x) a b
  rw [D2_field (hu _ hx) ((hV _ hx).of_le (by simp)),add_sub_cancel_left]

private theorem differentiate (hr : RangeCondition R α) (hs : Regular R α (m+1) A)
    (hd : ∀ x ∈ disk n R, DifferentiableAt ℝ A x) (hV : Smooth R V)
    (hu : ∀ x ∈ disk n R, ContDiffAt ℝ 3 u x) (hf : Regular R α (m+2) u)
    (hg : Regular R α (m+1) (linearOp A u)) :
    Regular R α m (linearOp A (fun x => fderiv ℝ u x (V x))) := by
  have hc : C2 R u := fun _ hx => cd3_to2 (hu _ hx)
  have hh (x) (hx : x ∈ disk n R) := (cd3_Hess (hu x hx)).differentiableAt (by simp)
  have h₁ := (hg.diff hr.pos (fun x hx => (hd x hx).clm_apply (hh x hx))).ap
    (regular_smooth hr.high.le hV m) hr.low
  have h₂ := Regular.ap (X:=Mat n) (Y:=ℝ) ((hs.diff hr.pos hd).ap (regular_smooth hr.high.le hV m) hr.low)
    (((hf.hess hr.pos hc).linear (matOf n)).congr (f':=Hess u) (fun _ _ => matOf_Hess u _)) hr.low
  have h₃ := Regular.ap (X:=Mat n) (Y:=ℝ) hs.down
    ((comm hr hV hu hf).linear (matOf n)) hr.low
  refine ((h₁.sub h₂).add h₃).congr ?_
  intro x hx
  simp only [linearOp]
  have he : fderiv ℝ (linearOp A u) x (V x) =
      A x (matOf n (D3 u x (V x))) + (fderiv ℝ A x (V x)) (Hess u x) := by
    refine (congrArg (fun L : E n →L[ℝ] ℝ => L (V x)) (fderiv_clm_apply (hd x hx) (hh x hx))).trans ?_
    exact congrArg (fun M => A x M + (fderiv ℝ A x (V x)) (Hess u x)) (D_Hess (hu _ hx) (V x))
  rw [he]
  have aux (L : DualMat n) (Z : Bil n) (w : E n → ℝ) (r : ℝ) :
      L (matOf n Z) + r - r + L (matOf n (D2 w x - Z)) = L (Hess w x) := by
    erw [map_sub L]
    change L (matOf n Z) + r - r + (L (Hess w x) - L (matOf n Z)) = _
    ring
  exact aux (A x) (D3 u x (V x)) _ (fderiv ℝ A x (V x) (Hess u x))

/-- Gain one derivative for a homogeneous Robin problem with a finite-order
principal part and a right hand side of the same regularity. -/
theorem linear_gain (hr : RangeCondition R α) (hn : 0 < n) (ha : PrincipalPart R α A)
    (hs : Regular R α (m+1) A) (hd : ∀ x ∈ disk n R, DifferentiableAt ℝ A x)
    (hu : C2 R u) (hb : Robin R u) (hf : Regular R α (m+2) u)
    (hg : Regular R α (m+1) (linearOp A u)) : Regular R α (m+3) u := by
  induction m generalizing u with
  | zero =>
    exact recover hr ha hs hu hf (first_direction hr hn ha hs hu hb hf hg) hg
  | succ m ih =>
    obtain ⟨v,hv,he,hv'⟩ := hf.extension hr.pos hr.low
    have hv₃ : ∀ x ∈ disk n R, ContDiffAt ℝ 3 v x :=
      fun x _ => hv.contDiffAt.of_le (by exact_mod_cast (show 3 ≤ m+1+2 by omega))
    have hv₂ : C2 R v := fun _ hx => cd3_to2 (hv₃ _ hx)
    have hgv : Regular R α (m+1+1) (linearOp A v) :=
      hg.congr fun _ hx => congrArg (A _) (disk_Hess_eq hr.pos hu hv₂ he.symm hx)
    have hrv : Robin R v := by
      intro x hx
      have hm := mem_disk.mpr hx.le
      rw [disk_deriv_eq hr.pos hm (hv₂.diff hm) (hu.diff hm) he,he hm,hb x hx]
    refine Regular.congr (f:=v) (recover hr ha hs hv₂ hv' ?_ hgv) he
    intro a
    have ht := dir_tangent R a
    have hfa := (hv'.grad hr.pos hv₂).ap (regular_smooth hr.high.le ht.reg (m+2)) hr.low
    refine ih hs.down ?_ (ht.robin hr.pos hv₂ hrv) hfa (differentiate hr hs hd ht.reg hv₃ hv' hgv)
    intro x hx
    exact ((hv₃ x hx).fderiv_right (m:=2) (by norm_num)).clm_apply ((ht.reg _ hx).of_le (by simp))

end CapillaryCurvature.Regularity
