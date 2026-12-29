import CapillaryCurvature.RegularityElliptic

/-! # Hölder regularity of the two matrix coefficients -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace Set Filter Topology Matrix
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Regularity

variable {n m k : ℕ} {R p : ℝ} {α : ℝ≥0} {u v φ : E n → ℝ}
    {x : E n} {V : E n → E n} {A : E n → DualMat n}

open CapillaryCurvature.Interior

private theorem principal_apply (hk : k ≤ n) (H P Y : Mat n) :
    principalMD k (H,P) Y = k * slot k H P Y :=
  D_md_left hk _ _ _

theorem symbol_eq (k : ℕ) (p : ℝ) (φ u : E n → ℝ) :
    symbol k p φ u = fun x =>
      principalMD n (Hess u x,Hess w x) -
        (rhs p φ u x * n.choose k) • principalMD (n-k) (Hess u x,Hess w x) := by
  funext x
  apply ContinuousLinearMap.ext
  intro Y
  change Interior.A k _ _ _ Y = principalMD n (Hess u x,Hess w x) Y -
    (rhs p φ u x * n.choose k) * principalMD (n-k) (Hess u x,Hess w x) Y
  rw [A_apply,principal_apply le_rfl,principal_apply (Nat.sub_le n k)]
  ring

theorem background_eq (hk : k ≤ n) (p : ℝ) (φ u : E n → ℝ) :
    background k p φ u = fun x =>
      (rhs p φ u x * n.choose k) • principalMD k (Hess w x,Hess u x) := by
  funext x
  apply ContinuousLinearMap.ext
  intro Y
  change Interior.B k _ _ _ Y =
    (rhs p φ u x * n.choose k) * principalMD k (Hess w x,Hess u x) Y
  rw [B_apply,principal_apply hk]
  ring

private theorem field_difference {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F G : X → Y} {a : E n → ℝ} {g : E n → X}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hg : DifferentiableAt ℝ g x)
    (ha : DifferentiableAt ℝ a x) :
    DifferentiableAt ℝ (fun y => F (g y) - a y • G (g y)) x :=
  (((hF.differentiable (by simp)) _).comp x hg).sub
    (ha.smul (((hG.differentiable (by simp)) _).comp x hg))

theorem symbol_diff (hu : C3 R u) (hp : Positive R u) (hf : Smooth R φ)
    (k : ℕ) (p : ℝ) (hx : x ∈ disk n R) :
    DifferentiableAt ℝ (symbol k p φ u) x := by
  have hh := (cd3_Hess (hu _ hx)).differentiableAt (by simp)
  have hw := (cd3_Hess (w_cd3 x)).differentiableAt (by simp)
  have hq := rhs_diff p (hu.c2 _ hx) (support_pos hp _ hx) ((hf _ hx).differentiableAt (by simp))
  rw [symbol_eq]
  exact field_difference (principalMD_cd n n) (principalMD_cd (n-k) n) (hh.prodMk hw)
    (hq.mul_const (n.choose k:ℝ))

theorem regular_Hess (hr : RangeCondition R α) (hc : C2 R u)
    (hu : Regular R α (m+2) u) : Regular R α m (Hess u) :=
  ((hu.hess hr.pos hc).linear (matOf n)).congr (fun _ _ => matOf_Hess u _)

theorem regular_rhs (hr : RangeCondition R α) (hu : Regular R α m u)
    (hp : Positive R u) (hf : Smooth R φ) (p : ℝ) : Regular R α m (rhs p φ u) := by
  have hw : Smooth R (w (n:=n)) := fun _ _ => w_smooth.contDiffAt
  have hh : Regular R α m (support u) :=
    hu.div (regular_smooth hr.high.le hw m) hr.low (fun _ _ => (w_pos _).ne')
  have hp' := hh.post hr.low (P:=fun t => t^(p-1))
    (fun x hx => contDiffAt_id.rpow_const_of_ne (support_pos hp x hx).ne')
  exact hp'.mul (regular_smooth hr.high.le hf m) hr.low

theorem coefficients (hr : RangeCondition R α) (hk : k ≤ n) (hc : C2 R u)
    (hu : Regular R α (m+2) u) (hp : Positive R u) (hf : Smooth R φ) (p : ℝ) :
    Regular R α m (symbol k p φ u) ∧ Regular R α m (background k p φ u) ∧
      Regular R α m (denominator k u) := by
  have hw : Smooth R (w (n:=n)) := fun _ _ => w_smooth.contDiffAt
  have hm := regular_smooth hr.high.le hw.hessian m
  have hh := regular_Hess hr hc hu
  have hq := regular_rhs hr hu.down.down hp hf p
  have hn := regular_smooth (n:=n) (R:=R) (f:=fun _ => (n.choose k:ℝ)) hr.high.le
    (fun _ _ => contDiffAt_const) m
  have ht := hq.mul hn hr.low
  rw [symbol_eq,background_eq hk]
  refine ⟨((hh.prod hm).map hr.low (principalMD_cd n n)).sub
    (ht.smul ((hh.prod hm).map hr.low (principalMD_cd (n-k) n)) hr.low),
    ht.smul ((hm.prod hh).map hr.low (principalMD_cd k n)) hr.low,?_⟩
  have ha := (hh.prod hm).post hr.low (P:=fun y => md (n-k) y.1 y.2)
    (fun _ _ => md_cd contDiffAt_fst contDiffAt_snd _)
  exact hn.mul ha hr.low

end CapillaryCurvature.Regularity
