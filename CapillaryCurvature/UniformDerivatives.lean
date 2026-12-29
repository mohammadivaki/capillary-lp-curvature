import CapillaryCurvature.UniformFamily
import CapillaryLp.AllOrders

/-! # Higher derivatives along the curvature path

We apply the tangential and normal inductions of CapillaryLp.HighTangential
and CapillaryLp.NormalRecovery to the differentiated quotient equation.
-/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace Set Matrix
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Estimates

variable {ι : Type} {n k m : ℕ} {R p a b δ B : ℝ} {α : ℝ≥0}
    {U Φ : ι → E n → ℝ} {T : ι → ℝ} {φ : E n → ℝ} {V : E n → E n} {d : Orders n}

namespace Family

variable (h : Family R α k p Φ U)
include h

theorem linear (hV : Smooth R V) (hh : Bounded R α d (fun i => D2 (U i)))
    (hu : Bounded R α d U)
    (hs : Bounded R α d (fieldD V (fun i => rhs p (Φ i) (U i)))) :
    Bounded R α d (linearHess (operator k p Φ U) V U) := by
  obtain ⟨ha,hb,hd⟩ := h.coefficients hh hu
  have hw : Smooth R (w (n:=n)) := fun _ _ => w_smooth.contDiffAt
  have he := invariant (ι:=ι) h.range (f:=fun y => fderiv ℝ (Hess w) y (V y))
    (fun _ hx => (smooth_d hw.hessian _ hx).clm_apply (hV _ hx)) d
  refine ((hd.mul hs).add (Bounded.ap (X:=Mat n) (Y:=ℝ) hb he)).congr
    (linearHess_smooth ha.smooth hV h.smooth) ?_
  intro i x hx
  have hc : ContDiffAt ℝ 3 (U i) x := (h.smooth i x hx).of_le (by simp)
  have heq := Interior.equation_D h.range.pos h.high.le (h.solves i) hx hc
    ((h.datum i _ hx).differentiableAt (by simp)) (V x)
  rw [D_Hess hc] at heq
  exact (sub_eq_iff_eq_add.mp heq).symm

theorem tangential (m : ℕ) :
    Bounded R α (tang n R m) (fun i => D2 (U i)) := by
  induction m with
  | zero => exact ⟨h.range,fun i => smooth_d (smooth_d (h.smooth i)),h.hess⟩
  | succ m ih =>
    have hg := (tangential_up (fun i => smooth_d (h.smooth i)) h.grad ih).lower
    have hu := tangential_up h.smooth h.value hg
    have ht := h.right _ hu
    have ha := (h.coefficients ih hu.lower).1
    refine ⟨ih,fun V _ hV => ?_⟩
    have hl := h.linear hV.reg ih hu.lower (ht.tangent hV)
    have hs := trace_linearHess hV.reg h.smooth ha hg ih hl
    have hv := (hu.tangent hV).uniform
    have hd := (field_first hV.reg h.smooth hg ih).uniform
    have hf := linear_tangential (Nat.zero_lt_of_lt h.high) h.common
      (field_smooth hV.reg h.smooth)
      (fun i => hV.robin h.range.pos (h.solves i).cap.reg (h.solves i).cap.robin) hv hd ha hs
    exact field_second hV.reg h.smooth hg ih hf

theorem ordinary (m : ℕ) :
    Bounded R α (orders n R m) (fun i => D2 (U i)) := by
  induction m with
  | zero => exact h.tangential
  | succ m ih =>
    have hg := (ordinary_up (fun i => smooth_d (h.smooth i)) h.grad ih).down
    have hu := ordinary_up h.smooth h.value hg
    have ht := h.right _ hu
    have ha := (h.coefficients ih hu.down).1
    refine upgrade ih (fun c => ?_)
    have hl := h.linear (V:=fun _ => c)
      (fun _ _ => contDiffAt_const) ih hu.down (ht.fixed c)
    exact h.common.recover ha (field_smooth (fun _ _ => contDiffAt_const) ih.smooth)
      (residue_bound h.smooth c ih) hl

theorem bound (m : ℕ) :
    Bounded R α (orders n R m) U := by
  have hg := (ordinary_up (fun i => smooth_d (h.smooth i)) h.grad (h.ordinary m)).down
  exact (ordinary_up h.smooth h.value hg).down


theorem support_bound (m : ℕ) :
    Uniform α (fun i => iteratedFDeriv ℝ m (support (U i))) (disk n R) := by
  have hw := invariant (ι:=ι) h.range (n:=n) (f:=fun x => (w x)⁻¹)
    (fun x _ => w_smooth.contDiffAt.inv (w_pos x).ne') (orders n R m)
  exact (Bounded.eq (H:=fun i => support (U i)) ((h.bound m).mul hw)
    (fun _ _ => (div_eq_mul_inv _ _).symm)).iterated

end Family

end CapillaryCurvature.Estimates
