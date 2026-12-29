import CapillaryCurvature.ModelData
import CapillaryLp.PowerEquation
import CapillaryLp.TraceMetric

/-! # The derivative at the model cap

The unknown on the Hölder space is the spherical support s.
The corresponding affine support is lift s. -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace CapillaryLp.TraceEstimate Set
open scoped NNReal ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Start

variable {n k : ℕ} {R p : ℝ} {φ u v : E n → ℝ} {x : E n}

def residual (k : ℕ) (p : ℝ) (φ s : E n → ℝ) (x : E n) :=
  sigma n (CapillaryLp.lift s) x -
    sigma (n-k) (CapillaryLp.lift s) x * (s x ^ (p-1) * φ x)

theorem residual_zero_iff (hk : k ≤ n) (hu : (Hess u x).PosDef) :
    residual k p φ (support u) x = 0 ↔
      φ x * support u x ^ (p-1) * curvature k u x = 1 := by
  rw [equation_iff hk hu,residual,lift_support,sub_eq_zero,sigma,sigma,
    Nat.choose_self,Nat.cast_one,one_mul,Nat.choose_symm hk,div_mul_eq_mul_div,
    div_left_inj₀ (Hess_w_pos x).det_pos.ne',rhs]
  unfold area mixedHess
  ring_nf

theorem sigma_trace (hn : 1 ≤ n) (hk : k ≤ n) (R : ℝ) (v : E n → ℝ) (x : E n) :
    linearOp (sigmaOperator k (model R)) v x =
      (n.choose k : ℝ) * ((k:ℝ) / n) * sigma 1 v x := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : slot k (Hess w x) (Hess w x) (Hess v x) =
      slot 1 (Hess w x) (Hess w x) (Hess v x) := by
    rw [slot_apply hn,slot_apply hn,copies_self,copies_self]
  rw [linearOp,sigmaOperator_apply hk,Hess_model,hs,slot_one hn,sigmaFactor,
    ← tr_Hess hn,tr_eq hn,det_Hess_w,div_inv_eq_mul]
  field_simp

def variation (k : ℕ) (R p : ℝ) (v : E n → ℝ) (x : E n) :=
  (k:ℝ) / n * sigma 1 (CapillaryLp.lift v) x - (p-1) * v x / ell R x

theorem variation_shifted (hR : 0 < R) (hn : 1 ≤ n) (hk : k ≤ n)
    (p : ℝ) (v : E n → ℝ) (x : E n) :
    shiftedSigma k (p-1) (model R) (CapillaryLp.lift v) x =
      (n.choose k:ℝ) * variation k R p v x := by
  have hw := w_pos x
  have hm := model_pos hR x
  rw [shiftedSigma,sigma_trace hn hk,sigma_model,variation,ell,support]
  unfold CapillaryLp.lift
  field_simp

theorem model_deriv (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (p : ℝ) (hv : ContDiffAt ℝ 2 v x) :
    HasDerivAt (fun t : ℝ => residual k p (modelData k R p) (ell R + t • v) x)
      (variation k R p v x) 0 := by
  have hn : 1 ≤ n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have he := ell_pos hR x
  have hf := (affine_deriv (ell R x) (v x)).rpow_const (p:=p-1)
    (Or.inl (by simpa using he.ne'))
  have ha := spherical_variation (Nat.le_refl n) (ell_cd2 R x) hv
  have hb := spherical_variation (Nat.sub_le n k) (ell_cd2 R x) hv
  refine (ha.sub (hb.mul (hf.mul_const (modelData k R p x)))).congr_deriv ?_
  have hl : CapillaryLp.lift (ell (n:=n) R) = model R := lift_support _
  simp only [zero_smul,add_zero,hl,sigma_model,Nat.choose_symm hkn.le,Real.rpow_sub_one he.ne',
    sigma_trace hn (le_refl n),sigma_trace hn (Nat.sub_le n k),Nat.choose_self,Nat.cast_one,
    Nat.cast_sub hkn.le,variation,modelData]
  have hp := Real.rpow_pos_of_pos he (p-1)
  field_simp
  ring

end CapillaryCurvature.Start
