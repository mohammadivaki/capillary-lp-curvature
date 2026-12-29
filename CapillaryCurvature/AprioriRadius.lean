import CapillaryCurvature.Equation
import CapillaryLp.TraceMetric

/-! # The least radius for the curvature quotient

If every principal radius is at most B, then replacing k−1 copies of the
model Hessian by the Hessian of the lift costs at most B^(k−1).
The trace of the shape operator now bounds every principal curvature. -/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature

variable {n k : ℕ} {R p l A B : ℝ} {u φ : E n → ℝ} {x : E n}

private theorem first_mixed_le {U W : Mat n} (hu : U.PosDef) (hw : W.PosDef)
    (hB : 0 < B) (hb : (B • W - U).PosSemidef) (hk : 1 ≤ k) (hkn : k ≤ n) :
    md 1 W U ≤ B^(k-1) * md k W U := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have he := slot_mono hw.posSemidef hu.posSemidef hb (k+1)
    rw [slot_right (by omega) hkn,map_smul,slot_left (by omega) hkn,smul_eq_mul] at he
    refine (ih (by omega)).trans ?_
    have h := mul_le_mul_of_nonneg_left he (pow_nonneg hB.le (k-1))
    rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hk] at h
    exact h

theorem Solution.curvature_trace (h : Solution R k p φ u) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hx : x ∈ disk n R) (hB : 0 < B) (hb : (B • Hess w x - Hess u x).PosSemidef)
    (hs : 0 < φ x) :
    ((n.choose k:ℝ) * (φ x * support u x ^ (p-1))) * tr (Hess u x) (Hess w x)
      ≤ (n:ℝ) * B^(k-1) := by
  have hh := h.cap.Hess_posDef hx
  have hi := first_mixed_le hh (Hess_w_pos x) hB hb hk hkn
  have he := h.eqn x hx
  rw [curvature,mixedHess,← mul_div_assoc,div_eq_iff hh.det_pos.ne',one_mul] at he
  rw [tr_eq (hk.trans hkn),← mul_div_assoc,div_le_iff₀ hh.det_pos,← he]
  have hp := support_pos h.pos _ hx
  have hf := mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ (n:ℝ) * (n.choose k:ℝ) * (φ x * support u x ^ (p-1)))
  linarith only [hf]

/-- A positive explicit lower bound for all radii. -/
theorem Solution.radius_lower (h : Solution R k p φ u) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hp : 1 ≤ p) (hx : x ∈ disk n R) (hl : 0 < l) (hφ : l ≤ φ x)
    (hA : 0 < A) (ha : A ≤ support u x) (hB : 0 < B)
    (hb : (B • Hess w x - Hess u x).PosSemidef) :
    (Hess u x - ((n.choose k:ℝ) * (l * A ^ (p-1)) / ((n:ℝ) * B^(k-1))) • Hess w x).PosSemidef := by
  have hn : 1 ≤ n := hk.trans hkn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hh := h.cap.Hess_posDef hx
  have hw := Hess_w_pos x
  have hφ' := hl.trans_le hφ
  have htr := h.curvature_trace hk hkn hx hB hb hφ'
  have ht : 0 ≤ tr (Hess u x) (Hess w x) := by
    rw [tr_eq hn]
    exact div_nonneg (mul_nonneg hn'.le (md_pos hw hh 1).le) hh.det_pos.le
  have hj := mul_le_mul_of_nonneg_left (mul_le_mul hφ
    (Real.rpow_le_rpow hA.le ha (sub_nonneg.mpr hp)) (Real.rpow_pos_of_pos hA _).le hφ'.le) hc.le
  have hq := (mul_le_mul_of_nonneg_right hj ht).trans htr
  refine psd_form (hh.isHermitian.sub ((hw.smul (by positivity :
    0 < (n.choose k:ℝ) * (l * A ^ (p-1)) / ((n:ℝ) * B^(k-1)))).isHermitian)) ?_
  intro a
  rw [form_sub,form_smul,sub_nonneg,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left (form_le_tr hn hh hw.posSemidef a)
    (by positivity : 0 ≤ (n.choose k:ℝ) * (l * A ^ (p-1)))
  rw [← mul_assoc _ (tr (Hess u x) (Hess w x))] at he
  exact he.trans ((mul_le_mul_of_nonneg_right hq (form_nn hh.posSemidef a)).trans_eq (mul_comm _ _))

end CapillaryCurvature
