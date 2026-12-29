import CapillaryLp.TraceLaplacian

/-! # The trace of the logarithmic linearization -/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate Matrix
open scoped Matrix.Norms.Elementwise ContDiff

namespace CapillaryCurvature.Quotient

variable {n k j : ℕ} {H P : Mat n} {B : ℝ}

/-- The linearization of log(det H / md (n-k) H P). -/
def linear (k : ℕ) (H P Y : Mat n) :=
  n * slot n H P Y / H.det - ((n-k:ℕ):ℝ) * slot (n-k) H P Y / md (n-k) H P

private theorem next_ratio (hh : H.PosDef) (hp : P.PosDef) (hj : j < n) :
    md (j+1) P H / md j P H ≤ md 1 P H / H.det := by
  induction j with
  | zero => rw [md_zero]
  | succ j ih =>
    refine le_trans ?_ (ih (by omega))
    rw [div_le_div_iff₀ (md_pos hp hh _) (md_pos hp hh _)]
    have he := md_newton (Nat.succ_pos j) hj hp.posSemidef hh.posSemidef
    rw [Nat.succ_sub_one,sq,mul_comm (md j P H)] at he
    exact he

theorem linear_trace_lower (hk : 1 ≤ k) (hkn : k < n) (hh : H.PosDef) (hp : P.PosDef) :
    md 1 P H / H.det ≤ linear k H P P := by
  have hn := hk.trans hkn.le
  have h := next_ratio hh hp hkn
  have he := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (n-k))
  have h₀ := div_pos (md_pos hp hh 1) hh.det_pos
  have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  unfold linear
  rw [slot_right hn le_rfl,slot_right (by omega) (by omega),
    ← md_rev P H hn,← md_rev P H (by omega : k ≤ n),
    show n-k-1 = n-(k+1) by omega,← md_rev P H hkn]
  rw [Nat.cast_sub hkn.le,mul_div_assoc,mul_div_assoc]
  rw [Nat.cast_sub hkn.le] at he
  linarith only [he,le_mul_of_one_le_left h₀.le h₁]

theorem linear_trace (hk : 1 ≤ k) (hkn : k < n) (hh : H.PosDef) (hp : P.PosDef)
    (hB : 1 ≤ B) (h : H.det ≤ B * md (n-k) H P) :
    1 ≤ B * linear k H P P := by
  have hB' := zero_lt_one.trans_le hB
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (linear_trace_lower hk hkn hh hp) hB'.le)
  by_contra! hlt
  rw [← mul_div_assoc,div_lt_iff₀ hh.det_pos,one_mul] at hlt
  have h₀ : md 1 P H ≤ H.det :=
    (le_mul_of_one_le_left (md_pos hp hh _).le hB).trans hlt.le
  have hmono (j : ℕ) (hj : j < n) : md (j+1) P H ≤ md j P H :=
    (div_le_one (md_pos hp hh _)).mp ((next_ratio hh hp hj).trans ((div_le_one hh.det_pos).mpr h₀))
  have h₁ : md k P H ≤ md 1 P H := by
    clear h hlt
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (hmono _ (by omega)).trans (ih (by omega))
  rw [← md_rev P H hkn.le] at h
  exact hlt.not_ge (h.trans (mul_le_mul_of_nonneg_left h₁ hB'.le))

end CapillaryCurvature.Quotient
