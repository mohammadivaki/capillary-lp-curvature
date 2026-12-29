import CapillaryCurvature.TraceLinear

/-! # The conormal coefficient of the logarithmic linearization -/

noncomputable section

open Set Metric Filter Topology Matrix CapillaryLp CapillaryLp.TraceEstimate
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Quotient

variable {n k j : ℕ} {R p r C B : ℝ} {u : E n → ℝ} {x : E n} {H P N : Mat n}

/-- Once two consecutive positive minors decrease, all subsequent
minors decrease by Newton's inequalities. -/
private theorem minor_decrease (hh : H.PosDef) (hp : P.PosDef) (hn : N.PosSemidef)
    (hpos : ∀ i, 1 ≤ i → i ≤ n → 0 < slot i H P N)
    (hj : 1 ≤ j) (hjn : j < n) (h : slot (j+1) H P N < slot j H P N) :
    slot n H P N ≤ slot (j+1) H P N := by
  have he (i : ℕ) (hi : j ≤ i) (hin : i < n) :
      slot (i+1) H P N ≤ slot i H P N ∧ slot (i+1) H P N ≤ slot (j+1) H P N := by
    induction i, hi using Nat.le_induction with
    | base => exact ⟨h.le,le_rfl⟩
    | succ i hi ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      have hd : slot (i+2) H P N ≤ slot (i+1) H P N := by
        have h₀ := minor_newton hh hp hn (hj.trans hi) hin
        apply le_of_mul_le_mul_left _ (hpos i (by omega) (by omega))
        rw [sq] at h₀
        exact h₀.trans (mul_le_mul_of_nonneg_right h₁ (hpos (i+1) (by omega) (by omega)).le)
      exact ⟨hd,hd.trans h₂⟩
  have h₀ := (he (n-1) (by omega) (by omega)).2
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h₀

private theorem minor_control (hh : H.PosDef) (hp : P.PosDef) (hn : N.PosSemidef)
    (hj : 1 ≤ j) (hjn : j < n) (hr : 0 < r)
    (h₁ : (n:ℝ) * slot 1 H P N = P.det)
    (he : ∀ i : ℕ, 1 ≤ i → i ≤ n →
      i * r * slot i H P N + ((n-i:ℕ):ℝ) * slot (n-i) P H N = md i H P)
    (hB : 0 < B) (hb : md j H P ≤ B * H.det) :
    md j H P ≤ (B * n * r + j * r + ((n-j:ℕ):ℝ)) * slot (j+1) H P N := by
  have hn' : 1 ≤ n := by omega
  have hp' (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : 0 < slot i H P N := by
    have h := minor_pos hh hp hn h₁ he (by omega : i-1 < n)
    rwa [Nat.sub_add_cancel hi] at h
  have hs := hp' (j+1) (by omega) hjn
  have h₀ := he n hn' le_rfl
  rw [Nat.sub_self,Nat.cast_zero,zero_mul,add_zero,md_top] at h₀
  rcases le_or_gt (slot j H P N) (slot (j+1) H P N) with h|h
  · have h₂ := he j hj hjn.le
    rw [slot_next hjn] at h₂
    rw [← h₂,add_mul,add_mul]
    exact add_le_add (le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_left h (by positivity))) le_rfl
  · have h₂ := minor_decrease hh hp hn hp' hj hjn h
    refine hb.trans ?_
    rw [← h₀,← mul_assoc,← mul_assoc]
    exact mul_le_mul ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))) h₂ (hp' n hn' le_rfl).le (by positivity)

/-- The coefficient of the conormal direction times the conormal radius
is at most one. Once that radius is bounded it is also bounded below. -/
theorem normal_coefficient (hk : 1 ≤ k) (hkn : k < n)
    (hh : H.PosDef) (hx : x ≠ 0) (hr : 0 < r) (ha : act H x = r • act (Hess w x) x)
    (hB : 0 < B) (hb : md (n-k) H (Hess w x) ≤ B * H.det) :
    r * linear k H (Hess w x) (normalPart x) ≤ 1 ∧
    1 ≤ (B*n*r + ((n-k:ℕ):ℝ)*r + k) * (r * linear k H (Hess w x) (normalPart x)) := by
  have hn := hk.trans hkn.le
  let j := n-k
  have hj : 1 ≤ j := by unfold j; omega
  have hjn : j < n := by unfold j; omega
  have hnj : n-j = k := by unfold j; omega
  have he (i : ℕ) (_hi : 1 ≤ i) (hi' : i ≤ n) := normal_expansion ha hh.isHermitian hx hi'
  have h₁ := normal_first hn H hx
  have hm := he j hj hjn.le
  rw [slot_next hjn,hnj] at hm
  have hd := he n hn le_rfl
  rw [Nat.sub_self,Nat.cast_zero,zero_mul,add_zero,md_top] at hd
  have hp := Hess_w_pos x
  have hpos := md_pos hh hp j
  have ht := slot_nn hh.posSemidef hp.posSemidef (normal_psd x) j
  have hl := slot_nn hh.posSemidef hp.posSemidef (normal_psd x) (j+1)
  have heq : r * linear k H (Hess w x) (normalPart x) =
      k * slot (j+1) H (Hess w x) (normalPart x) / md j H (Hess w x) := by
    unfold linear
    rw [mul_sub,← mul_div_assoc,← mul_div_assoc,show r * (n * slot n H (Hess w x) (normalPart x))
      = H.det by linarith only [hd],div_self hh.det_pos.ne']
    rw [sub_eq_iff_eq_add,← add_div,eq_div_iff hpos.ne']
    change 1 * md j H (Hess w x) = _ + r * (j * slot j H (Hess w x) (normalPart x))
    linarith only [hm]
  rw [heq,div_le_one hpos,← mul_div_assoc,le_div_iff₀ hpos,one_mul]
  have hc := minor_control hh hp (normal_psd x) hj hjn hr h₁ he hB hb
  rw [hnj] at hc
  change _ ∧ _ ≤ (B*n*r + j*r + k) * _
  exact ⟨le_add_of_nonneg_left (by positivity) |>.trans hm.le,
    hc.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hl (by exact_mod_cast hk)) (by positivity))⟩

end CapillaryCurvature.Quotient
