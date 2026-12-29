import CapillaryCurvature.TraceRim
import CapillaryCurvature.TraceInterior

/-! # A boundary maximum of the sum of the principal radii -/

noncomputable section

open Set Metric Filter Topology Matrix CapillaryLp CapillaryLp.TraceEstimate
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Quotient

variable {n k : ℕ} {R p A B D : ℝ} {u φ : E n → ℝ} {x : E n}

/-- First bound the conormal radius r by using the trace of the
linearization. The estimate for the normal coefficient then bounds T. -/
private theorem rim_algebra {T r P N Z K : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hT : 0 ≤ T) (hr : 0 < r)
    (hZ : T - n*r ≤ Z) (hK : Z*N + r*P + n ≤ K)
    (hN : 0 ≤ N) (hP : 1 ≤ A*P) (hi : r*N ≤ 1)
    (hj : 1 ≤ (B*n*r + ((n-k:ℕ):ℝ)*r + k) * (r*N)) :
    T ≤ (B*n*(A*K) + ((n-k:ℕ):ℝ)*(A*K) + k) * (A*K) * K := by
  have hp : 0 < P := pos_of_mul_pos_right (zero_lt_one.trans_le hP) hA.le
  have hl : T*N + r*P ≤ K := by
    linarith only [hK,mul_le_mul_of_nonneg_right hZ hN,
      mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) n)]
  have hu := (le_add_of_nonneg_left (mul_nonneg hT hN)).trans hl
  have hK' := (mul_pos hr hp).trans_le hu
  have hm : r ≤ A*K := by
    have hh := le_mul_of_one_le_right hr.le hP
    rw [mul_left_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hu hA.le)
  have hc : T*N ≤ K := (le_add_of_nonneg_right (mul_pos hr hp).le).trans hl
  have hv : 1 ≤ (B*n*(A*K) + ((n-k:ℕ):ℝ)*(A*K) + k) * (A*K*N) := by
    apply hj.trans
    gcongr
  have he := le_mul_of_one_le_left hT hv
  rw [← mul_assoc, mul_assoc _ N, mul_comm N T] at he
  exact he.trans (mul_le_mul_of_nonneg_left hc (by positivity))

def rimConstant (n k : ℕ) (p A B D : ℝ) :=
  let K := p-1+D+k+n
  (B*n*(A*K) + ((n-k:ℕ):ℝ)*(A*K) + k) * (A*K) * K

theorem boundary (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hu : Solution R k p φ u) (hx : ‖x‖ = R) (hc : C3 R u)
    (hf : ContDiffAt ℝ 2 φ x) (hφ : Positive R φ)
    (hA : 1 ≤ A) (ha : (Hess u x).det ≤ A * area (n-k) u x)
    (hB : 0 < B) (hb : area (n-k) u x ≤ B * (Hess u x).det)
    (hd : w x ^ 2 * (fderiv ℝ φ x x / φ x) ≤ D)
    (hm : IsMaxOn (sigma 1 u) (disk n R) x) :
    sigma 1 u x ≤ rimConstant n k p A B D := by
  have hn := hk.trans hkn.le
  have hy := mem_disk.mpr hx.le
  have hx' : x ≠ 0 := norm_pos_iff.mp (hR.trans_eq hx.symm)
  obtain ⟨r,Z,hr,hx₁,hx₂,hx₃⟩ := rim_formula hR hk hkn hu hx hc hf hφ hm
  have hh := hu.cap.Hess_posDef hy
  have hw := Hess_w_pos x
  have htr := linear_trace hk hkn hh hw hA ha
  have hl := linear_nn hk hkn.le hh hw (normal_psd x)
  obtain ⟨hi,hj⟩ := normal_coefficient hk hkn hh hx' hr hx₁ hB hb
  exact rim_algebra (zero_lt_one.trans_le hA) hB (trace_nonneg hn hu.cap hy) hr hx₂
    (by rw [hx₃]; gcongr) hl htr hi hj

end CapillaryCurvature.Quotient
