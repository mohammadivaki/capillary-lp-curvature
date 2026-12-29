import CapillaryCurvature.TraceBoundary
import CapillaryCurvature.AprioriPath

/-! # The uniform second derivative estimate for the curvature quotient

The interior estimate uses concavity of log(det H / md (n−k) H P).
At the boundary the radial derivative controls the conormal radius,
and Newton's inequalities for the minors control the full trace.
-/

noncomputable section

open Set Metric CapillaryLp CapillaryLp.TraceEstimate
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature

variable {n k : ℕ} {R p a b l H θ : ℝ} {u φ f g : E n → ℝ} {x : E n}

namespace Quotient

/-- Uniform two-sided bounds for the determinant divided by the mixed
discriminant of complementary order. -/
theorem density_bounds (hkn : k ≤ n) (hp : 1 ≤ p) (hu : Solution R k p φ u)
    (hx : x ∈ disk n R) (ha : 0 < a) (hl : 0 < l)
    (hs : a ≤ support u x ∧ support u x ≤ b) (hφ : l ≤ φ x ∧ φ x ≤ H) :
    (Hess u x).det ≤ max 1 (b ^ (p-1) * H * n.choose k) * area (n-k) u x ∧
    area (n-k) u x ≤ (a ^ (p-1) * l * n.choose k)⁻¹ * (Hess u x).det := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hm := area_pos hu.cap (n-k) hx
  have hf := hl.trans_le hφ.1
  have hh := hf.trans_le hφ.2
  have hr := sub_nonneg.mpr hp
  have hsup := ha.trans_le hs.1
  have he : (Hess u x).det = support u x ^ (p-1) * φ x * n.choose k * area (n-k) u x := by
    rw [← md_top (Hess u x) (Hess w x)]
    exact hu.quotient hkn hx
  rw [he]
  constructor
  · apply mul_le_mul_of_nonneg_right _ hm.le
    apply le_max_of_le_right
    exact mul_le_mul_of_nonneg_right (mul_le_mul (Real.rpow_le_rpow hsup.le hs.2 hr)
      hφ.2 hf.le (Real.rpow_nonneg (hsup.trans_le hs.2).le _)) hc.le
  · rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (Real.rpow_le_rpow ha.le hs.1 hr) hφ.1 hl.le
        (Real.rpow_nonneg hsup.le _)) hc.le) hm.le

theorem gradient_control (hn : 1 ≤ n) (hR : 0 < R) (hu : Cap R u)
    (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ x ∈ disk n R, a ≤ support u x ∧ support u x ≤ b) (hx : x ∈ disk n R) :
    gradSq (support u) x / support u x ^ 2 ≤
      (2*(b * Real.sqrt (1+R^2)) / (R / Real.sqrt (1+R^2)))^2 / a^2 := by
  have hm (y) (hy : y ∈ disk n R) : u y ≤ b * Real.sqrt (1+R^2) :=
    ((div_le_iff₀ (w_pos y)).mp (hs y hy).2).trans (mul_le_mul_of_nonneg_left (w_le hy) hb.le)
  have hg := (le_div_iff₀ hR).mpr (hu.grad_bound hn hR hm hx)
  rw [gradSq_eq_gradPair]
  exact div_le_div₀ (sq_nonneg _) (support_gradient_bound hn hR hu hx (hm x hx) hg le_rfl)
    (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le (hs x hx).1 2)

theorem datum_derivative {K : ℝ} (hR : 0 < R) (hK : 0 < K) (hl : 0 < l)
    (hx : x ∈ disk n R) (hφ : l ≤ φ x) (hd : ‖fderiv ℝ φ x‖ ≤ K) :
    w x ^ 2 * (fderiv ℝ φ x x / φ x) ≤ (1+R^2) * (K * R / l) := by
  have hh := (le_abs_self _).trans (show |fderiv ℝ φ x x| ≤ K * R from by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ φ x).le_opNorm x).trans
      (mul_le_mul hd (mem_disk.mp hx) (norm_nonneg _) hK.le))
  have hw : w x ^ 2 ≤ 1 + R^2 := by
    rw [w_sq]
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (mem_disk.mp hx) 2) _
  exact mul_le_mul_of_nonneg_left (div_le_div₀ (mul_pos hK hR).le hh hl hφ)
    (sq_nonneg _)
    |>.trans (mul_le_mul_of_nonneg_right hw (by positivity))

end Quotient

/-- Uniform trace control for the linear homotopy of arbitrary smooth
positive endpoint data. -/
theorem path_upper_trace (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n) (hp : 1 ≤ p)
    (hf : Positive R f) (hg : Positive R g) (hs : Smooth R f) (ht : Smooth R g) :
    UpperTraceEstimate R k p (path f g) := by
  have hn := hk.trans hkn.le
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  obtain ⟨l,H,hl,_,hF⟩ := path_bounds hf hg hs ht
  obtain ⟨K,hK,hd⟩ := path_derivative_bounds hs ht
  obtain ⟨D,_,hD⟩ := path_log_laplace_bound hn hf hg hs ht
  intro a b ha hb
  let A := max 1 (b ^ (p-1) * H * n.choose k)
  let B := (a ^ (p-1) * l * n.choose k)⁻¹
  let C := (2*(b * Real.sqrt (1+R^2)) / (R / Real.sqrt (1+R^2)))^2 / a^2
  let J := (1+R^2) * (K * R / l)
  have hA : 1 ≤ A := le_max_left ..
  have hB : 0 < B := by unfold B; positivity
  refine ⟨max (A * (n * (k:ℝ) + (p-1)*(n+C) + n*D)) (Quotient.rimConstant n k p A B J),?_⟩
  intro t ht' u hu hreg _ hsup y hy
  obtain ⟨x,hx,hm⟩ := (disk_compact n R).exists_isMaxOn ⟨y,hy⟩ (sigma_cont hu.cap.reg 1)
  have hφ := path_pos hf hg ht'
  have hf' := (path_smooth hs ht t).reg _ hx
  have h₃ : C3 R u := fun z hz => (hreg _ hz).of_le (by simp)
  have h₄ : ContDiffAt ℝ 4 u x := (hreg _ hx).of_le (by simp)
  obtain ⟨h₁,h₂⟩ := Quotient.density_bounds hkn.le hp hu hx ha hl (hsup x hx) (hF t ht' x hx)
  refine (hm hy).trans ?_
  rcases (mem_disk.mp hx).lt_or_eq with hi|hr
  · exact le_max_of_le_left (Quotient.interior hk hkn hp hu hi h₄ hf' hφ hA h₁
      (Quotient.gradient_control hn hR hu.cap ha hb hsup hx) (hD t ht' x hx) hm)
  · exact le_max_of_le_right (Quotient.boundary hR hk hkn hu hr h₃ hf' hφ hA h₁ hB h₂
      (Quotient.datum_derivative hR hK hl hx (hF t ht' x hx).1 (hd t ht' x hx).1) hm)

theorem model_upper_trace (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n) (hp : 1 ≤ p)
    (hφ : Positive R φ) (hs : Smooth R φ) :
    UpperTraceEstimate R k p (path (modelData k R p) φ) :=
  path_upper_trace hR hk hkn hp (modelData_positive hR hkn.le p) hφ
    (modelData_smooth hR hkn.le p) hs

/-- Two-sided bounds for the support and for every principal radius along
the full homotopy, with a positive lower bound for the determinant. -/
theorem uniform_path_radius_bounds (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hp : 1 < p) (hpk : p < (k:ℝ)+1) (hφ : Positive (Real.tan θ) φ)
    (hs : Smooth (Real.tan θ) φ) (he : EvenOn (Real.tan θ) φ) :
    let R := Real.tan θ
    let F := path (modelData k R p) φ
    ∃ a b δ B : ℝ, 0 < a ∧ 0 < b ∧ 0 < δ ∧ 0 < B ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ u,
      Solution R k p (F t) u → Smooth R u → EvenOn R u → ∀ x ∈ disk n R,
      (a ≤ support u x ∧ support u x ≤ b) ∧ ‖D2 u x‖ ≤ B ∧
      (B • Hess w x - Hess u x).PosSemidef ∧
      (Hess u x - δ • Hess w x).PosSemidef ∧ δ^n ≤ sigma n u x :=
  path_radius_bounds hθ hk hkn hp hpk hφ hs he
    (model_upper_trace hθ.tan_pos hk hkn hp.le hφ hs)

end CapillaryCurvature
