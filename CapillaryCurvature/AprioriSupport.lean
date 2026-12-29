import CapillaryCurvature.BoundsGeometry
import CapillaryLp.SupportBounds

/-! # A positive support lower bound from the weighted gradient estimate

We work on the radial segment to a maximum of the affine lift. If the
height at the pole were too small, the gradient estimate at an intermediate
point would contradict the supporting plane inequality.
-/

noncomputable section

open Set Metric CapillaryLp Topology Filter
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature

variable {n : ℕ} {R γ θ C M : ℝ} {u : E n → ℝ}

private theorem choose_step (hγ : 0 < γ) (R C : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ R^2 * ((2*t)^2 + C * (2*t)^γ) < 1 / 4 := by
  have hc : Continuous (fun t : ℝ => R^2 * ((2*t)^2 + C * (2*t)^γ)) :=
    continuous_const.mul (((continuous_const.mul continuous_id).pow 2).add
      (continuous_const.mul ((Real.continuous_rpow_const hγ.le).comp
        (continuous_const.mul continuous_id))))
  have ht : Tendsto (fun t : ℝ => R^2 * ((2*t)^2 + C * (2*t)^γ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hγ.ne'] using hc.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  have hu : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht',ht''⟩ := (hu.and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
  exact ⟨t,ht'.1,ht'.2,ht''⟩

private theorem small_slope {q s t A : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (hA : 0 < A)
    (ht : 0 < t) (ht' : R^2 * ((2*t)^2 + C * (2*t)^γ) < 1/4)
    (hs : 0 < s) (hs' : s ≤ 2*t*A) (hb : q^2 - s^2 ≤ C * A^(2-γ) * s^γ) :
    q * R < A/2 := by
  have he := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hs' hγ.le)
    (by positivity : 0 ≤ C * A^(2-γ))
  rw [Real.mul_rpow (by positivity) hA.le] at he
  have hh : C * A^(2-γ) * ((2*t)^γ * A^γ) = C * (2*t)^γ * A^2 := by
    rw [Real.rpow_sub hA,Real.rpow_two]
    have := Real.rpow_pos_of_pos hA γ
    field_simp
  rw [hh] at he
  have hs2 := pow_le_pow_left₀ hs.le hs' 2
  rw [mul_pow] at hs2
  have hl : q^2 ≤ ((2*t)^2 + C*(2*t)^γ)*A^2 := by linarith only [hs2,hb,he]
  have hi : (q*R)^2 < (A/2)^2 := by
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg R),
      mul_lt_mul_of_pos_right ht' (sq_pos_of_pos hA)]
  exact lt_of_not_ge fun h => hi.not_ge (pow_le_pow_left₀ (by positivity) h 2)

/-- A small pole height would force the horizontal gradient to be both
small and large on the same radial segment. -/
theorem pole_lower_of_gradient (hn : 0 < n) (hR : 0 < R)
    (hγ : 0 < γ) (hγ' : γ < 2) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (u : E n → ℝ) (M : ℝ), Cap R u → Positive R u →
      IsGreatest (support u '' disk n R) M → GradientBound R γ C M u → c * M ≤ u 0 := by
  obtain ⟨t,ht,ht1,ht'⟩ := choose_step hγ R C
  refine ⟨t/2,by positivity,?_⟩
  intro u M hu hp hm hgr
  obtain ⟨x,hx,hx'⟩ := hu.norm_max hR
  have hA := hp x hx
  have hM : 0 < M := (support_pos hp _ hx).trans_le (hm.2 (mem_image_of_mem _ hx))
  have hMA : M ≤ u x := by
    obtain ⟨z,hz,hz'⟩ := hm.1
    rw [← hz']
    exact (div_le_self (hp _ hz).le (one_le_w z)).trans (hx' z hz)
  refine (mul_le_mul_of_nonneg_left hMA (by positivity : 0 ≤ t/2)).trans ?_
  by_contra! hlow
  have hy := along_mem' hR.le hx ⟨ht.le,ht1⟩
  have hd := hu.dilate hn hx ht ht1
  have hs := support_pos hp _ hy
  have hs' : support u (t • x) ≤ 2*t*u x := by
    refine (div_le_self (hp _ hy).le (one_le_w _)).trans (hd.2.trans ?_)
    linarith only [hlow,mul_pos ht hA,mul_pos ht (hp 0 (zero_mem_disk n hR.le))]
  have hg := hgr _ hy
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hs _)] at hg
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM.le hMA (sub_nonneg.mpr hγ'.le)) hC)
    (Real.rpow_pos_of_pos hs γ).le
  have hsmall := small_slope (q:=‖gradient u (t • x)‖) hγ hC hA ht ht' hs hs'
    (by linarith only [hg,hh,sq_nonneg (height u (t • x))])
  have hg' := (real_inner_le_norm (gradient u (t • x)) x).trans
    (mul_le_mul_of_nonneg_left (mem_disk.mp hx) (norm_nonneg _))
  have h := hu.height_le hy
  rw [height,← inner_gradient_left,real_inner_smul_right] at h
  linarith only [h,hlow,hd.1,mul_lt_mul_of_pos_left (hg'.trans_lt hsmall) ht]

theorem support_lower_of_gradient (hn : 0 < n) (hθ : Acute θ)
    (hγ : 0 < γ) (hγ' : γ < 2) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (u : E n → ℝ) (M : ℝ), Cap (Real.tan θ) u →
      Positive (Real.tan θ) u → EvenOn (Real.tan θ) u →
      IsGreatest (support u '' disk n (Real.tan θ)) M →
      GradientBound (Real.tan θ) γ C M u →
      ∀ x ∈ disk n (Real.tan θ), c * M ≤ support u x := by
  obtain ⟨c,hc,hl⟩ := pole_lower_of_gradient hn hθ.tan_pos hγ hγ' hC
  refine ⟨c * Real.cos θ,mul_pos hc hθ.cos_pos,?_⟩
  intro u M hu hp he hm hgr x hx
  rw [mul_right_comm,support,div_eq_mul_inv]
  refine mul_le_mul ((hl u M hu hp hm hgr).trans (hu.pole_min he hx)) ?_
    hθ.cos_pos.le (hp _ hx).le
  rw [← Real.inv_sqrt_one_add_tan_sq hθ.cos_pos]
  exact (inv_le_inv₀ (by positivity) (w_pos x)).mpr (w_le hx)

end CapillaryCurvature
