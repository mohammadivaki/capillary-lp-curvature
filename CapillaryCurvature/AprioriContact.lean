import CapillaryCurvature.BoundsGeometry
import CapillaryCurvature.Equation

/-! # Two comparison arguments for the prescribed curvature equation

At a point where the support touches a dilate of the model from below,
the curvature has a lower bound. For the reverse comparison we minimize
the difference of the two affine lifts. The inner radius of the base gives
the required sign of the radial derivative on the rim.
-/

noncomputable section

open Set Metric CapillaryLp
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature

variable {n k : ℕ} {R p θ r t γ C M l H : ℝ} {u φ : E n → ℝ} {x : E n}

theorem Solution.curvature_lower (hu : Solution R k p φ u) (hk : k ≤ n)
    (hx : x ∈ disk n R)
    (he : (t • Hess w x - Hess u x).PosSemidef) :
    (n.choose k:ℝ) * (φ x * support u x ^ (p-1)) ≤ t^k := by
  have hh := hu.cap.Hess_posDef hx
  have hd := hh.det_pos
  have hm := md_mono_left hh.posSemidef hh.posSemidef he k
  rw [md_self,md_smul _ hk] at hm
  have hi := hu.eqn x hx
  rw [curvature,mixedHess,← mul_div_assoc,div_eq_iff hd.ne',one_mul] at hi
  apply le_of_mul_le_mul_right _ (md_pos (Hess_w_pos x) hh k)
  linarith only [hm,hi]

theorem Solution.curvature_upper (hu : Solution R k p φ u) (hk : k ≤ n)
    (hx : x ∈ disk n R) (ht : 0 < t)
    (he : (Hess u x - t • Hess w x).PosSemidef) :
    t^k ≤ (n.choose k:ℝ) * (φ x * support u x ^ (p-1)) := by
  have hh := hu.cap.Hess_posDef hx
  have hd := hh.det_pos
  have hm := md_mono_left ((Hess_w_pos x).smul ht).posSemidef hh.posSemidef he k
  rw [md_self,md_smul _ hk] at hm
  have hi := hu.eqn x hx
  rw [curvature,mixedHess,← mul_div_assoc,div_eq_iff hd.ne',one_mul] at hi
  apply le_of_mul_le_mul_right _ (md_pos (Hess_w_pos x) hh k)
  linarith only [hm,hi]

/-- Comparison with the smallest dilate of the model containing the cap. -/
theorem Solution.support_large (hu : Solution (Real.tan θ) k p φ u) (hθ : Acute θ)
    (hk : k ≤ n) (hpk : p < k+1) (hl : 0 < l)
    (hφ : ∀ x ∈ disk n (Real.tan θ), l ≤ φ x) :
    ∃ x ∈ disk n (Real.tan θ),
      min 1 (((n.choose k:ℝ) * l * (1-Real.cos θ)^k) ^ ((k:ℝ)-(p-1))⁻¹) ≤ support u x := by
  have hR := hθ.tan_pos
  have hc : ContinuousOn (ratio (Real.tan θ) u) (disk n (Real.tan θ)) :=
    fun _ hx => (ratio_cd2 hR (hu.cap.reg _ hx)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hm⟩ := (disk_compact n _).exists_isMaxOn ⟨_,zero_mem_disk n hR.le⟩ hc
  have hs := support_pos hu.pos _ hx
  have ht : 0 < ratio (Real.tan θ) u x := div_pos hs (ell_pos hR x)
  have he (y) (hy : y ∈ disk n (Real.tan θ)) :
      u y ≤ ratio (Real.tan θ) u x * model (Real.tan θ) y := by
    rw [← div_le_iff₀ (model_pos hR y),← ratio_eq]
    exact hm hy
  have hh := hessian_contact hR hu.cap ((model_cap n _).smul ht) hx he
    (by simp only [Pi.smul_apply,smul_eq_mul,ratio_eq,div_mul_cancel₀ _ (model_pos hR _).ne'])
  rw [Hess_smul ((model_cap n _).reg _ hx),Hess_model] at hh
  have hb := hu.curvature_lower hk hx hh
  have he' : ratio (Real.tan θ) u x * (1-Real.cos θ) ≤ support u x :=
    (mul_le_mul_of_nonneg_left (ell_bound hθ x) ht.le).trans_eq
      (congrFun (ratio_mul hR u) x)
  have hc' := sub_pos.mpr (cos_lt_one hθ)
  have hn : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  refine ⟨x,hx,scale_lower le_rfl (by linarith) hs (by positivity) ?_⟩
  refine le_trans ?_ (pow_le_pow_left₀ (mul_pos ht hc').le he' k)
  rw [mul_pow,mul_right_comm,mul_assoc (n.choose k:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hc'.le _)
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hφ x hx) (Real.rpow_pos_of_pos hs _).le) hn.le).trans hb

theorem rim_support_lower (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (he : EvenOn R u)
    (hf : ∀ y ∈ frontier (footprint R u), r ≤ ‖y‖) (hx : ‖x‖ = R) :
    r * R ≤ u x := by
  have hm : IsMinOn u (disk n R) 0 := fun _ hz => hu.pole_min he hz
  have hz : gradient u 0 = 0 := by
    rw [gradient,(hm.isLocalMin (closedBall_mem_nhds _ hR)).fderiv_eq_zero,map_zero]
  have h0 : (0:E n) ∈ footprint R u := ⟨0,zero_mem_disk n hR.le,hz⟩
  obtain ⟨a,ha,ha'⟩ := ray_frontier (footprint_compact hu) h0
    (show x ≠ 0 from norm_pos_iff.mp (hR.trans_eq hx.symm))
  rw [zero_add] at ha'
  have hr := hf _ ha'
  rw [norm_smul,Real.norm_of_nonneg ha,hx] at hr
  obtain ⟨y,hy,hy'⟩ := (footprint_compact hu).isClosed.frontier_subset ha'
  have h := hu.le hy (mem_disk.mpr hx.le)
  change ⟪gradient u y,x⟫ + height u y ≤ u x at h
  rw [hy',real_inner_smul_left,real_inner_self_eq_norm_sq,hx] at h
  linarith only [h,hu.height_nn hn hy,mul_le_mul_of_nonneg_right hr hR.le]

/-- A lower supporting comparison at a minimum of the difference of the lifts. -/
theorem inner_contact (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (he : EvenOn R u)
    (hr : 0 < r) (hf : ∀ y ∈ frontier (footprint R u), r ≤ ‖y‖) :
    ∃ x ∈ disk n R, (Hess u x - r • Hess w x).PosSemidef := by
  have hv := (model_cap n R).smul hr
  have hd : C2 R (u - r • model R) := fun y hy => (hu.reg y hy).sub (hv.reg y hy)
  obtain ⟨x,hx,hm⟩ := (disk_compact n R).exists_isMinOn ⟨_,zero_mem_disk n hR.le⟩ hd.cont
  have hmin : ∀ y ∈ disk n R, (u - r • model R : E n → ℝ) x ≤ (u - r • model R : E n → ℝ) y :=
    fun _ hy => hm hy
  have hstat := min_stationary hR (hd.diff hx) hx hmin (by
    intro hy
    rw [hu.robin_sub hv _ hy,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_nonneg]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hr.le) (rim_support_lower hn hR hu he hf hy)
    rw [← (model_cap n R).robin x hy,D_model,real_inner_self_eq_norm_sq,hy,div_le_iff₀ (w_pos x),sq]
    exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq (by rw [w_sq,hy]; linarith) (w_pos x).le)
      hR.le)
  have h := min_psd hR (hd _ hx) hx hstat hmin
  rw [Hess_sub (hu.reg _ hx) (hv.reg _ hx),Hess_smul ((model_cap n R).reg _ hx),Hess_model] at h
  exact ⟨x,hx,h⟩

end CapillaryCurvature
