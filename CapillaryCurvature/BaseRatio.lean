import CapillaryCurvature.Base

/-! # The inner and outer radii of the base -/
noncomputable section

open CapillaryLp Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature

variable {n : ℕ} {R θ γ C M A D t : ℝ} {u : E n → ℝ} {v x : E n}

theorem base_extrema (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    ∃ a b : E n, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ∀ v : E n, ‖v‖ = 1 →
      baseSupport R u a ≤ baseSupport R u v ∧ baseSupport R u v ≤ baseSupport R u b := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hm : MapsTo (fun v : E n => R • v) (sphere 0 1) (disk n R) :=
    fun _ hx => rim_mem hR (mem_sphere_zero_iff_norm.mp hx)
  have hc' : Continuous (fun v : E n => R • v) := continuous_id.const_smul R
  have hc : ContinuousOn (baseSupport R u) (sphere 0 1) :=
    (hu.reg.cont.comp hc'.continuousOn hm).div_const R
  have hn' := (NormedSpace.sphere_nonempty (x := (0 : E n))).mpr zero_le_one
  obtain ⟨a,ha,ha'⟩ := (isCompact_sphere _ _).exists_isMinOn hn' hc
  obtain ⟨b,hb,hb'⟩ := (isCompact_sphere _ _).exists_isMaxOn hn' hc
  exact ⟨a,b,mem_sphere_zero_iff_norm.mp ha,mem_sphere_zero_iff_norm.mp hb,
    fun _ hv => ⟨ha' (mem_sphere_zero_iff_norm.mpr hv),hb' (mem_sphere_zero_iff_norm.mpr hv)⟩⟩

theorem base_normalize {a : E n} (ha : 0 < ‖a‖) : ‖‖a‖⁻¹ • a‖ = 1 := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ ha.ne']

theorem base_outer (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hA : 0 < A)
    (ha : ∀ v : E n, ‖v‖ = 1 → baseSupport R u v ≤ A) (hx : x ∈ disk n R) :
    ‖gradient u x‖ ≤ A := by
  rcases (norm_nonneg (gradient u x)).eq_or_lt with hz | hz
  · exact hz.ge.trans hA.le
  have hh := (base_le hn hR hu hx (base_normalize hz)).trans (ha _ (base_normalize hz))
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,← mul_assoc,inv_mul_cancel₀ hz.ne',
    one_mul] at hh
  exact hh

/-- Small directions in the estimate of the base support. -/
theorem small_direction (hg : 0 < γ) (D : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 / 2 ∧ (4*t)^2 + D * (4*t)^γ < 1/4 := by
  have hc : Continuous (fun t : ℝ => (4*t)^2 + D * (4*t)^γ) :=
    (continuous_const.mul continuous_id |>.pow 2).add
      (continuous_const.mul ((Real.continuous_rpow_const hg.le).comp
        (continuous_const.mul continuous_id)))
  have ht : Tendsto (fun t : ℝ => (4*t)^2 + D * (4*t)^γ) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hg.ne'] using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0:ℝ) (1/2) := Ioo_mem_nhdsGT (by norm_num)
  have hq : ∀ᶠ t : ℝ in 𝓝[>] 0, (4*t)^2 + D*(4*t)^γ < 1/4 :=
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨t,ht',ht''⟩ := (hp.and hq).exists
  exact ⟨t,ht'.1,ht'.2,ht''⟩

private theorem gradient_small {q h : ℝ} (hg : 0 < γ) (hD : 0 ≤ D) (hA : 0 < A)
    (ht : 0 < t) (ht' : (4*t)^2 + D * (4*t)^γ < 1/4)
    (hh : 0 < h) (hh' : h ≤ (4*t)*A)
    (hb : q^2 - h^2 ≤ D * A^(2-γ) * h^γ) :
    q < A/2 := by
  have hp := Real.rpow_le_rpow hh.le hh' hg.le
  have hj := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ D * A^(2-γ))
  rw [Real.mul_rpow (by positivity) hA.le] at hj
  have he : D * A^(2-γ) * ((4*t)^γ * A^γ) = D * (4*t)^γ * A^2 := by
    rw [show A ^ (2 - γ) = A ^ (2:ℝ) / A ^ γ from Real.rpow_sub hA _ _,Real.rpow_two]
    have hr := Real.rpow_pos_of_pos hA γ
    field_simp
  rw [he] at hj
  have hh2 := pow_le_pow_left₀ hh.le hh' 2
  rw [mul_pow] at hh2
  have hl := mul_lt_mul_of_pos_right ht' (sq_pos_of_pos hA)
  have ha : q^2 < (A/2)^2 := by linarith only [hb,hj,hh2,hl]
  exact lt_of_not_ge fun hq => (not_le_of_gt ha) (pow_le_pow_left₀ (by positivity) hq 2)

private theorem inner_half {h : E n → ℝ} {P : E n → E n} {a b : E n}
    (ht : 0 < t) (ht' : t < 1/2)
    (hA : 0 < A) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hb' : h b = A)
    (hab : 0 ≤ ⟪P b,a⟫)
    (hself : ∀ z, ‖z‖ = 1 → ⟪P z,z⟫ = h z)
    (hle : ∀ v, ‖v‖ = 1 → ∀ w, ‖w‖ = 1 → ⟪P v,w⟫ ≤ h w)
    (hsmall : ∀ z, ‖z‖ = 1 → h z ≤ 4*t*A → ‖P z‖ < A/2) :
    (t/2)*A ≤ h a := by
  by_contra! hlow
  let y := a + t • b
  have hy : 1/2 ≤ ‖y‖ := by
    have hh := norm_sub_norm_le a (-(t • b))
    rw [sub_neg_eq_add,ha,norm_neg,norm_smul,Real.norm_of_nonneg ht.le,hb,mul_one] at hh
    exact le_trans (by linarith : 1/2 ≤ 1 - t) hh
  have hy' : 0 < ‖y‖ := lt_of_lt_of_le (by norm_num) hy
  let z := ‖y‖⁻¹ • y
  have hz : ‖z‖ = 1 := base_normalize hy'
  have hzy : ‖y‖ • z = y := smul_inv_smul₀ hy'.ne' _
  have hu : ⟪P z,y⟫ = ‖y‖ * h z := by
    nth_rw 1 [← hzy]
    rw [real_inner_smul_right,hself z hz]
  have hw : t*A ≤ ‖y‖ * h z := by
    have hl := mul_le_mul_of_nonneg_left (hle b hb z hz) hy'.le
    rw [← real_inner_smul_right,hzy,show y = a + t • b from rfl,inner_add_right,
      real_inner_smul_right,hself b hb,hb'] at hl
    linarith only [hab,hl]
  rw [show y = a + t • b from rfl,inner_add_right,real_inner_smul_right] at hu
  have hn : ‖P z‖ < A/2 := by
    refine hsmall _ hz ?_
    have hp : 0 ≤ h z := nonneg_of_mul_nonneg_right ((mul_pos ht hA).le.trans hw) hy'
    have h₁ := mul_le_mul_of_nonneg_left (hle z hz b hb) ht.le
    rw [hb'] at h₁
    linarith only [hu,h₁,hle z hz a ha,hlow,mul_le_mul_of_nonneg_right hy hp,
      mul_pos ht hA]
  have hpn := real_inner_le_norm (P z) b
  rw [hb,mul_one] at hpn
  linarith only [hu,hw,hle z hz a ha,hlow,
    mul_lt_mul_of_pos_left (hpn.trans_lt hn) ht]

/-- The base estimate implies a uniform lower bound on every directional
support, relative to the maximum support. -/
theorem base_ratio (hg : 0 < γ) (hD : 0 ≤ D) :
    ∃ t : ℝ, 0 < t ∧ ∀ (R : ℝ) (u : E n → ℝ) (b : E n),
      0 < n → 0 < R → Cap R u → EvenOn R u → ‖b‖ = 1 →
      (∀ v : E n, ‖v‖ = 1 → ‖baseGrad R u v‖ ^ 2 / baseSupport R u v ^ γ ≤
        D * baseSupport R u b ^ (2-γ)) →
      ∀ a : E n, ‖a‖ = 1 → t * baseSupport R u b ≤ baseSupport R u a := by
  obtain ⟨t,ht,ht',ht''⟩ := small_direction hg D
  refine ⟨t/2,by positivity,?_⟩
  intro R u b hn hR hu he hb hbound a ha
  have hp : Positive R u := fun _ hx => hu.support_pos hn hR he hx
  have hB := base_pos hR hp hb
  let P := fun v => gradient u (R • v)
  have hs : ∀ z : E n, ‖z‖ = 1 → baseSupport R u z ≤ 4*t*baseSupport R u b →
      ‖P z‖ < baseSupport R u b / 2 := by
    intro z hz h
    have hp' := base_pos hR hp hz
    have hh := hbound z hz
    rw [base_grad_sq hR hu hz,div_le_iff₀ (by positivity)] at hh
    exact gradient_small hg hD hB ht ht'' hp' h hh
  have hl : ∀ z : E n, ‖z‖ = 1 → ∀ v : E n, ‖v‖ = 1 → ⟪P z,v⟫ ≤ baseSupport R u v :=
    fun _ hz _ hv => base_le hn hR hu (rim_mem hR hz) hv
  have hself : ∀ z : E n, ‖z‖ = 1 → ⟪P z,z⟫ = baseSupport R u z :=
    fun _ hz => base_pair hR hu hz
  rcases le_total 0 ⟪P b,a⟫ with h | h
  · exact inner_half ht ht' hB ha hb rfl h hself hl hs
  have ha' : ‖-a‖ = 1 := by rw [norm_neg,ha]
  have heq : baseSupport R u (-a) = baseSupport R u a := by
    rw [baseSupport,smul_neg,he _ (rim_mem hR ha)]
    rfl
  rw [← heq]
  exact inner_half ht ht' hB ha' hb rfl (by rw [inner_neg_right]; exact neg_nonneg.mpr h) hself hl hs

end CapillaryCurvature
