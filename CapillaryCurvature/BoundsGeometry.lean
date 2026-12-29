import CapillaryCurvature.BaseRatio
import CapillaryLp.GraphCurvature
import CapillaryLp.QuadraticComparison
import CapillaryLp.RotationalBound

/-! # The cap height, the support maximum and the radius of the base -/
noncomputable section

open CapillaryLp Set Metric
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature

variable {n k : ℕ} {R θ γ C M r t : ℝ} {u : E n → ℝ} {a b x : E n}

/-- Lower bounds on the base support hold for the norm at every boundary point. -/
theorem base_frontier (hR : 0 < R) (hu : Cap R u) (hs : Smooth R u)
    (hr : ∀ v : E n, ‖v‖ = 1 → r ≤ baseSupport R u v) :
    ∀ y ∈ frontier (footprint R u), r ≤ ‖y‖ := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (footprint_compact hu).isClosed.frontier_subset hy
  have he := (hu.grad_boundary hs hR hx).mp hy
  let v := R⁻¹ • x
  have hv : ‖v‖ = 1 := by
    rw [show v = R⁻¹ • x from rfl,norm_smul,Real.norm_of_nonneg (by positivity),he,
      inv_mul_cancel₀ hR.ne']
  have hh := hr v hv
  rw [← base_pair hR hu hv,show R • v = x from smul_inv_smul₀ hR.ne' _] at hh
  exact hh.trans (by simpa only [hv,mul_one] using real_inner_le_norm (gradient u x) v)

theorem height_le_base (hR : 0 < R) (hu : Cap R u) (he : EvenOn R u) (ha : ‖a‖ = 1) :
    u 0 ≤ R * baseSupport R u a := by
  rw [baseSupport,mul_div_cancel₀ _ hR.ne']
  exact hu.pole_min he (rim_mem hR ha)

theorem support_le_base (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (he : EvenOn R u) (hb : ‖b‖ = 1)
    (hb' : ∀ v : E n, ‖v‖ = 1 → baseSupport R u v ≤ baseSupport R u b)
    (hx : x ∈ disk n R) : support u x ≤ baseSupport R u b + u 0 := by
  have hp := base_pos hR (fun _ hz => hu.support_pos hn hR he hz) hb
  have hg := base_outer hn hR hu hp hb' hx
  have ha := hu.height_le hx
  have hw : ‖x‖ ≤ w x := le_of_sq_le_sq (by rw [w_sq]; linarith) (w_pos x).le
  have hh := mul_le_mul_of_nonneg_left (one_le_w x) ((hu.height_nn hn hx).trans ha)
  have hl := mul_le_mul hg hw (norm_nonneg _) hp.le
  rw [support,div_le_iff₀ (w_pos x)]
  rw [height,← inner_gradient_left] at ha
  linarith only [ha,real_inner_le_norm (gradient u x) x,hl,hh]

/-- The factor D is uniform over all even caps with the given gradient bound. -/
theorem radii_uniform (hn : 0 < n) (hθ : Acute θ) (hg : 0 < γ) (hg' : γ < 2)
    (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (u : E n → ℝ) (M : ℝ),
      Cap (Real.tan θ) u → Smooth (Real.tan θ) u → EvenOn (Real.tan θ) u →
      IsGreatest (support u '' disk n (Real.tan θ)) M →
      GradientBound (Real.tan θ) γ C M u →
      ∃ r : ℝ, 0 < r ∧ M ≤ D * r ∧ u 0 ≤ Real.tan θ * r ∧
        ∀ y ∈ frontier (footprint (Real.tan θ) u), r ≤ ‖y‖ := by
  have ht := hθ.tan_pos
  have hs := sin_acute hθ
  let F := C * Real.sin θ ^ γ * (1 + Real.tan θ) ^ (2 - γ)
  have hF : 0 ≤ F := by unfold F; positivity
  obtain ⟨t,ht',htb⟩ := base_ratio (n := n) hg hF
  refine ⟨(1 + Real.tan θ)/t, by positivity, ?_⟩
  intro u M hu hu' he hm hgr
  obtain ⟨a,b,ha,hb,hv⟩ := base_extrema hn ht hu
  have hp : Positive (Real.tan θ) u := fun _ hx => hu.support_pos hn ht he hx
  have ha' := base_pos ht hp ha
  have hb' := base_pos ht hp hb
  have hM : M ≤ (1 + Real.tan θ) * baseSupport (Real.tan θ) u b := by
    obtain ⟨x,hx,hx'⟩ := hm.1
    rw [← hx',add_mul,one_mul]
    exact (support_le_base hn ht hu he hb (fun _ hz => (hv _ hz).2) hx).trans
      (add_le_add le_rfl (height_le_base ht hu he hb))
  have hM' : 0 < M := (support_pos hp _ (zero_mem_disk n ht.le)).trans_le
    (hm.2 (mem_image_of_mem _ (zero_mem_disk n ht.le)))
  have hbnd : ∀ v : E n, ‖v‖ = 1 →
      ‖baseGrad (Real.tan θ) u v‖ ^ 2 / baseSupport (Real.tan θ) u v ^ γ ≤
      F * baseSupport (Real.tan θ) u b ^ (2-γ) := by
    intro v hv'
    have h := Real.rpow_le_rpow hM'.le hM (sub_nonneg.mpr hg'.le)
    rw [Real.mul_rpow (by positivity) hb'.le] at h
    refine (lemma_3_2 hn hθ hu he hgr hv').trans ?_
    unfold F
    rw [mul_assoc (C * _)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hmin := htb _ _ _ hn ht hu he hb hbnd a ha
  refine ⟨_,ha',?_,height_le_base ht hu he ha,base_frontier ht hu hu' (fun _ hz => (hv _ hz).1)⟩
  refine hM.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ ht',mul_assoc,mul_comm _ t]
  exact mul_le_mul_of_nonneg_left hmin (by positivity)

/-- Quadratic comparison on the graph over the full footprint. -/
theorem base_barrier (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap (Real.tan θ) u) (hs : Smooth (Real.tan θ) u) (he : EvenOn (Real.tan θ) u)
    (hr : 0 < r) (hf : ∀ y ∈ frontier (footprint (Real.tan θ) u), r ≤ ‖y‖) (ht : 0 < t)
    (hb : ∀ x ∈ disk n (Real.tan θ), t^k * sigma k u x ≤ (n.choose k:ℝ)) :
    t/2 * r^2 ≤ u 0 := by
  have hn : 0 < n := by omega
  have hx := zero_mem_disk n hθ.tan_pos.le
  obtain ⟨G,hG⟩ := (hu.potential hs).inverse
  have hg := hu.graph_dual hn hθ hs hG
  have hd : ∀ y ∈ interior (footprint (Real.tan θ) u),
      t^n ≤ (Hess (legendre u G) y).det := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := interior_subset hy
    exact (Rotation.lower_graph hk hkn hu hs hG hx ht (hb _ hx)).2
  have hh := Rotation.comparison hn hg.potential hf hr.le hg.boundary ht hd
    (show gradient u 0 ∈ footprint (Real.tan θ) u from mem_image_of_mem _ hx)
  have hm : IsMinOn u (disk n (Real.tan θ)) 0 := fun _ hx => hu.pole_min he hx
  have hz : gradient u 0 = 0 := by
    rw [gradient,(hm.isLocalMin (closedBall_mem_nhds _ hθ.tan_pos)).fderiv_eq_zero,map_zero]
  rw [hG.legendre_value hx,height_zero,hz,norm_zero] at hh
  linarith

end CapillaryCurvature
