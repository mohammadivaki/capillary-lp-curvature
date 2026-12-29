import CapillaryCurvature.Absorption
import CapillaryCurvature.Boundary
import CapillaryCurvature.GradientDefs
import CapillaryCurvature.GradientProduct

/-! # Lemma 3.1. The global estimate from the interior calculation -/

noncomputable section

open CapillaryLp Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature

variable {n : ℕ} {R k p γ L B M : ℝ} {φ v : E n → ℝ}

/-- The bound on the datum needed in the interior calculation. -/
theorem log_gradient_bounded (hφ : Positive R φ)
    (hc : ∀ x ∈ disk n R, ContDiffAt ℝ 1 φ x) :
    ∃ L : ℝ, ∀ x ∈ disk n R, gradSq φ x / φ x ^ 2 ≤ L := by
  have hc' : ContinuousOn φ (disk n R) :=
    fun x hx => (hc x hx).continuousAt.continuousWithinAt
  have hh : ContinuousOn (fun x => gradSq φ x / φ x ^ 2) (disk n R) :=
    (gradSq_continuousOn hc).div (hc'.pow 2) (fun x hx => (sq_pos_of_pos (hφ x hx)).ne')
  obtain ⟨L,hL⟩ := (disk_compact n R).bddAbove_image hh
  exact ⟨L,fun x hx => hL (mem_image_of_mem _ hx)⟩

private theorem model_bounds (n : ℕ) (hR : 0 < R) (L : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ L ≤ B ∧ (∀ x ∈ disk n R, (ell R x)⁻¹ ≤ B) ∧
      (∀ x ∈ disk n R, gradSq (ell R) x / ell R x ^ 2 ≤ B) := by
  have hc : ContinuousOn (ell R) (disk n R) :=
    fun x _ => (ell_cd2 R x).continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := (disk_compact n R).bddAbove_image
    (hc.inv₀ (fun x _ => (ell_pos hR x).ne'))
  obtain ⟨D,hD⟩ := log_gradient_bounded
    (show Positive R (ell R : E n → ℝ) from fun x _ => ell_pos hR x)
    (fun x _ => (ell_cd2 R x).of_le (by norm_num))
  refine ⟨max (max 1 L) (max A D),?_,?_,fun x hx => ?_,fun x hx => ?_⟩
  · exact (le_max_left ..).trans (le_max_left ..)
  · exact (le_max_right ..).trans (le_max_left ..)
  · exact (show (ell R x)⁻¹ ≤ A from hA (mem_image_of_mem _ hx)).trans
      ((le_max_left ..).trans (le_max_right ..))
  · exact (hD x hx).trans ((le_max_right ..).trans (le_max_right ..))

/-- The auxiliary function attains a maximum on the closed cap. A positive
maximum is interior by the conormal derivative computation. -/
private theorem psi_bound (hR : 0 < R) (hγ : 0 < γ) (hγ' : γ < 2)
    (he : ∀ x ∈ disk n R, (ell R x)⁻¹ ≤ B)
    (hb : ∀ x ∈ disk n R, gradSq (ell R) x / ell R x ^ 2 ≤ B)
    (hc : ∀ x ∈ disk n R, gradSq φ x / φ x ^ 2 ≤ B)
    (hL : 0 < L)
    (ht : ∀ J : Interior.Jet n, Interior.Conditions J k p γ →
      J.ell⁻¹ ≤ B → (∑ i, J.b i ^ 2) ≤ B → (∑ i, J.c i ^ 2) ≤ B → J.Q ≤ L)
    (hv : Cap R v) (hp : Positive R v) (hm : IsGreatest (support v '' disk n R) M)
    (hl : LocalEstimate R k p γ φ v) :
    ∀ x ∈ disk n R, psi R γ (ratio R v) x ≤ L * M ^ (2 - γ) := by
  have hu := ratio_positive hR hp
  have hd : ContinuousOn (psi R γ (ratio R v)) (disk n R) := fun x hx =>
    (psi_diff hR (ratio_cd2 hR (hv.reg x hx)) (hu x hx) γ).continuousAt.continuousWithinAt
  obtain ⟨y,hy,hmax⟩ := (disk_compact n R).exists_isMaxOn
    ⟨0,zero_mem_disk n hR.le⟩ hd
  have hs := support_pos hp _ hy
  have hsM : support v y ≤ M := hm.2 (mem_image_of_mem _ hy)
  have hM := hs.trans_le hsM
  intro x hx
  refine (hmax hx).trans ?_
  by_cases hpos : 0 < psi R γ (ratio R v) y
  · have hi : ‖y‖ < R := (mem_disk.mp hy).lt_of_ne
      (fun heq => boundary_exclusion hR hγ hv heq (hu y hy) hpos hmax)
    have hnh : disk n R ∈ 𝓝 y :=
      mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hi)) ball_subset_closedBall
    obtain ⟨J,hJ,hE,hQ,hb',hc'⟩ := hl y hi hpos (hmax.isLocalMax hnh)
    have hle := ht J hJ (hE ▸ he y hy) (hb'.trans_le (hb y hy)) (hc'.trans_le (hc y hy))
    rw [psi_eq_Q γ hR (hu y hy),← hQ]
    exact mul_le_mul hle (Real.rpow_le_rpow hs.le hsM (sub_nonneg.mpr hγ'.le))
      (Real.rpow_pos_of_pos hs _).le hL.le
  · exact (le_of_not_gt hpos).trans (by positivity)

/-- The constant is uniform over all data with the indicated bound on
the squared length of the gradient of log φ. -/
theorem lemma_3_1_uniform_of_local (hR : 0 < R) (hn : 1 ≤ n) (hγ : 0 < γ) (hγ' : γ < 2)
    (hgap : k * γ < 2 * (p - 1)) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ v : E n → ℝ) (M : ℝ),
      (∀ x ∈ disk n R, gradSq φ x / φ x ^ 2 ≤ L) →
      Cap R v → Positive R v → IsGreatest (support v '' disk n R) M →
      LocalEstimate R k p γ φ v → GradientBound R γ C M v := by
  obtain ⟨B,hB,hLB,he,hb⟩ := model_bounds n hR L
  have hB' := lt_of_lt_of_le zero_lt_one hB
  obtain ⟨A,hA,ht⟩ := Interior.absorption hγ hγ' hgap hB
  refine ⟨2 * (A+B),by positivity,?_⟩
  intro φ v M hc hv hp hm hl x hx
  have hΨ := psi_bound hR hγ hγ' he hb (fun y hy => (hc y hy).trans hLB)
    hA ht hv hp hm hl x hx
  have hs := support_pos hp _ hx
  have hsM : support v x ≤ M := hm.2 (mem_image_of_mem _ hx)
  have hE := mul_le_mul (hb x hx) (Real.rpow_le_rpow hs.le hsM (sub_nonneg.mpr hγ'.le))
    (Real.rpow_pos_of_pos hs _).le hB'.le
  rw [← support_gradSq hn (hv.reg x hx),mul_assoc,add_mul]
  exact (support_weighted_bound γ hR (hv.reg x hx) (ratio_positive hR hp x hx)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hΨ hE) (by norm_num))

/-- The global gradient estimate of Lemma 3.1 from the interior calculation
for fixed positive C¹ data. -/
theorem lemma_3_1_of_local (hR : 0 < R) (hn : 1 ≤ n) (hγ : 0 < γ) (hγ' : γ < 2)
    (hgap : k * γ < 2 * (p - 1)) (hφ : Positive R φ)
    (hc : ∀ x ∈ disk n R, ContDiffAt ℝ 1 φ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : E n → ℝ) (M : ℝ),
      Cap R v → Positive R v → IsGreatest (support v '' disk n R) M →
      LocalEstimate R k p γ φ v → GradientBound R γ C M v := by
  obtain ⟨L,hL⟩ := log_gradient_bounded hφ hc
  obtain ⟨C,hC,hh⟩ := lemma_3_1_uniform_of_local hR hn hγ hγ' hgap L
  exact ⟨C,hC,fun v M => hh φ v M hL⟩

end CapillaryCurvature
