import CapillaryCurvature.InteriorGradient
import CapillaryCurvature.Boundary

/-! # Interior critical point tests for log Ψ -/

noncomputable section

open CapillaryLp CapillaryLp.RankEquation CapillaryLp.TraceEstimate Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature.Interior

variable {n : ℕ} {R γ W : ℝ} {u φ : E n → ℝ} {x : E n} {V : Fin n → E n} {F : Fin n → ℝ}


/-- Derivative of log Ψ at y in the fixed chart direction v. -/
def logPsiDeriv (R γ : ℝ) (u : E n → ℝ) (y v : E n) :=
  fderiv ℝ (gradSq u) y v / gradSq u y +
    (2-γ) * (fderiv ℝ (ell R) y v / ell R y) - γ * (fderiv ℝ u y v / u y)

theorem logPsi_line (hR : 0 < R) (hu : ContDiffAt ℝ 2 u x) (hup : 0 < u x)
    (hg : 0 < gradSq u x) (hm : IsLocalMax (psi R γ u) x) (v : E n) :
    IsLocalMax (fun t : ℝ ↦ Real.log (psi R γ u (x + t • v))) 0 ∧
    ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ ↦ Real.log (psi R γ u (x + s • v)))
      (logPsiDeriv R γ u (x + t • v) v) t := by
  have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (line_deriv x v 0).continuousAt.tendsto
  have hpos : 0 < psi R γ u x :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (ell_pos hR x) _) hg) (Real.rpow_pos_of_pos hup _)
  have he := ht.eventually ((psi_diff hR hu hup γ).continuousAt.eventually (lt_mem_nhds hpos))
  constructor
  · have hm' : ∀ᶠ y in 𝓝 x, psi R γ u y ≤ psi R γ u x := hm
    change ∀ᶠ t : ℝ in 𝓝 0,
      Real.log (psi R γ u (x + t • v)) ≤ Real.log (psi R γ u (x + (0:ℝ) • v))
    simp only [zero_smul,add_zero]
    exact (he.and (ht.eventually hm')).mono fun _ hy ↦ Real.log_le_log hy.1 hy.2
  · filter_upwards [ht.eventually (hu.eventually (by simp)),
      ht.eventually ((cd2_diff hu).continuousAt.eventually (lt_mem_nhds hup)),he]
      with t hc hp hz
    rw [logPsiDeriv, ← log_psi_deriv hR hc hp hz]
    exact along_deriv ((psi_diff hR hc hp γ).log hz.ne')

theorem logPsi_critical (hR : 0 < R) (hu : ContDiffAt ℝ 2 u x) (hup : 0 < u x)
    (hg : 0 < gradSq u x) (hm : IsLocalMax (psi R γ u) x) (v : E n) :
    logPsiDeriv R γ u x v = 0 := by
  obtain ⟨hl,hd⟩ := logPsi_line hR hu hup hg hm v
  simpa only [zero_smul,add_zero] using hl.hasDerivAt_eq_zero hd.self_of_nhds

theorem Ortho.first (ho : Ortho x V) (hR : 0 < R) (hu : ContDiffAt ℝ 3 u x)
    (hup : 0 < u x) (hg : 0 < gradSq u x) (hm : IsLocalMax (psi R γ u) x)
    (φ : E n → ℝ) (W : ℝ) (F : Fin n → ℝ) (i : Fin n) :
    let J := ofChart R u φ x V W F
    J.dlogGradSq i + (2 - γ) * J.b i - γ * J.a i = 0 := by
  simp only [Jet.dlogGradSq, Jet.a, Jet.b, Jet.gradSq, ofChart, ho.parseval]
  rw [← ho.gradSq_first (cd3_to2 hu)]
  exact logPsi_critical hR (cd3_to2 hu) hup hg hm (V i)

/-- The second logarithmic derivative on a chart line with the connection term retained. -/
theorem dlog_line {v c : E n} {z : ℝ} (hf : DifferentiableAt ℝ u x) (hp : 0 < u x)
    (h₂ : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (x + t • v) v) (z + fderiv ℝ u x c) 0) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (x + t • v) v / u (x + t • v))
      (z / u x - (fderiv ℝ u x v / u x)^2 + fderiv ℝ u x c / u x) 0 := by
  have hh := h₂.fun_div (fderiv_line hf v) (by simp [hp.ne'])
  simp only [zero_smul,add_zero] at hh
  convert hh using 1
  field_simp
  ring

theorem hess_dlog_line (hu : ContDiffAt ℝ 2 u x) (hp : 0 < u x) (v : E n) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (x + t • v) v / u (x + t • v))
      (covHess u x v v / u x - (fderiv ℝ u x v / u x)^2 +
        fderiv ℝ u x (connection x v v) / u x) 0 := by
  apply dlog_line (cd2_diff hu) hp
  rw [covHess, sub_add_cancel]
  exact D2_line (cd2_diffD hu) v v

theorem Ortho.dlogPsiDeriv (ho : Ortho x V) (hR : 0 < R) (hu : ContDiffAt ℝ 3 u x)
    (hup : 0 < u x) (hg : 0 < gradSq u x) (γ : ℝ)
    (φ : E n → ℝ) (W : ℝ) (F : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ logPsiDeriv R γ u (x + t • V i) (V i))
      ((ofChart R u φ x V W F).ddlogPsi γ i +
        logPsiDeriv R γ u x (connection x (V i) (V i))) 0 := by
  have hc := cd3_to2 hu
  have hd := dlog_line (gradSq_diff hc) hg (ho.gradSq_second hu (V i))
  have hl := hess_dlog_line (ell_cd2 R x) (ell_pos hR x) (V i)
  rw [covHess_ell, ho i i, ite_eq_left rfl, mul_one] at hl
  have hh := (hd.fun_add (hl.const_mul (2-γ))).fun_sub ((hess_dlog_line hc hup (V i)).const_mul γ)
  simp only [logPsiDeriv, Jet.ddlogPsi, Jet.dlogGradSq, Jet.a, Jet.b, Jet.gradSq,
    ofChart, ho.parseval]
  rw [← ho.gradSq_first hc (V i)]
  convert hh using 1
  ring

/-- The extra chart acceleration contracts against the first variation and vanishes. -/
theorem Ortho.second (ho : Ortho x V) (hR : 0 < R) (hu : ContDiffAt ℝ 3 u x)
    (hup : 0 < u x) (hg : 0 < gradSq u x) (hm : IsLocalMax (psi R γ u) x)
    (φ : E n → ℝ) (W : ℝ) (F : Fin n → ℝ) (i : Fin n) :
    (ofChart R u φ x V W F).ddlogPsi γ i ≤ 0 := by
  obtain ⟨hl,hd⟩ := logPsi_line hR (cd3_to2 hu) hup hg hm (V i)
  have he := logPsi_critical hR (cd3_to2 hu) hup hg hm
  have hh := ho.dlogPsiDeriv hR hu hup hg γ φ W F i
  rw [he _, add_zero] at hh
  apply neg_nonneg.mp
  apply second_nonneg_right
    (f := fun t : ℝ ↦ -Real.log (psi R γ u (x + t • V i))) hh.neg
  · simp [he]
  · exact hd.mono fun _ hy ↦ hy.neg
  · have hm' : ∀ᶠ t : ℝ in 𝓝 0,
        Real.log (psi R γ u (x + t • V i)) ≤ Real.log (psi R γ u (x + (0:ℝ) • V i)) := hl
    exact (hm'.filter_mono nhdsWithin_le_nhds).mono fun _ hy ↦ neg_le_neg hy

end CapillaryCurvature.Interior
