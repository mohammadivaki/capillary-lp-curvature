import CapillaryCurvature.Linearized
import CapillaryCurvature.Gradient
import CapillaryCurvature.InteriorGeometry

/-! # Lemma 3.1 for the capillary curvature problem -/
noncomputable section

open CapillaryLp Set
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature

open Interior
variable {n k : ℕ} {u φ : E n → ℝ} {x : E n} {R p γ j : ℝ}

private theorem factor_rhs (p : ℝ) (φ : E n → ℝ) (hR : 0 < R) (hs : 0 < support u x) :
    rhs p φ u x = ratio R u x * ell R x * (support u x ^ (p-2) * φ x) := by
  have he := congrFun (ratio_mul hR u) x
  change ratio R u x * ell R x = _ at he
  rw [rhs,he,show p-1 = p-2+1 by ring,Real.rpow_add_one hs.ne']
  ring

private theorem factor_D (p : ℝ) (hR : 0 < R) (hu : ContDiffAt ℝ 2 u x)
    (hs : 0 < support u x) (hf : DifferentiableAt ℝ φ x) (hp : 0 < φ x) (v : E n) :
    fderiv ℝ (rhs p φ u) x v =
      (p-1) * (support u x ^ (p-2) * φ x) *
        (fderiv ℝ (ratio R u) x v * ell R x + ratio R u x * fderiv ℝ (ell R) x v) +
      (ratio R u x * ell R x * (support u x ^ (p-2) * φ x)) * (fderiv ℝ φ x v / φ x) := by
  have he := fderiv_fun_mul (cd2_diff (ratio_cd2 hR hu)) (cd2_diff (ell_cd2 R x))
  rw [ratio_mul hR] at he
  rw [rhs_D p hu hs hf,← factor_rhs p φ hR hs,rhs,he]
  simp
  field_simp
  ring

theorem Linearized.at_max (h : Linearized R j p φ u) (hR : 0 < R)
    (hu : Smooth R u) (hp : Positive R u) (hf : Smooth R φ) (hφ : Positive R φ) :
    LocalEstimate R j p γ φ u := by
  intro x hx hψ hm
  obtain ⟨V,F,ho,hF,he,hd⟩ := h x hx
  have hx' := mem_disk.mpr hx.le
  have hs := support_pos hp _ hx'
  have hr := ratio_positive hR hp _ hx'
  have he' := ell_pos hR x
  have hh : ContDiffAt ℝ 3 (support u) x :=
    ((hu _ hx').of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).div (w_cd3 x) (w_pos x).ne'
  have hc : ContDiffAt ℝ 3 (ratio R u) x := hh.div (ell_reg R x) he'.ne'
  have hg := gradSq_pos_of_psi_pos hR hr hψ
  let W := support u x ^ (p-2) * φ x
  have hw : 0 < W := mul_pos (Real.rpow_pos_of_pos hs _) (hφ _ hx')
  refine ⟨ofChart R (ratio R u) φ x V W F, ?_, rfl, ho.Q_eq .., ho.b_sq .., ho.c_sq ..⟩
  refine ⟨hr,he',hφ _ hx',hw,hF,?_,fun i m => hess_symm (cd3_to2 hc) (V i) (V m),
    ho.codazzi hc,ho.first hR hc hr hg hm φ W F,ho.second hR hc hr hg hm φ W F,?_,?_⟩
  · rw [ho.Q_eq]
    exact div_pos hg (sq_pos_of_pos hr)
  · simp only [ho.tau_eq R (cd3_to2 hc),ratio_mul hR]
    simp only [ofChart]
    rw [he,factor_rhs p φ hR hs]
  · intro m
    simp only [ho.dtau_eq R hc,ratio_mul hR]
    simp only [ofChart]
    rw [hd,factor_D p hR (hu.reg _ hx') hs ((hf _ hx').differentiableAt (by simp)) (hφ _ hx')]

theorem gamma_lt_two (hk : 1 ≤ k) (hpk : p < (k : ℝ)+1)
    (hg : γ < 2*(p-1)/k) : γ < 2 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  exact hg.trans ((div_lt_iff₀ hk').mpr (by linarith))

/-- Uniform in the datum and the elliptic curvature operator. The only
operator identities used are Euler's identity and the chain rule. -/
theorem lemma_3_1_uniform (hR : 0 < R) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hpk : p < (k:ℝ)+1) (hg : 0 < γ) (hg' : γ < 2*(p-1)/k) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ u : E n → ℝ) (M : ℝ),
      Positive R φ → Smooth R φ → (∀ x ∈ disk n R, gradSq φ x / φ x ^ 2 ≤ L) →
      Cap R u → Positive R u → Smooth R u → IsGreatest (support u '' disk n R) M →
      Linearized R k p φ u → GradientBound R γ C M u := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hgap := (lt_div_iff₀ hk').mp hg'
  rw [mul_comm] at hgap
  obtain ⟨C,hC,h⟩ := lemma_3_1_uniform_of_local hR hn hg (gamma_lt_two hk hpk hg') hgap L
  refine ⟨C,hC,?_⟩
  intro φ u M hφ hf hL hu hp hs hm hF
  exact h φ u M hL hu hp hm (hF.at_max hR hs hp hf hφ)

theorem maximum (hR : 0 < R) (hu : Cap R u) :
    IsGreatest (support u '' disk n R) (sSup (support u '' disk n R)) := by
  obtain ⟨x,hx,hm⟩ := (disk_compact n R).exists_isMaxOn
    ⟨0,mem_disk.mpr (by simpa using hR.le)⟩ (support_cont hu.reg)
  have he : IsGreatest (support u '' disk n R) (support u x) :=
    ⟨mem_image_of_mem _ hx,by rintro _ ⟨y,hy,rfl⟩; exact hm hy⟩
  rw [he.csSup_eq]
  exact he

/-- Lemma 3.1 for the equation of Theorem 1.1. No symmetry of the
solution and no additional restriction on the angle are needed. -/
theorem lemma_3_1 (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hpk : p < (k:ℝ)+1) (hg : 0 < γ) (hg' : γ < 2*(p-1)/k)
    (hφ : Positive R φ) (hf : Smooth R φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, Solution R k p φ u → Smooth R u →
      GradientBound R γ C (sSup (support u '' disk n R)) u := by
  obtain ⟨L,hL⟩ := log_gradient_bounded hφ (fun x hx => (hf _ hx).of_le (by simp))
  obtain ⟨C,hC,h⟩ := lemma_3_1_uniform hR (n:=n) (by omega) hk hpk hg hg' L
  refine ⟨C,hC,?_⟩
  intro u hu hs
  exact h φ u _ hφ hf hL hu.cap hu.pos hs (maximum hR hu.cap)
    (hu.linearized hR hkn hs hf hφ)

end CapillaryCurvature
