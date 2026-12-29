import CapillaryCurvature.General
import CapillaryCurvature.Theorem33

/-! # Equations (3.2) and (3.9) in the round metric of the cap

The variable is the support function s. The differential equation is
assumed only in the open cap. The boundary condition uses the outward
unit conormal. -/
noncomputable section

open CapillaryLp Set Metric
open scoped Matrix Matrix.Norms.Elementwise ContDiff

namespace CapillaryCurvature

variable {n k : ℕ} {θ p γ d : ℝ} {s φ : E n → ℝ} {x : E n}

structure Spherical (θ : ℝ) (s : E n → ℝ) : Prop where
  smooth : Smooth (Real.tan θ) s
  even : EvenOn (Real.tan θ) s
  convex : ∀ x ∈ disk n (Real.tan θ), (tauMat s x).PosDef
  boundary : ∀ x, ‖x‖ = Real.tan θ →
    fderiv ℝ s x (mu (Real.tan θ) x) = Real.cot θ * s x

namespace Spherical

theorem smooth_lift (hs : Spherical θ s) : Smooth (Real.tan θ) (lift s) :=
  fun _ hx => w_smooth.contDiffAt.mul (hs.smooth _ hx)

theorem even_lift (hs : Spherical θ s) : EvenOn (Real.tan θ) (lift s) := by
  intro x hx
  rw [lift,lift,w_neg,hs.even _ hx]

theorem cap (hs : Spherical θ s) (hθ : Acute θ) : Cap (Real.tan θ) (lift s) := by
  refine ⟨hs.smooth_lift.reg,?_,?_⟩
  · intro x hx
    apply posAt_of_pd (hs.smooth_lift.reg _ hx)
    have hh := (hs.convex _ hx).smul (w_pos x)
    rw [tauMat_eq (hs.smooth.reg _ hx),smul_inv_smul₀ (w_pos x).ne'] at hh
    exact hh
  · intro x hx
    have hm := mem_disk.mpr hx.le
    rw [← mu_iff hθ.tan_pos (hs.smooth.reg.diff hm),hs.boundary x hx,
      Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div]

theorem eval (F : CurvatureFunction n d) (hs : Spherical θ s) (hθ : Acute θ)
    (hx : x ∈ disk n (Real.tan θ)) :
    F.eval (tauMat s x,gMat x) = F.eval (Hess (lift s) x,Hess w x) := by
  let r := Real.sqrt (w x)⁻¹
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (inv_pos.mpr (w_pos x))).ne'
  let J : Mat n := r • (1 : Mat n)
  have hj : IsUnit J := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simp [J,hr]
  have h (A : Mat n) : Jᵀ * A * J = (w x)⁻¹ • A := by
    unfold J
    rw [Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,← sq]
    rw [show r^2 = (w x)⁻¹ from Real.sq_sqrt (inv_pos.mpr (w_pos x)).le]
  have he := F.invariant ((hs.cap hθ).Hess_posDef hx) (Hess_w_pos x) hj
  rw [h,h] at he
  rw [tauMat_eq (hs.smooth.reg _ hx),gMat_eq,he]

theorem general (hs : Spherical θ s) (hθ : Acute θ) (hn : 0 < n)
    (hf : Smooth (Real.tan θ) φ) (F : CurvatureFunction n d)
    (he : ∀ x ∈ ball (0 : E n) (Real.tan θ), F.eval (tauMat s x,gMat x) = s x ^ (p-1) * φ x) :
    GeneralSolution (Real.tan θ) p F φ (lift s) := by
  have hu := hs.cap hθ
  have hp : Positive (Real.tan θ) (lift s) := fun _ hx => hu.support_pos hn hθ.tan_pos hs.even_lift hx
  refine ⟨hu,hp,?_⟩
  apply disk_eq_of_ball_eq (f:=fun y => F.eval (Hess (lift s) y,Hess w y))
    (g:=rhs p φ (lift s)) hθ.tan_pos
  · intro y hy
    exact (F.smooth (hu.Hess_posDef hy) (Hess_w_pos y)).continuousAt.comp_continuousWithinAt
      (f:=fun z => (Hess (lift s) z,Hess w z))
      ((hu.reg.Hess_cont y hy).prodMk ((w_reg n (Real.tan θ)).Hess_cont y hy))
  · exact ((support_cont hu.reg).rpow_const (p:=p-1)
      (fun x hx => Or.inl (support_pos hp x hx).ne')).mul hf.reg.cont
  · intro y hy
    dsimp only
    rw [← hs.eval F hθ (ball_subset_closedBall hy),rhs,support_lift,he _ hy]

end Spherical

/-- Lemma 3.1 with the round gradient of s and equation (3.2). -/
theorem lemma_3_1_cap (hθ : Acute θ) (hn : 1 ≤ n) (hd : 0 < d)
    (_hp : 1 < p) (hpd : p < d+1) (hg : 0 < γ) (hg' : γ < 2*(p-1)/d)
    (hφ : Positive (Real.tan θ) φ) (hf : Smooth (Real.tan θ) φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : CurvatureFunction n d) (s : E n → ℝ), Spherical θ s →
      (∀ x ∈ ball (0 : E n) (Real.tan θ), F.eval (tauMat s x,gMat x) = s x ^ (p-1) * φ x) →
      ∀ x ∈ disk n (Real.tan θ), gradSq s x / s x ^ γ ≤
        C * (sSup (s '' disk n (Real.tan θ))) ^ (2 - γ) := by
  obtain ⟨C,hC,h⟩ := lemma_3_1_general hθ.tan_pos hn hd hpd hg hg' hφ hf
  refine ⟨C,hC,?_⟩
  intro F s hs he x hx
  have hh := h F (lift s) (hs.general hθ hn hf F he) hs.smooth_lift x hx
  rw [← support_gradSq hn (hs.smooth_lift.reg _ hx),support_lift] at hh
  exact hh

/-- Theorem 3.3 with the eigenvalues of the spherical tensor in (3.9). -/
theorem theorem_3_3_cap (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hp : 1 < p) (hpk : p < (k:ℝ)+1) (hg : 0 < γ) (hg' : γ < 2*(p-1)/k)
    (hφ : Positive (Real.tan θ) φ) (hf : Smooth (Real.tan θ) φ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s : E n → ℝ) (hs : Spherical θ s),
      (∀ x, ∀ hx : x ∈ ball (0 : E n) (Real.tan θ),
        Matrix.eigenEsymm (raised (gMat x) (tauMat s x))
          (raised_symm _ (hs.convex x (ball_subset_closedBall hx)).isHermitian) k =
            s x ^ (p-1) * φ x) →
      ∀ x ∈ disk n (Real.tan θ), B⁻¹ ≤ s x ∧ s x ≤ B := by
  obtain ⟨B,hB,h⟩ := theorem_3_3 hθ hk hkn hp hpk hg hg' hφ hf
  refine ⟨B,hB,?_⟩
  intro s hs he
  have hu := hs.cap hθ
  have hsol : Solves (Real.tan θ) k p φ (lift s) := by
    apply solves_of_interior (hk.trans hkn) hθ.tan_pos hu hs.even_lift hf.reg.cont
    intro x hx
    rw [← sigma_eigen (hu.reg _ (ball_subset_closedBall hx)) hkn]
    simpa only [support_lift] using he x hx
  simpa only [support_lift,Between] using h (lift s) hsol hs.smooth_lift hs.even_lift

end CapillaryCurvature
