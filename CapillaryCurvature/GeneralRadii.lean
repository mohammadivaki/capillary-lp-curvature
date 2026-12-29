import CapillaryCurvature.GeneralLinearized

/-! # Evaluation in the principal radii of the support function -/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate Matrix Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature

open Interior

variable {n : ℕ} {R k p : ℝ} {u φ : E n → ℝ} {x : E n}
    {V : Fin n → E n} {d : Fin n → ℝ}

namespace CurvatureFunction

variable (F : CurvatureFunction n k)

def onRadii (d : Fin n → ℝ) := F.eval (diagonal d,1)

private theorem unit_frame {J P : Mat n} (he : Jᵀ * P * J = 1) : IsUnit J := by
  have hh : IsUnit ((Jᵀ * P).det * J.det) := by
    rw [← det_mul, he, det_one]
    exact isUnit_one
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hh)

private def columns (V : Fin n → E n) : Mat n := Matrix.of fun i j ↦ V j i

private theorem columns_form (V : Fin n → E n) (H : Mat n) (i j : Fin n) :
    ((columns V)ᵀ * H * columns V) i j = form H (V j) (V i) := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  rfl

theorem symmetric (hd : ∀ i, 0 < d i) (σ : Equiv.Perm (Fin n)) :
    F.onRadii (d ∘ σ) = F.onRadii d := by
  let V (i : Fin n) := e (σ i)
  have he (H : Mat n) (i j : Fin n) : form H (V j) (V i) = H (σ i) (σ j) := by
    simp [V, form, e, Matrix.mulVec, dotProduct]
  have hp : (columns V)ᵀ * (1 : Mat n) * columns V = 1 := by
    ext i j
    simp only [columns_form, he, Matrix.one_apply, σ.injective.eq_iff]
  have hh : (columns V)ᵀ * diagonal d * columns V = diagonal (d ∘ σ) := by
    ext i j
    simp only [columns_form, he, diagonal_apply, σ.injective.eq_iff, Function.comp_apply]
  have hf := F.invariant (PosDef.diagonal hd) PosDef.one (unit_frame hp)
  rwa [hp, hh] at hf

/-- In a spherical orthonormal frame of principal directions the pair
of chart Hessians evaluates to F on the principal radii. -/
theorem eval_eq_onRadii (hh : (Hess u x).PosDef) (ho : Ortho x V)
    (hr : ∀ i, act (Hess u x) (V i) = d i • act (Hess w x) (V i)) :
    F.eval (Hess u x,Hess w x) = F.onRadii d := by
  let J := (Real.sqrt (w x))⁻¹ • columns V
  have hJ (H : Mat n) (i j : Fin n) :
      (Jᵀ * H * J) i j = form H (V j) (V i) / w x := by
    rw [show J = _ from rfl, transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← pow_two, inv_pow, Real.sq_sqrt (w_pos x).le,
      Matrix.smul_apply, smul_eq_mul, columns_form, inv_mul_eq_div]
  have hg (i j : Fin n) :
      form (Hess w x) (V j) (V i) / w x = if i = j then 1 else 0 := by
    rw [form_Hess (w_cd2 x), ← metric_eq, ho j i]
    simp only [eq_comm]
  have hp : Jᵀ * Hess w x * J = 1 := by
    ext i j
    rw [hJ, hg, Matrix.one_apply]
  have ht : Jᵀ * Hess u x * J = diagonal d := by
    ext i j
    rw [hJ, ← inner_act, hr j, real_inner_smul_left, inner_act, mul_div_assoc, hg, diagonal_apply]
    by_cases h : i = j <;> simp [h]
  have hf := F.invariant hh (Hess_w_pos x) (unit_frame hp)
  rw [hp, ht] at hf
  exact hf.symm

end CurvatureFunction

/-- An equivalent spectral formulation of the equation. -/
theorem generalSolution_iff_onRadii {F : CurvatureFunction n k}
    (hu : Cap R u) (hp : Positive R u) :
    GeneralSolution R p F φ u ↔ ∀ x ∈ disk n R,
      ∀ (V : Fin n → E n) (d : Fin n → ℝ), Ortho x V → (∀ i, 0 < d i) →
        (∀ i, act (Hess u x) (V i) = d i • act (Hess w x) (V i)) →
        F.onRadii d = rhs p φ u x := by
  constructor
  · intro h x hx V d ho _ hr
    rw [← F.eval_eq_onRadii (hu.Hess_posDef hx) ho hr, h.eqn x hx]
  · intro h
    refine ⟨hu,hp,?_⟩
    intro x hx
    obtain ⟨V,d,ho,hpos,hr⟩ := principal_frame (hu.Hess_posDef hx)
    rw [F.eval_eq_onRadii (hu.Hess_posDef hx) ho hr, h x hx V d ho hpos hr]

end CapillaryCurvature
