module

public import CapillaryCurvature.InteriorJet

/-! # The interior calculation of Lemma 3.1, equations (3.5)–(3.8)

We divide (3.8) and the differentiated equation by s = u ℓ. The
contractions below are in the frame used by the paper. Neither the Cauchy
estimate nor the final summation presupposes strict ellipticity.
-/

@[expose] public noncomputable section

namespace CapillaryCurvature.Interior

variable {n : ℕ} {J : Jet n} {k p γ : ℝ}

private theorem div_sum (f : Fin n → ℝ) (x : ℝ) :
    (∑ i, f i) / x = ∑ i, f i / x := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

namespace Jet

/-- The diagonal of τ divided by s. -/
def eulerTerm (J : Jet n) (i : Fin n) : ℝ := J.tau i / (J.u * J.ell)

/-- Contract ∇τ/s with ∇u/u in its last index. -/
def pdeTerm (J : Jet n) (i : Fin n) : ℝ :=
  ∑ m, J.a m * (J.dtau i m / (J.u * J.ell))

/-- The third derivatives in (3.6), contracted against ∇u and divided by u². -/
def third (J : Jet n) (i : Fin n) : ℝ :=
  (∑ m, J.du m * J.D m i i) / J.u ^ 2

theorem Q_eq (J : Jet n) : J.Q = J.gradSq / J.u ^ 2 := by
  simp only [Q, a, gradSq, div_pow, div_sum]

end Jet

namespace Conditions

theorem gradSq_pos (h : Conditions J k p γ) : 0 < J.gradSq := by
  have hp := h.Q_pos
  rw [Jet.Q_eq] at hp
  exact pos_of_mul_pos_left (by simpa [div_eq_mul_inv] using hp :
    0 < J.gradSq * (J.u ^ 2)⁻¹) (inv_nonneg.mpr (sq_nonneg _))

/-- The Euler contraction in (3.7). -/
theorem sum_eulerTerm (h : Conditions J k p γ) :
    (∑ i, J.F i * J.eulerTerm i) = k * J.W := by
  have hu := h.u_pos.ne'
  have he := h.ell_pos.ne'
  simp only [Jet.eulerTerm, ← mul_div_assoc, ← div_sum, h.euler]
  field_simp

/-- The contraction of the differentiated PDE before commuting derivatives. -/
theorem sum_pdeTerm (h : Conditions J k p γ) :
    (∑ i, J.F i * J.pdeTerm i) =
      J.W * ((p - 1) * (J.Q + J.R) + J.T) := by
  have hu := h.u_pos.ne'
  have he := h.ell_pos.ne'
  simp only [Jet.pdeTerm, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold Jet.Q Jet.R Jet.T
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [mul_left_comm (J.F _) (J.a m), ← Finset.mul_sum, ← mul_div_assoc,
    ← div_sum, h.pde_deriv m]
  unfold Jet.a Jet.b Jet.c
  field_simp

theorem eulerTerm_eq (h : Conditions J k p γ) (i : Fin n) :
    J.eulerTerm i = J.H i i / J.u + 2 * J.a i * J.b i + 1 / J.ell := by
  have hu := h.u_pos.ne'
  have he := h.ell_pos.ne'
  unfold Jet.eulerTerm Jet.tau Jet.a Jet.b
  field_simp

/-- Commute the third derivatives in a single summand via Codazzi. -/
theorem dtau_summand (h : Conditions J k p γ) (i m : Fin n) :
    J.a m * (J.dtau i m / (J.u * J.ell)) =
      (J.du m * J.D m i i) / J.u ^ 2 +
      (J.a m * J.b m) * (J.H i i / J.u) +
      (J.du m * J.H m i / J.u ^ 2) * (2 * J.b i) +
      J.a m ^ 2 * (1 / J.ell - 1) +
      (if i = m then J.a i ^ 2 * (2 / J.ell - 1) else 0) := by
  have hu := h.u_pos.ne'
  have he := h.ell_pos.ne'
  unfold Jet.dtau Jet.a Jet.b
  rw [h.codazzi i m, h.symm i m]
  split <;> rename_i hm
  · subst m
    field_simp
    ring
  · field_simp
    ring

/-- Equation (3.5) in the normalization of the differentiated PDE. -/
theorem contraction_eq (h : Conditions J k p γ) (i : Fin n) :
    (∑ m, J.du m * J.H m i) / J.u ^ 2 =
    J.Q * (γ * J.a i - (2 - γ) * J.b i) / 2 := by
  have hf : J.dlogGradSq i = γ * J.a i - (2 - γ) * J.b i := by
    linarith only [h.first i]
  rw [← hf, Jet.Q_eq, Jet.dlogGradSq]
  have hg := h.gradSq_pos.ne'
  have hu := h.u_pos.ne'
  field_simp

/-- Express the contracted derivative of τ in terms of uₘᵢᵢ. -/
theorem pdeTerm_eq (h : Conditions J k p γ) (i : Fin n) :
    J.pdeTerm i = J.third i + J.R * (J.H i i / J.u) +
      J.Q * (γ * J.a i - (2 - γ) * J.b i) / 2 * (2 * J.b i) +
      J.Q * (1 / J.ell - 1) + J.a i ^ 2 * (2 / J.ell - 1) := by
  unfold Jet.pdeTerm
  simp_rw [h.dtau_summand i]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← div_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, h.contraction_eq i]
  rfl

/-- The Cauchy–Schwarz inequality in one column of the Hessian. -/
theorem column_cauchy (h : Conditions J k p γ) (i : Fin n) :
    J.dlogGradSq i ^ 2 / 2 ≤ 2 * (∑ m, J.H m i ^ 2) / J.gradSq := by
  have hg := h.gradSq_pos
  have hc : (∑ m, J.du m * J.H m i) ^ 2 ≤ J.gradSq * (∑ m, J.H m i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ J.du (fun m ↦ J.H m i)
  unfold Jet.dlogGradSq
  field_simp
  linarith only [hc]

/-- Substitute (3.5) into (3.6), keeping the diagonal estimate after
the Cauchy–Schwarz inequality and before the F-contraction. -/
theorem log_hessian (h : Conditions J k p γ) (i : Fin n) :
    2 * J.third i / J.Q - (γ * J.a i - (2 - γ) * J.b i) ^ 2 / 2 +
      (2 - γ) * ((1 - J.ell) / J.ell - J.b i ^ 2) -
      γ * (J.H i i / J.u - J.a i ^ 2) ≤ 0 := by
  have hd : γ * J.a i - (2 - γ) * J.b i = J.dlogGradSq i := by
    linarith only [h.first i]
  have hD : 2 * J.third i / J.Q = 2 * (∑ m, J.du m * J.D m i i) / J.gradSq := by
    have hu := h.u_pos.ne'
    have hg := h.gradSq_pos.ne'
    rw [Jet.third, Jet.Q_eq]
    field_simp
  have hs := h.second i
  rw [Jet.ddlogPsi, Finset.sum_add_distrib, mul_add, add_div] at hs
  rw [hd, hD]
  linarith only [hs, h.column_cauchy i]

/-- Collect the trace and gradient terms from the interior calculation. -/
theorem diagonal (h : Conditions J k p γ) (i : Fin n) :
    γ + 2 * J.R / (J.ell * J.Q) +
      (4 * J.R / J.Q + (2 - γ) * γ) * J.a i * J.b i +
      ((2 - γ) - (2 - γ) ^ 2 / 2) * J.b i ^ 2 +
      (γ - γ ^ 2 / 2 - 2 * (2 - J.ell) / (J.ell * J.Q)) * J.a i ^ 2 +
      (2 / J.Q) * J.pdeTerm i - (γ + 2 * J.R / J.Q) * J.eulerTerm i ≤ 0 := by
  rw [h.eulerTerm_eq i, h.pdeTerm_eq i]
  have he := h.ell_pos.ne'
  have hq := h.Q_pos.ne'
  convert h.log_hessian i using 1
  field_simp
  ring

end Conditions

/-- Lemma 3.1, interior inequality after the Cauchy–Schwarz inequality.
The signed contractions R and T enter the final scalar estimates. -/
theorem interior_bound (h : Conditions J k p γ) :
    J.W * (2 * (p - 1) - k * γ + 2 * J.T / J.Q + 2 * (p - 1 - k) * J.R / J.Q) +
      (∑ i, J.F i * (γ + 2 * J.R / (J.ell * J.Q) +
        (4 * J.R / J.Q + (2 - γ) * γ) * J.a i * J.b i +
        ((2 - γ) - (2 - γ) ^ 2 / 2) * J.b i ^ 2 +
        (γ - γ ^ 2 / 2 - 2 * (2 - J.ell) / (J.ell * J.Q)) * J.a i ^ 2)) ≤ 0 := by
  have hs := Finset.sum_nonpos (s := Finset.univ)
    (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (h.F_nonneg i) (h.diagonal i))
  have fact : ∀ i (x : ℝ), J.F i *
      (x + (2 / J.Q) * J.pdeTerm i - (γ + 2 * J.R / J.Q) * J.eulerTerm i) =
      J.F i * x + (2 / J.Q) * (J.F i * J.pdeTerm i) -
        (γ + 2 * J.R / J.Q) * (J.F i * J.eulerTerm i) := by
    intros
    ring
  simp only [fact, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    h.sum_pdeTerm, h.sum_eulerTerm] at hs
  rw [show J.W * (2 * (p - 1) - k * γ + 2 * J.T / J.Q + 2 * (p - 1 - k) * J.R / J.Q) =
    (2 / J.Q) * (J.W * ((p - 1) * (J.Q + J.R) + J.T)) -
      (γ + 2 * J.R / J.Q) * (k * J.W) from by
        have hq := h.Q_pos.ne'
        field_simp
        ring]
  linarith only [hs]

end CapillaryCurvature.Interior

