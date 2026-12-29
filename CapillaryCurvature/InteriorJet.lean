module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Interior maximum in Hu–Ivaki, Lemma 3.1

Components refer to an orthonormal frame diagonalizing the radii tensor.
The third index of D is the differentiating direction. The positive scalar
W denotes s^(p-2) φ, so the value of the curvature function is u ℓ W.
The matrix of the linearization has diagonal entries F i.
-/

@[expose] public noncomputable section

namespace CapillaryCurvature.Interior

structure Jet (n : ℕ) where
  u : ℝ
  ell : ℝ
  phi : ℝ
  W : ℝ
  du : Fin n → ℝ
  dell : Fin n → ℝ
  dphi : Fin n → ℝ
  F : Fin n → ℝ
  H : Fin n → Fin n → ℝ
  D : Fin n → Fin n → Fin n → ℝ

variable {n : ℕ}

namespace Jet

variable (J : Jet n)

/-- Logarithmic derivatives and their three contractions in the proof. -/
def a (i : Fin n) : ℝ := J.du i / J.u
def b (i : Fin n) : ℝ := J.dell i / J.ell
def c (i : Fin n) : ℝ := J.dphi i / J.phi
def Q : ℝ := ∑ i, J.a i ^ 2
def R : ℝ := ∑ i, J.a i * J.b i
def T : ℝ := ∑ i, J.a i * J.c i

def gradSq : ℝ := ∑ i, J.du i ^ 2

/-- The diagonal of (3.8) and its first derivatives,
using ℓᵢₘ = (1-ℓ) δᵢₘ. -/
def tau (i : Fin n) : ℝ := J.ell * J.H i i + 2 * J.du i * J.dell i + J.u

def dtau (i m : Fin n) : ℝ :=
  J.dell m * J.H i i + J.ell * J.D i i m + 2 * J.H i m * J.dell i +
  2 * J.du i * (if i = m then 1 - J.ell else 0) + J.du m

/-- First derivative of log |∇u|². -/
def dlogGradSq (i : Fin n) : ℝ :=
  2 * (∑ m, J.du m * J.H m i) / J.gradSq

/-- Diagonal of the Hessian of log Ψ before applying (3.5). -/
def ddlogPsi (γ : ℝ) (i : Fin n) : ℝ :=
  2 * (∑ m, (J.du m * J.D m i i + J.H m i ^ 2)) / J.gradSq -
  J.dlogGradSq i ^ 2 +
  (2 - γ) * ((1 - J.ell) / J.ell - J.b i ^ 2) -
  γ * (J.H i i / J.u - J.a i ^ 2)

end Jet

/-- Pointwise hypotheses from the interior case of Lemma 3.1.
Nonnegativity of the diagonal linearization is explicit since contraction
of the second derivative test uses ellipticity. -/
structure Conditions (J : Jet n) (k p γ : ℝ) : Prop where
  u_pos : 0 < J.u
  ell_pos : 0 < J.ell
  phi_pos : 0 < J.phi
  W_pos : 0 < J.W
  F_nonneg : ∀ i, 0 ≤ J.F i
  Q_pos : 0 < J.Q
  symm : ∀ i m, J.H i m = J.H m i
  codazzi : ∀ i m, J.D m i i = J.D i i m + J.du m - (if i = m then J.du i else 0)
  first : ∀ i, J.dlogGradSq i + (2 - γ) * J.b i - γ * J.a i = 0
  second : ∀ i, J.ddlogPsi γ i ≤ 0
  euler : (∑ i, J.F i * J.tau i) = k * (J.u * J.ell * J.W)
  pde_deriv : ∀ m, (∑ i, J.F i * J.dtau i m) =
    (p - 1) * J.W * (J.du m * J.ell + J.u * J.dell m) +
    J.u * J.ell * J.W * (J.dphi m / J.phi)

end CapillaryCurvature.Interior

