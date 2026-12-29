import CapillaryCurvature.InteriorChart

/-! # Expansion in a spherical orthonormal frame -/

noncomputable section

open CapillaryLp CapillaryLp.RankEquation CapillaryLp.TraceEstimate Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature.Interior

variable {n : ℕ} {R γ W : ℝ} {u φ : E n → ℝ} {x : E n} {V : Fin n → E n} {F : Fin n → ℝ}

theorem metric_symm (x a b : E n) : metric x a b = metric x b a := by
  rw [metric_eq, metric_eq, D2_w, D2_w, real_inner_comm a b, mul_comm ⟪x,a⟫]

theorem metric_sum (x : E n) (V : Fin n → E n) (f : Fin n → ℝ) (b : E n) :
    metric x (∑ i, f i • V i) b = ∑ i, f i * metric x (V i) b := by
  simp only [← metric_symm x b, metric_eq, map_sum, map_smul,
    smul_eq_mul, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

namespace Ortho

theorem coord (ho : Ortho x V) (f : Fin n → ℝ) (j : Fin n) :
    metric x (∑ i, f i • V i) (V j) = f j := by
  rw [metric_sum]
  unfold Ortho at ho
  simp [ho, mul_ite]

theorem expand (ho : Ortho x V) (a : E n) :
    (∑ i, metric x a (V i) • V i) = a := by
  let L : (Fin n → ℝ) →ₗ[ℝ] E n :=
    { toFun := fun f ↦ ∑ i, f i • V i
      map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intros
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hL : Function.Injective L := by
    intro f g hfg
    funext j
    exact (ho.coord f j).symm.trans ((congrArg (fun z ↦ metric x z (V j)) hfg).trans (ho.coord g j))
  have hr : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ (E n) := by
    rw [Module.finrank_pi, finrank_euclideanSpace]
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hL a
  rw [← hf]
  change (∑ i, metric x (∑ j, f j • V j) (V i) • V i) = _
  simp only [ho.coord]
  rfl

theorem expand' (ho : Ortho x V) (a : E n) :
    (∑ i, metric x (V i) a • V i) = a := by
  simpa only [metric_symm x a] using ho.expand a

theorem gradient (ho : Ortho x V) (f : E n → ℝ) :
    (∑ i, fderiv ℝ f x (V i) • V i) = sphericalGradient f x := by
  simpa only [gradient_pair] using ho.expand (sphericalGradient f x)

theorem parseval (ho : Ortho x V) (f : E n → ℝ) :
    (∑ i, (fderiv ℝ f x (V i)) ^ 2) = CapillaryCurvature.gradSq f x := by
  rw [CapillaryCurvature.gradSq, gradient_pair, ← ho.gradient f]
  simp only [map_sum, map_smul, smul_eq_mul, pow_two]

theorem Q_eq (ho : Ortho x V) (R : ℝ) (u φ : E n → ℝ) (W : ℝ) (F : Fin n → ℝ) :
    (ofChart R u φ x V W F).Q = CapillaryCurvature.gradSq u x / u x ^ 2 := by
  simp only [Jet.Q, Jet.a, ofChart, div_pow]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ho.parseval]

theorem b_sq (ho : Ortho x V) (R : ℝ) (u φ : E n → ℝ) (W : ℝ) (F : Fin n → ℝ) :
    (∑ i, (ofChart R u φ x V W F).b i ^ 2) =
      CapillaryCurvature.gradSq (ell R) x / ell R x ^ 2 := by
  simp only [Jet.b, ofChart, div_pow]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ho.parseval]

theorem c_sq (ho : Ortho x V) (R : ℝ) (u φ : E n → ℝ) (W : ℝ) (F : Fin n → ℝ) :
    (∑ i, (ofChart R u φ x V W F).c i ^ 2) =
      CapillaryCurvature.gradSq φ x / φ x ^ 2 := by
  simp only [Jet.c, ofChart, div_pow]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ho.parseval]

end Ortho

end CapillaryCurvature.Interior

