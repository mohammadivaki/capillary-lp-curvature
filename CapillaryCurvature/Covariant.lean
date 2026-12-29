import CapillaryCurvature.Linear
import CapillaryCurvature.Contraction
import CapillaryLp.CapConnection
import CapillaryLp.RimSpherical

/-! # The change of metric in the differentiated quotient -/
noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Interior

variable {n k : ℕ} {u : E n → ℝ} {x a : E n} {t r : ℝ} {H : Mat n}

private theorem background (x a v : E n) :
    D3 w x v a a +
      (fderiv ℝ w x v * D2 w x a a + fderiv ℝ w x a * D2 w x v a +
        fderiv ℝ w x a * D2 w x a v) / w x = 0 := by
  have hw := w_pos x
  have hd := (fderiv_line (D2_diff_pair (w_cd3 x) a a) v).div
    (fderiv_line (w_diff x) v) (by simpa using hw.ne')
  have he := Wide.connection_metric x v a a
  simp only [metric_eq] at he
  have hm := hd.unique he
  simp [D_pair (w_cd3 x),connection] at hm
  field_simp at hm ⊢
  linarith only [hm]

theorem covariant_D (hc : ContDiffAt ℝ 3 u x)
    (hr : act (Hess u x) a = r • act (Hess w x) a) (v : E n) :
    w x * covTau (support u) x v a a =
      form (fderiv ℝ (Hess u) x v) a a - r * form (fderiv ℝ (Hess w) x v) a a := by
  have he (b : E n) : D2 u x a b = r * D2 w x a b := by
    rw [← form_Hess (cd3_to2 hc),← inner_act,hr,real_inner_smul_left,inner_act,
      form_Hess (w_cd2 x)]
  rw [covTau_chart hc,form_D_Hess hc,form_D_Hess (w_cd3 x),
    (hc.isSymmSndFDerivAt (by norm_num)).eq v a,
    he a,he v]
  have hb := background x a v
  rw [((w_cd3 x).isSymmSndFDerivAt (by norm_num)).eq v a] at hb
  linear_combination r * hb

open Ortho
variable {V : Fin n → E n} {d : Fin n → ℝ}

def weight (k : ℕ) (t : ℝ) (H : Mat n) (x a : E n) :=
  A k t H (Hess w x) (outer (dual x a) (dual x a))

theorem link_dual (hk : k ≤ n) (hh : H.PosDef)
    (he : md n H (Hess w x) = t * md (n-k) H (Hess w x))
    (hr : act H a = r • act (Hess w x) a) (b : E n) :
    r * A k t H (Hess w x) (symOuter (dual x a) b) =
      B k t H (Hess w x) (symOuter (dual x a) b) := by
  rw [dual,symOuter_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm,
    AB_link hk hh.isHermitian (Hess_w_pos x).isHermitian he hr]

theorem link_weight (hk : k ≤ n) (hh : H.PosDef)
    (he : md n H (Hess w x) = t * md (n-k) H (Hess w x))
    (hr : act H a = r • act (Hess w x) a) :
    B k t H (Hess w x) (outer (dual x a) (dual x a)) = r * weight k t H x a := by
  have hh' := link_dual hk hh he hr (dual x a)
  rw [symOuter,map_add,map_add] at hh'
  unfold weight
  linarith only [hh']

theorem weight_nonneg (hk : k ≤ n) (hh : H.PosDef) (ht : 0 ≤ t)
    (he : md n H (Hess w x) = t * md (n-k) H (Hess w x))
    (hr : act H a = r • act (Hess w x) a) (hp : 0 < r) :
    0 ≤ weight k t H x a := by
  apply nonneg_of_mul_nonneg_right _ hp
  rw [← link_weight hk hh he hr]
  exact B_nonneg ht hh (Hess_w_pos x) _

theorem A_zero (hk : k < n) (hh : H.PosDef)
    (hr : act H a = r • act (Hess w x) a) (b : E n) (hb : ⟪b,a⟫ = 0) :
    A k t H (Hess w x) (symOuter (dual x a) b) = 0 := by
  rw [dual,symOuter_smul,map_smul,smul_eq_mul,
    A_cross hk hh.isHermitian (Hess_w_pos x).isHermitian hr hb,mul_zero]

theorem contract_derivative (hk : k < n) (hh : (Hess u x).PosDef)
    (hu : ContDiffAt ℝ 3 u x) (ho : Ortho x V)
    (he : md n (Hess u x) (Hess w x) = t * md (n-k) (Hess u x) (Hess w x))
    (hr : ∀ i, act (Hess u x) (V i) = d i • act (Hess w x) (V i)) (v : E n) :
    A k t (Hess u x) (Hess w x) (fderiv ℝ (Hess u) x v) -
      B k t (Hess u x) (Hess w x) (fderiv ℝ (Hess w) x v) =
    ∑ i, weight k t (Hess u x) x (V i) * (w x * covTau (support u) x v (V i) (V i)) := by
  have ha := fun i => A_zero (t := t) hk hh (hr i)
  have hb (i : Fin n) (b : E n) (hz : ⟪b,V i⟫ = 0) :
      B k t (Hess u x) (Hess w x) (symOuter (dual x (V i)) b) = 0 := by
    rw [← link_dual hk.le hh he (hr i),ha i b hz,mul_zero]
  rw [ho.diagonal_sum (D_Hess_symm hu v) _ ha,
    ho.diagonal_sum (D_Hess_symm (w_cd3 x) v) _ hb,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [link_weight hk.le hh he (hr i),covariant_D hu (hr i)]
  unfold weight
  ring

theorem contract_euler (hk : k < n) (hh : (Hess u x).PosDef)
    (hu : ContDiffAt ℝ 2 u x) (ho : Ortho x V)
    (he : md n (Hess u x) (Hess w x) = t * md (n-k) (Hess u x) (Hess w x))
    (hr : ∀ i, act (Hess u x) (V i) = d i • act (Hess w x) (V i)) :
    (∑ i, weight k t (Hess u x) x (V i) * (w x * tau (support u) x (V i) (V i))) =
      k * (t * md (n-k) (Hess u x) (Hess w x)) := by
  rw [← A_euler hk he,ho.diagonal_sum hh.isHermitian _ (fun i => A_zero hk hh (hr i))]
  simp only [tau_support hu,mul_div_cancel₀ _ (w_pos x).ne',weight,form_Hess hu]

end CapillaryCurvature.Interior
