import CapillaryCurvature.Linearized

/-! # The prescribed principal radii in Theorem 3.3 -/
noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Radii

variable {n k : ℕ} {u φ : E n → ℝ} {x a : E n} {R p t r : ℝ} {H P : Mat n}

open Interior Interior.Ortho

def left (k : ℕ) (H P : Mat n) : Mat n →L[ℝ] ℝ := (k:ℝ) • slot k H P
def right (k : ℕ) (t : ℝ) (H P : Mat n) : Mat n →L[ℝ] ℝ :=
  (t * n) • slot n P H - ((n-k:ℕ):ℝ) • slot (n-k) P H

theorem link (hk : k ≤ n) (hh : H.IsHermitian) (hp : P.IsHermitian)
    (he : md k H P = t * P.det) (hr : act H a = r • act P a) (b : E n) :
    r * left k H P (symOuter (act P a) b) = right k t H P (symOuter (act P a) b) := by
  have hn := md_outer (le_refl n) hp hh a b
  have hj := md_outer hk hh hp a b
  rw [md_top,Nat.sub_self,Nat.cast_zero] at hn
  rw [hr,symOuter_smul,map_smul,smul_eq_mul,he] at hj
  simp [left,right]
  linear_combination hj - t * hn

variable {V : Fin n → E n} {d : Fin n → ℝ}

theorem dual_link (hk : k ≤ n) (hh : H.PosDef)
    (he : md k H (Hess w x) = t * (Hess w x).det)
    (hr : act H a = r • act (Hess w x) a) (b : E n) :
    r * left k H (Hess w x) (symOuter (dual x a) b) =
      right k t H (Hess w x) (symOuter (dual x a) b) := by
  rw [dual,symOuter_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm,
    link hk hh.isHermitian (Hess_w_pos x).isHermitian he hr]

def coefficient (k : ℕ) (H : Mat n) (x a : E n) :=
  left k H (Hess w x) (outer (dual x a) (dual x a))

theorem link_weight (hk : k ≤ n) (hh : H.PosDef)
    (he : md k H (Hess w x) = t * (Hess w x).det)
    (hr : act H a = r • act (Hess w x) a) :
    right k t H (Hess w x) (outer (dual x a) (dual x a)) = r * coefficient k H x a := by
  have hh' := dual_link hk hh he hr (dual x a)
  rw [symOuter,map_add,map_add] at hh'
  unfold coefficient
  linarith only [hh']

theorem A_zero (hk₀ : 1 ≤ k) (hk : k ≤ n) (hh : H.PosDef)
    (hr : act H a = r • act (Hess w x) a) (b : E n) (hb : ⟪b,a⟫ = 0) :
    left k H (Hess w x) (symOuter (dual x a) b) = 0 := by
  rw [dual,symOuter_smul,map_smul,smul_eq_mul]
  have hz := (slot_cross hk hh.isHermitian (Hess_w_pos x).isHermitian hr hb).resolve_right (by omega)
  simp [left,hz]

theorem contract_derivative (hk₀ : 1 ≤ k) (hk : k ≤ n) (hh : (Hess u x).PosDef)
    (hu : ContDiffAt ℝ 3 u x) (ho : Ortho x V)
    (he : md k (Hess u x) (Hess w x) = t * (Hess w x).det)
    (hr : ∀ i, act (Hess u x) (V i) = d i • act (Hess w x) (V i)) (v : E n) :
    left k (Hess u x) (Hess w x) (fderiv ℝ (Hess u) x v) -
      right k t (Hess u x) (Hess w x) (fderiv ℝ (Hess w) x v) =
    ∑ i, coefficient k (Hess u x) x (V i) * (w x * covTau (support u) x v (V i) (V i)) := by
  have ha := fun i => A_zero hk₀ hk hh (hr i)
  have hb (i : Fin n) (b : E n) (hz : ⟪b,V i⟫ = 0) :
      right k t (Hess u x) (Hess w x) (symOuter (dual x (V i)) b) = 0 := by
    rw [← dual_link hk hh he (hr i),ha i b hz,mul_zero]
  rw [ho.diagonal_sum (D_Hess_symm hu v) _ ha,
    ho.diagonal_sum (D_Hess_symm (w_cd3 x) v) _ hb,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [link_weight hk hh he (hr i),covariant_D hu (hr i)]
  unfold coefficient
  ring


theorem prescribed (hk : k ≤ n) (hu : Solves R k p φ u) {y : E n} (hy : y ∈ disk n R) :
    area k u y = (rhs p φ u y / n.choose k) * (Hess w y).det := by
  have he := hu.eqn _ hy
  rw [sigma,div_eq_iff (Hess_w_pos y).det_pos.ne'] at he
  have hC : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  unfold rhs
  field_simp
  linarith only [he]

theorem prescribed_D (hR : 0 < R) (hk₀ : 1 ≤ k) (hk : k ≤ n)
    (hu : Solves R k p φ u) (hx : x ∈ disk n R)
    (hc : ContDiffAt ℝ 3 u x) (hf : DifferentiableAt ℝ φ x) (v : E n) :
    left k (Hess u x) (Hess w x) (fderiv ℝ (Hess u) x v) -
      right k (rhs p φ u x / n.choose k) (Hess u x) (Hess w x) (fderiv ℝ (Hess w) x v) =
    ((Hess w x).det / n.choose k) * fderiv ℝ (rhs p φ u) x v := by
  have hs : DifferentiableAt ℝ (fun y => rhs p φ u y / n.choose k) x := by
    simp only [div_eq_mul_inv]
    exact (rhs_diff p (cd3_to2 hc) (support_pos hu.pos _ hx) hf).mul_const _
  have he : Set.EqOn (area k u) (fun y => rhs p φ u y / n.choose k * area n w y)
      (disk n R) := by
    intro y hy
    simpa only [area,mixedHess,md_top] using prescribed hk hu hy
  have h₁ := (cd3_area hc k).differentiableAt one_ne_zero
  have h₂ := (cd3_area (w_cd3 x) n).differentiableAt one_ne_zero
  have hz := disk_deriv_eq hR hx h₁ (hs.mul h₂) he
  have hd := (fderiv_line (hs.mul h₂) v).unique
    (((fderiv_line (rhs_diff p (cd3_to2 hc) (support_pos hu.pos _ hx) hf) v).div_const
        (n.choose k : ℝ)).mul (fderiv_line h₂ v))
  rw [← hz] at hd
  have hs' (Y : Mat n) : slot n (Hess w x) (Hess w x) Y = slot n (Hess w x) (Hess u x) Y := by
    rw [slot_apply (by omega),slot_apply (by omega),copies_full,copies_full]
  simp only [zero_smul,add_zero,D_area hc hk,D_area (w_cd3 x) (le_refl n),
    Nat.sub_self,Nat.cast_zero,hs',show area n w x = (Hess w x).det from md_top _ _] at hd
  simp [left,right]
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [hd]

theorem linearized (hu : Solves R k p φ u) (hR : 0 < R) (hk₀ : 1 ≤ k)
    (hk : k ≤ n) (hc : Smooth R u) (hf : Smooth R φ) :
    Linearized R k p φ u := by
  intro x hx
  have hm := mem_disk.mpr hx.le
  have hh := hu.cap.Hess_posDef hm
  obtain ⟨V,d,ho,hpos,hr⟩ := principal_frame hh
  have hq := prescribed hk hu hm
  have hs : ContDiffAt ℝ 3 u x := (hc x hm).of_le (by simp)
  have hc' : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  let D := (Hess w x).det / (n.choose k : ℝ)
  have hd : 0 < D := div_pos (Hess_w_pos x).det_pos hc'
  let F (i : Fin n) := coefficient k (Hess u x) x (V i)
  have scale (G : Fin n → ℝ) (r : ℝ) (he : (∑ i, F i * (w x * G i)) = D * r) :
      (∑ i, F i * w x / D * G i) = r := by
    simp_rw [div_mul_eq_mul_div,mul_assoc]
    rw [← Finset.sum_div,he,mul_div_cancel_left₀ _ hd.ne']
  refine ⟨V,fun i => F i * w x / D,ho,?_,?_,?_⟩
  · intro i
    refine div_nonneg (mul_nonneg ?_ (w_pos x).le) hd.le
    simp [F,coefficient,left]
    exact mul_nonneg (Nat.cast_nonneg _)
      (slot_nn hh.posSemidef (Hess_w_pos x).posSemidef (outer_psd _) _)
  · apply scale (fun i => tau (support u) x (V i) (V i))
    have he := ho.diagonal_sum hh.isHermitian _ (fun i => A_zero hk₀ hk hh (hr i))
    simp only [tau_support (cd3_to2 hs),mul_div_cancel₀ _ (w_pos x).ne',
      F,coefficient,← form_Hess (cd3_to2 hs)]
    rw [← he]
    have hm' : md k (Hess u x) (Hess w x) = _ := hq
    simp [left,slot_left hk₀ hk,hm',D]
    ring
  · intro v
    exact scale (fun i => covTau (support u) x v (V i) (V i)) _
      ((contract_derivative hk₀ hk hh hs ho hq hr v).symm.trans
        (prescribed_D hR hk₀ hk hu hm hs ((hf _ hm).differentiableAt (by simp)) v))

end CapillaryCurvature.Radii
