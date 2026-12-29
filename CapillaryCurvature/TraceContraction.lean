import CapillaryCurvature.TraceLinear

/-! # Contracting the two variations against the round metric -/

noncomputable section

open Set Metric Filter Topology Matrix CapillaryLp CapillaryLp.TraceEstimate
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Quotient

variable {n k : ℕ} {R p : ℝ} {u φ f g h v : E n → ℝ} {x : E n}

theorem tr_upper {a b c d e : ℝ} {P : Mat n} (hp : P.PosDef)
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) (hh : ContDiffAt ℝ 2 h 0)
    (hv : ContDiffAt ℝ 2 v 0)
    (hle : ∀ y, D2 v 0 y y ≤ a * D2 f 0 y y / d - b * D2 g 0 y y / e - c * D2 h 0 y y / e) :
    tr P (Hess v 0) ≤ a * tr P (Hess f 0) / d - b * tr P (Hess g 0) / e -
      c * tr P (Hess h 0) / e := by
  have he : ((a/d) • Hess f 0 - (b/e) • Hess g 0 - (c/e) • Hess h 0 -
      Hess v 0).PosSemidef := by
    apply psd_form ((((isHermitian_hessianMatrix hf).smul (star_trivial _)).sub
      ((isHermitian_hessianMatrix hg).smul (star_trivial _))).sub
      ((isHermitian_hessianMatrix hh).smul (star_trivial _)) |>.sub (isHermitian_hessianMatrix hv))
    intro y
    simp only [form_sub,form_smul,form_Hess hf,form_Hess hg,form_Hess hh,form_Hess hv,
      div_mul_eq_mul_div]
    exact sub_nonneg.mpr (hle y)
  simpa only [map_sub,map_smul,smul_eq_mul,div_mul_eq_mul_div] using tr_mono hp he

theorem metric_slot (hk : 1 ≤ k) (hkn : k ≤ n) (x : E n) (u : E n → ℝ) :
    tr (Hess w x) (Hess (fun z => slot k (Hess w x) (Hess u x) (W x z)) 0) =
    -(((n:ℝ)+2)/w x) * area (n-k) u x := by
  unfold W
  rw [commute (pull_cd0 (w_cd4 x))]
  change slot k (Hess w x) (Hess u x) (Hess (fun z => tr (Hess w x) (W x z)) 0) = _
  rw [W_trace (hk.trans hkn),map_smul,smul_eq_mul,slot_left hk hkn,md_rev _ _ hkn]
  rfl

private theorem combine {T w d m X Y Z V D : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hw : 0 < w) (hkn : k ≤ n)
    (he : D ≤ n * (X - 1/w * (T * Y + 2*d)) / d -
      ((n-k:ℕ):ℝ) * (Z - 1/w * (T * V + 2*m)) / m -
      k * (-(((n:ℝ)+2)/w) * m) / m) :
    (n * Y / d - ((n-k:ℕ):ℝ) * V / m) * T ≤
    w * (n * X / d - ((n-k:ℕ):ℝ) * Z / m) + n * (k:ℝ) - w * D := by
  rw [Nat.cast_sub hkn] at he ⊢
  field_simp at he ⊢
  linarith only [he]

theorem trace_contraction (hk : 1 ≤ k) (hkn : k < n) (hu : Cap R u)
    (hx : ‖x‖ < R) (hc : ContDiffAt ℝ 4 u x) (hf : ContDiffAt ℝ 2 f x)
    (hle : ∀ b, D2 (f ∘ recenter x) 0 b b ≤
      n * D2 (linearArea n u x) 0 b b / (Hess u x).det -
      ((n-k:ℕ):ℝ) * D2 (linearArea (n-k) u x) 0 b b / area (n-k) u x -
      k * D2 (fun z => slot k (Hess w x) (Hess u x) (W x z)) 0 b b / area (n-k) u x) :
    linear k (Hess u x) (Hess w x) (Hess w x) * sigma 1 u x ≤
      w x * linear k (Hess u x) (Hess w x) (covMatrix (sigma 1 u) x) +
        n * (k:ℝ) - laplace f x := by
  have hn := hk.trans hkn.le
  have hy := mem_disk.mpr hx.le
  have hA : ContDiffAt ℝ 2 (fun z => slot k (Hess w x) (Hess u x) (W x z)) 0 :=
    (slot _ _ _).contDiff.contDiffAt.comp 0 (W_cd _)
  have he := tr_upper (Hess_w_pos x) (linearArea_cd hc n) (linearArea_cd hc (n-k))
    hA (centered_cd hf) hle
  rw [metric_slot hk hkn.le,upper hn hu hc hx n hn le_rfl,
    upper hn hu hc hx (n-k) (by omega) (by omega),
    show area n u x = (Hess u x).det from md_top _ _] at he
  rw [laplace,metric_trace hn,centered_matrix hf]
  exact combine (hu.Hess_posDef hy).det_pos (area_pos hu (n-k) hy) (w_pos x) hkn.le he

theorem at_max (hn : 1 ≤ n) (hx : ‖x‖ < R) (hc : ContDiffAt ℝ 4 u x)
    (hm : IsMaxOn (sigma 1 u) (disk n R) x) :
    (-covMatrix (sigma 1 u) x).PosSemidef := by
  have hs := sigma_one_cd hn hc
  have hfg := centered_cd hs
  have hmax : ∀ᶠ z in 𝓝 0, (sigma 1 u ∘ recenter x) z ≤ sigma 1 u x := by
    filter_upwards [recenter_mem hx] with z hz
    exact hm hz
  have he₀ : (sigma 1 u ∘ recenter x) 0 = sigma 1 u x := by simp
  rw [centered_matrix hs]
  refine psd_form (isHermitian_hessianMatrix hfg).neg fun b => ?_
  have hb := local_second hfg contDiffAt_const he₀ hmax b
  have hz : D2 (fun _ : E n => sigma 1 u x) 0 = 0 := by simp [D2]
  rw [hz] at hb
  rw [← neg_one_smul ℝ (Hess _ _),form_smul,neg_one_mul,form_Hess hfg,neg_nonneg]
  exact hb

end CapillaryCurvature.Quotient
