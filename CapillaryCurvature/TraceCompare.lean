import CapillaryCurvature.TraceJet
import CapillaryCurvature.TraceLinear
import CapillaryCurvature.Equation

/-! # The two variations of the logarithmic quotient in a centered chart -/

noncomputable section

open Set Metric Filter Topology Matrix CapillaryLp CapillaryLp.TraceEstimate
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Quotient

variable {n k : ℕ} {R p : ℝ} {u φ : E n → ℝ} {x : E n} {H P : Mat n}

theorem logQ_first (hkn : k ≤ n) (hh : H.PosDef) (hp : P.PosDef) (Y Z : Mat n) :
    fderiv ℝ (logQ k) (H,P) (Y,Z) =
      linear k H P Y - k * slot k P H Z / md (n-k) H P := by
  have hn := md_hasDeriv (Nat.le_refl n) (Jet.line H Y).first (Jet.line P Z).first
  have hk := md_hasDeriv hkn (Jet.line P Z).first (Jet.line H Y).first
  have hn' := hn.log (by simpa using (md_pos hh hp n).ne')
  have hk' := hk.log (by simpa using (md_pos hp hh k).ne')
  have he := (Jet.along (logQ_cd k hh hp) (Y,Z)).first.unique (hn'.sub hk')
  simp only [zero_smul,add_zero,Nat.sub_self,Nat.cast_zero,zero_mul,md_top,
    md_rev P H hkn] at he
  erw [he,linear]
  ring

theorem linear_nn (hk : 1 ≤ k) (hkn : k ≤ n) (hh : H.PosDef) (hp : P.PosDef)
    {Y : Mat n} (hy : Y.PosSemidef) : 0 ≤ linear k H P Y := by
  have h := (logQ_concave hk hkn hh hp hy.isHermitian).2 hy
  rw [logQ_first hkn hh hp,map_zero,mul_zero,zero_div,sub_zero] at h
  exact h

def logData (k : ℕ) (p : ℝ) (φ u : E n → ℝ) (x : E n) :=
  (p-1) * Real.log (support u x) + Real.log (φ x) + Real.log (n.choose k:ℝ)

theorem logData_cd (k : ℕ) (p : ℝ) (hu : ContDiffAt ℝ 2 u x) (hs : 0 < support u x)
    (hf : ContDiffAt ℝ 2 φ x) (hp : 0 < φ x) :
    ContDiffAt ℝ 2 (logData k p φ u) x :=
  ((contDiffAt_const.mul ((support_cd2 hu).log hs.ne')).add (hf.log hp.ne')).add contDiffAt_const

theorem logData_area (hkn : k ≤ n) (hu : Solution R k p φ u)
    (hx : x ∈ disk n R) (hp : 0 < φ x) :
    logData k p φ u x = Real.log (area n u x) - Real.log (area (n-k) u x) := by
  have hs := support_pos hu.pos _ hx
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hm := area_pos hu.cap (n-k) hx
  have he : area n u x = support u x ^ (p-1) * φ x * n.choose k * area (n-k) u x :=
    hu.quotient hkn hx
  rw [he,Real.log_mul (by positivity) hm.ne',Real.log_mul (by positivity) hc.ne',
    Real.log_mul (by positivity) hp.ne',Real.log_rpow hs,logData]
  ring

theorem logData_centered (hkn : k ≤ n) (hu : Solution R k p φ u)
    (hx : ‖x‖ < R) (hp : Positive R φ) :
    logData k p φ u ∘ recenter x =ᶠ[𝓝 0]
      fun z => logQ k (Hess (pull x u) z,W x z) := by
  filter_upwards [recenter_mem hx,factor_pos x] with z hz ht
  rw [Function.comp_apply,logData_area hkn hu hz (hp _ hz),logQ,md_rev _ _ hkn]
  change _ = Real.log (mixedHess n (pull x u) (pull x w) z) -
    Real.log (mixedHess (n-k) (pull x u) (pull x w) z)
  rw [area_pull ht.ne' (hu.cap.reg _ hz) le_rfl,area_pull ht.ne' (hu.cap.reg _ hz) (Nat.sub_le ..),
    Real.log_div (area_pos hu.cap _ hz).ne' (by positivity),
    Real.log_div (area_pos hu.cap _ hz).ne' (by positivity)]
  ring

private theorem logQ_jet {F : E n → Mat n} (hf : ContDiffAt ℝ 2 F 0)
    (hg : ContDiffAt ℝ 2 (logQ k) (F 0,W x 0)) (b : E n) :
    DD (fun z => logQ k (F z,W x z)) 0 b b =
      DD (logQ k) (F 0,Hess w x) (fderiv ℝ F 0 b,0) (fderiv ℝ F 0 b,0) +
      fderiv ℝ (logQ k) (F 0,Hess w x) (DD F 0 b b,DD (W x) 0 b b) := by
  have hj := jet_prod (Jet.along hf b) (Jet.along (W_cd x) b)
  erw [first_W x b] at hj
  have h₀ : ContDiffAt ℝ 2 (fun z => logQ k (F z,W x z)) 0 :=
    hg.comp (g:=logQ k) 0 (hf.prodMk (W_cd x))
  have h₁ := hj.comp (g:=logQ k) (by simpa using hg)
  have he := (Jet.along h₀ b).unique h₁
  simp only [zero_smul,add_zero,W_zero] at he
  exact he

set_option maxHeartbeats 600000 in
theorem logData_second (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Solution R k p φ u)
    (hx : ‖x‖ < R) (hc : ContDiffAt ℝ 4 u x) (hp : Positive R φ) (b : E n) :
    D2 (logData k p φ u ∘ recenter x) 0 b b ≤
      n * D2 (linearArea n u x) 0 b b / (Hess u x).det -
      ((n-k:ℕ):ℝ) * D2 (linearArea (n-k) u x) 0 b b / area (n-k) u x -
      k * D2 (fun z => slot k (Hess w x) (Hess u x) (W x z)) 0 b b / area (n-k) u x := by
  let F := Hess (pull x u)
  have hy := mem_disk.mpr hx.le
  have hf : ContDiffAt ℝ 2 F 0 := cd4_Hess (pull_cd0 hc)
  have he : F 0 = Hess u x := Hess_pull_zero (hu.cap.reg _ hy)
  have hh := hu.cap.Hess_posDef hy
  have hw := Hess_w_pos x
  have hg : ContDiffAt ℝ 2 (logQ k) (F 0,W x 0) := by rw [he,W_zero]; exact logQ_cd k hh hw
  have h₀ := logQ_jet hf hg b
  rw [he] at h₀
  have hd : (fderiv ℝ F 0 b).IsHermitian := D_Hess_symm (cd4_to3 (pull_cd0 hc)) b
  have h₁ := (logQ_concave hk hkn hh hw hd).1
  rw [show D2 (logData k p φ u ∘ recenter x) 0 = D2 (fun z => logQ k (F z,W x z)) 0 from
    D2V_congr (logData_centered hkn hu hx hp)]
  change DD (fun z => logQ k (F z,W x z)) 0 b b ≤ _
  erw [h₀,logQ_first hkn hh hw]
  unfold linearArea
  erw [D2_linear (slot n (Hess u x) (Hess w x)) hf b b,
    D2_linear (slot (n-k) (Hess u x) (Hess w x)) hf b b,
    D2_linear (slot k (Hess w x) (Hess u x)) (W_cd x) b b]
  unfold linear area mixedHess
  exact add_le_of_nonpos_left h₁

end CapillaryCurvature.Quotient
