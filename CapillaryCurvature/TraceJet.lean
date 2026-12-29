import CapillaryLp.TraceLaplacian
import CapillaryLp.InverseExpansion
import CapillaryLp.Schur

/-! # The logarithm of the curvature quotient

The inverse of a symmetric matrix pencil has a quadratic approximation.
Multiplying the two polynomials leaves a cubic error, which does not
affect the first or the second variation of the mixed discriminant. -/

noncomputable section

open Set Metric Filter Topology Matrix CapillaryLp CapillaryLp.TraceEstimate
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Quotient

variable {n k : ℕ} {H P Y : Mat n}

def logQ (k : ℕ) (d : Mat n × Mat n) :=
  Real.log (md n d.1 d.2) - Real.log (md k d.2 d.1)

theorem logQ_cd (k : ℕ) (hh : H.PosDef) (hp : P.PosDef) :
    ContDiffAt ℝ 2 (logQ k) (H,P) := by
  have ha : ContDiffAt ℝ 2 (fun z : Mat n × Mat n => md n z.1 z.2) (H,P) :=
    md_cd contDiffAt_fst contDiffAt_snd _
  have hb : ContDiffAt ℝ 2 (fun z : Mat n × Mat n => md k z.2 z.1) (H,P) :=
    md_cd contDiffAt_snd contDiffAt_fst _
  exact (ha.log (md_pos hh hp n).ne').sub (hb.log (md_pos hp hh k).ne')

theorem jet_log {u : ℝ → ℝ} {a b : ℝ} (h : Jet u a b) (hp : 0 < u 0) :
    Jet (fun t => Real.log (u t)) (a / u 0) ((b * u 0 - a * a) / (u 0)^2) := by
  apply Jet.of_derivs (l:=fun t => deriv u t / u t)
  · filter_upwards [h.diff,h.first.continuousAt.eventually_ne hp.ne'] with t ht ht'
    exact ht.hasDerivAt.log ht'
  · rw [h.first.deriv]
  · have he := h.second.div h.first hp.ne'
    rw [h.first.deriv] at he
    exact he

theorem jet_log_convex {u : ℝ → ℝ} (h : JetBound k u) (hp : 0 < u 0)
    (hk : 1 ≤ k) :
    ∃ a b, Jet (fun t => Real.log (u t)) a b ∧ 0 ≤ b := by
  obtain ⟨a,b,hj,hb⟩ := h
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨_,_,jet_log hj hp,div_nonneg ?_ (sq_nonneg _)⟩
  have hh := hb (a/(k*u 0))
  field_simp at hh
  apply nonneg_of_mul_nonneg_right _ hk'
  linarith only [hh,sq_nonneg a]

theorem dual_md (H A : Mat n) (hp : P.PosDef) (k : ℕ) :
    md k (H * A * P) H = H.det * P.det * md k A P⁻¹ := by
  have he := mixedDiscriminant_mul_left_right (copies n k A P⁻¹) H P
  rw [md,md,← he]
  congr 1
  funext i
  by_cases hi : i.val < k <;>
    simp [copies,hi,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne')]

private theorem inverse_product (hh : H.PosDef) (Y P : Mat n) :
    let V := -(H⁻¹ * Y * H⁻¹)
    let Z := V * H * V
    Jet (fun t : ℝ => (H + t • Y) * (H⁻¹ + t • V + t^2 • Z) * P) 0 0 := by
  intro V Z
  have h₀ := Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hh.det_pos.ne')
  have h₁ : H * V = -(Y * H⁻¹) := by
    unfold V
    rw [Matrix.mul_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,h₀,Matrix.one_mul]
  have h₂ : H * Z = -(Y * V) := by
    unfold Z
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h₁,Matrix.neg_mul,
      Matrix.mul_assoc Y,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hh.det_pos.ne'),
      Matrix.mul_one,Matrix.neg_mul]
  have he (t : ℝ) : (H + t • Y) * (H⁻¹ + t • V + t^2 • Z) * P =
      P + ((t*t)*t) • (Y * Z * P) := by
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,h₀,h₁,h₂,
      Matrix.one_mul,Matrix.neg_mul]
    module
  simp_rw [he]
  simpa using (Jet.const P).add (((Jet.id.mul Jet.id).mul Jet.id).smul (Jet.const (Y*Z*P)))

set_option maxHeartbeats 800000 in
theorem logQ_concave (hk : 1 ≤ k) (hkn : k ≤ n) (hh : H.PosDef) (hp : P.PosDef)
    (hy : Y.IsHermitian) :
    DD (logQ k) (H,P) (Y,0) (Y,0) ≤ 0 ∧
      (Y.PosSemidef → 0 ≤ fderiv ℝ (logQ k) (H,P) (Y,0)) := by
  let V := -(H⁻¹ * Y * H⁻¹)
  let A (t : ℝ) := H + t • Y
  let B (t : ℝ) := H⁻¹ + t • V + t^2 • (V * H * V)
  let D (t : ℝ) := (A t,A t * B t * P)
  have he : D 0 = (H,P) := by
    simp [D,A,B,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh.det_pos.ne')]
  have hj : Jet D (Y,0) (0,0) := jet_prod (Jet.line H Y) (inverse_product hh Y P)
  have hh' : ContDiffAt ℝ 2 (logQ k) (D 0) := he.symm ▸ logQ_cd k hh hp
  have hv : V.IsHermitian := (conjugate_symm hy hh.inv.isHermitian).neg
  have hB : JetBound k (fun t => md k (B t) P⁻¹) := by
    have h := md_inverse_jet hk hkn hh.inv hp.inv.posSemidef hv
    rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh.det_pos.ne')] at h
    exact h
  have hf : 0 < md k (B 0) P⁻¹ := by simpa [B] using md_pos hh.inv hp.inv k
  obtain ⟨a,b,hlog,hb⟩ := jet_log_convex hB hf hk
  have hg : (fun t => logQ k (D t)) =ᶠ[𝓝 0]
      (fun t => -Real.log P.det - Real.log (md k (B t) P⁻¹)) := by
    have hc : ContinuousAt (fun t => (A t).det) 0 := by unfold A; fun_prop
    have h₀ : (A 0).det ≠ 0 := by simpa [A] using hh.det_pos.ne'
    filter_upwards [hc.eventually_ne h₀,hB.choose_spec.choose_spec.1.first.continuousAt.eventually_ne hf.ne']
      with t ht ht'
    unfold logQ D
    simp only [md_top,dual_md _ _ hp]
    rw [Real.log_mul (mul_ne_zero ht hp.det_pos.ne') ht',Real.log_mul ht hp.det_pos.ne']
    ring
  have hs := (hj.comp hh').unique (((Jet.const (-Real.log P.det)).sub hlog).congr hg)
  rw [he,show ((0,0):Mat n × Mat n) = 0 from rfl,map_zero,add_zero,zero_sub] at hs
  refine ⟨hs.trans_le (neg_nonpos.mpr hb),fun hY => ?_⟩
  have hD := (hj.comp hh').first.unique (((Jet.const (-Real.log P.det)).sub hlog).congr hg).first
  rw [he,zero_sub] at hD
  have hV : (-V).PosSemidef := by
    have h := hY.conjTranspose_mul_mul_same H⁻¹
    rw [hh.inv.isHermitian.eq] at h
    unfold V
    rw [neg_neg]
    exact h
  have hhB : HasDerivAt B V 0 := (Jet.poly H⁻¹ V (V * H * V)).first
  have hfd := (md_hasDeriv hkn hhB (hasDerivAt_const (0:ℝ) P⁻¹)).log hf.ne'
  have ha := hlog.first.unique hfd
  refine le_trans ?_ hD.symm.le
  rw [ha,neg_nonneg,map_zero,mul_zero,add_zero]
  apply div_nonpos_of_nonpos_of_nonneg _ hf.le
  apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
  have h := slot_nn hh.inv.posSemidef hp.inv.posSemidef hV k
  rw [map_neg,neg_nonneg] at h
  simpa [B] using h

end CapillaryCurvature.Quotient
