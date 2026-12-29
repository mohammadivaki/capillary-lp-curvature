import CapillaryCurvature.RegularityCoefficients

/-! # Uniform ellipticity of the cleared curvature equation -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace Set Matrix
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Estimates

variable {ι : Type} {n k m : ℕ} {R p a b δ B : ℝ} {α : ℝ≥0}
    {U Φ : ι → E n → ℝ} {T : ι → ℝ} {φ : E n → ℝ} {V : E n → E n} {d : Orders n}

/-- Realize a symmetric matrix as a Hessian at an arbitrary point. -/
theorem hessian_rep {H : Mat n} (hh : H.IsHermitian) (x : E n) :
    ∃ u, Hess u x = H := by
  let L := action n H
  let u := fun y : E n => (1/2:ℝ) * ⟪L y,y⟫
  have hc : ContDiff ℝ 2 u := contDiff_const.mul (L.contDiff.inner ℝ contDiff_id)
  have he : gradient u = L := by
    funext y
    apply ext_inner_right ℝ
    intro b
    have hd := L.hasFDerivAt.inner ℝ (hasFDerivAt_id (𝕜 := ℝ) y)
    rw [inner_gradient_left,show fderiv ℝ u y = _ from (hd.const_smul (1/2:ℝ)).fderiv]
    have hs : ⟪L b,y⟫ = ⟪L y,b⟫ := by
      change ⟪act H b,y⟫ = ⟪act H y,b⟫
      rw [inner_act,inner_act,TraceEstimate.symm_form hh]
    simp [fderivInnerCLM]
    simp only [hs,real_inner_comm b (L y)]
    ring
  refine ⟨u,form_ext fun v w => ?_⟩
  rw [form_Hess hc.contDiffAt,← grad_pair hc.contDiffAt,he,L.fderiv]
  exact inner_act _ _ _

def state (δ : ℝ) (K W : Set (Mat n)) :=
  (K ×ˢ W) ∩ {z | (z.1 - δ • z.2).PosSemidef}

theorem state_compact {K W : Set (Mat n)} (hK : IsCompact K) (hW : IsCompact W) (δ : ℝ) :
    IsCompact (state δ K W) :=
by
  have hc : Continuous (fun z : Mat n × Mat n => z.1 - δ • z.2) :=
    continuous_fst.sub ((continuous_const (y:=δ)).smul continuous_snd)
  exact (hK.prod hW).inter_right (isClosed_setOfPred_posSemidef.preimage hc)

theorem state_pd {H P : Mat n} (hd : 0 < δ) (hp : P.PosDef)
    (hh : (H - δ • P).PosSemidef) : H.PosDef := by
  simpa only [add_sub_cancel] using (hp.smul hd).add_posSemidef hh

def multiplier (k : ℕ) (z : Mat n × Mat n) :=
  md n z.1 z.2 / md (n-k) z.1 z.2

def coefficient (k : ℕ) (z : Mat n × Mat n) : DualMat n :=
  principalMD n z - multiplier k z • principalMD (n-k) z

theorem coefficient_eq (k : ℕ) (H P : Mat n) :
    coefficient k (H,P) = Interior.A k (multiplier k (H,P)) H P := by
  apply ContinuousLinearMap.ext
  intro Y
  change fderiv ℝ (fun A => md n A P) H Y - multiplier k (H,P) *
    fderiv ℝ (fun A => md (n-k) A P) H Y = _
  rw [D_md_left le_rfl,D_md_left (Nat.sub_le n k),Interior.A_apply,mul_assoc]

private theorem linear_cont {X Y : Type} [TopologicalSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {s : Set X} {f g : X → Y} {a : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (ha : ContinuousOn a s) :
    ContinuousOn (fun x => f x - a x • g x) s :=
  hf.continuousOn.sub (ha.smul hg.continuousOn)

theorem coefficient_cont {K W : Set (Mat n)} (hd : 0 < δ)
    (hw : ∀ P ∈ W, P.PosDef) (k : ℕ) :
    ContinuousOn (coefficient k) (state δ K W) := by
  have h (j : ℕ) : Continuous (fun z : Mat n × Mat n => md j z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun p => (md_pair_cd j p).continuousAt
  have hm : ContinuousOn (multiplier k) (state δ K W) := by
    refine (h n).continuousOn.div (h _).continuousOn fun z hz => ?_
    have hp := hw _ hz.1.2
    exact (md_pos (state_pd hd hp hz.2) hp _).ne'
  exact linear_cont (principalMD_cd n n).continuous (principalMD_cd (n-k) n).continuous hm

theorem coefficient_pos {H : Mat n} (x : E n) (hh : H.PosDef) (hk : 1 ≤ k)
    (hkn : k < n) {v : E n} (hv : v ≠ 0) :
    0 < coefficient k (H,Hess w x) (CapillaryLp.outer v v) := by
  obtain ⟨u,rfl⟩ := hessian_rep hh.isHermitian x
  have hd := md_pos hh (Hess_w_pos x) (n-k)
  rw [coefficient_eq]
  exact Regularity.positive_symbol hk hkn hh
    (div_pos (md_pos hh (Hess_w_pos x) n) hd) (div_mul_cancel₀ _ hd.ne').symm hv

end CapillaryCurvature.Estimates
