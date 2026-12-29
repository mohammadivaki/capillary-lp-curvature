import CapillaryCurvature.EKPositive
import CapillaryCurvature.ConvexDefs

/-! # Uniform ellipticity of the supporting planes after reflection -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open CapillaryLp CapillaryLp.DiskSpace Matrix
open CapillaryLp.EK hiding plane plane_apply plane_symm planes_compact planes_elliptic Frame

namespace CapillaryCurvature.QuotientEK

variable {n k : ℕ} {R δ l L B J : ℝ} {D : ℝ≥0} {x y a b : E n}
    {X Y P Q : Mat n} {V W : Set (Mat n)} {u : E n → ℝ}

theorem plane_symm (k : ℕ) (X P : Mat n) : (principal n (plane k X P)).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  rw [transpose_apply,principal_entry,principal_entry]
  have he : EK.symm n (single j i 1) = EK.symm n (single i j 1) := by
    rw [symm_apply,symm_apply,transpose_single,transpose_single,add_comm]
  simp [plane,he]

theorem state_pd (hδ : 0 < δ) {z : Mat n × Mat n} (hz : z ∈ states n δ V W) :
    z.1.PosDef := by
  have hh := hδ.trans_le hz.2.2.2
  rw [md_top] at hh
  exact hz.2.2.1.posDef_iff_det_ne_zero.mpr hh.ne'

theorem planes_compact (hk : 1 ≤ k) (hkn : k < n) (hδ : 0 < δ) (hv : IsCompact V)
    (hw : IsCompact W) (hp : ∀ P ∈ W, P.PosDef) :
    IsCompact ((fun z => plane k z.1 z.2) '' states n δ V W) := by
  apply (states_compact n δ hv hw).image_of_continuousOn
  intro z hz
  have h₁ := (state_pd hδ hz).det_pos
  have h₂ := md_pos (hp _ hz.2.1) (state_pd hδ hz) k
  have hd : ContinuousAt (fun z : Mat n × Mat n => z.1.det) z := continuous_fst.matrix_det.continuousAt
  have hm : ContinuousAt (fun z : Mat n × Mat n => md k z.2 z.1) z :=
    (md_pair_cd k (z.2,z.1)).continuousAt.comp (f:=fun a : Mat n × Mat n => (a.2,a.1)) (continuous_snd.prodMk continuous_fst).continuousAt
  have ha := (slot_continuous (n:=n) (by omega : 1 ≤ n) le_rfl).continuousAt (x:=z)
  have hb := (slot_continuous (n:=n) (by omega : 1 ≤ n-k) (by omega)).continuousAt (x:=z)
  apply ContinuousAt.continuousWithinAt
  exact (hm.div (hd.pow 2) (pow_ne_zero _ h₁.ne')).smul
    ((((continuousAt_const (y:=(n:ℝ))).smul ha).sub
      (((hd.div hm h₂.ne').mul (continuousAt_const (y:=((n-k:ℕ):ℝ)))).smul hb)).clm_comp
      (continuousAt_const (y:=EK.symm n)))

theorem planes_elliptic (hk : 1 ≤ k) (hkn : k < n) (hδ : 0 < δ)
    (hv : IsCompact V) (hR : 0 < R) :
    ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ z ∈ states n δ V (conjugates R (weightSet n R)),
      (∀ a : E n, l * ‖a‖^2 ≤ form (principal n (plane k z.1 z.2)) a a) ∧
        ∀ a b : E n, |form (principal n (plane k z.1 z.2)) a b| ≤ L * ‖b‖ * ‖a‖ := by
  have hw := conjugates_compact hR (weightSet_compact n R)
  have hp := conjugates_pd hR (weightSet_pd (n:=n) (R:=R))
  obtain ⟨l,L,hl,hL,he⟩ := compact_elliptic (planes_compact hk hkn hδ hv hw hp) (by
    rintro _ ⟨z,hz,rfl⟩ b hb
    have hh := state_pd hδ hz
    rw [plane_apply _ _ _ (outer_psd b).isHermitian]
    exact mul_pos (div_pos (md_pos (hp _ hz.2.1) hh k) (sq_pos_of_pos hh.det_pos))
      (reflected_positive hR hk hkn hh hz.2.1 hb))
  exact ⟨l,L,hl,hL,fun z hz => he _ (mem_image_of_mem _ hz)⟩

theorem plane_bound (hk : 1 ≤ k) (hkn : k < n) (hδ : 0 < δ)
    (hv : IsCompact V) (hw : IsCompact W) (hp : ∀ P ∈ W, P.PosDef) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ states n δ V W, ∀ Y ∈ V ∪ {1}, |plane k z.1 z.2 Y| ≤ B := by
  have hc := (planes_compact hk hkn hδ hv hw hp).prod (hv.union (isCompact_singleton (x:=1)))
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (continuous_fst.clm_apply continuous_snd).continuousOn
  exact ⟨max B 0,le_max_right _ _,fun z hz Y hy =>
    (hB (plane k z.1 z.2,Y) ⟨mem_image_of_mem _ hz,hy⟩).trans (le_max_left ..)⟩

end CapillaryCurvature.QuotientEK
