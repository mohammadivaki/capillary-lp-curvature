import CapillaryLp.Fourth

/-! # The Robin estimates with coefficients of finite regularity

The difference quotient and radial recovery arguments of
CapillaryLp.MotionSource, TangentHolder, ClosedResidue and ClosedRecovery
only require the indicated number of derivatives of the coefficients. -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace Set Filter Topology Matrix
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Regularity

variable {n m k : ℕ} {R p : ℝ} {α : ℝ≥0} {u v φ : E n → ℝ}
    {x : E n} {V : E n → E n} {A : E n → DualMat n}

variable {ι : Type} {r : ℝ} {T : ι → ℝ} {Φ : ℝ → E n → E n}

private theorem secant_source (h : Moves R r Φ V) (hr : RangeCondition R α) (ht : ∀ i, T i ∈ Ioc 0 r)
    (hu : C2 R u) (hf : Regular R α 2 u) (ha : Regular R α 1 A)
    (hs : Regular R α 1 (linearOp A u)) :
    Uniform α (principalTrace (fun _ => A) (fun i => sec Φ u (T i))) (disk n R) := by
  have h₁ := hs.quotient hr ht h
  have hcomplete : CompleteSpace (DualMat n) := FiniteDimensional.completeSpace ℝ _
  have h₂ := @Regular.quotient ι n R α (DualMat n) _ _ A r T Φ V hcomplete ha hr ht h
  have hh := ((hf.hess hr.pos hu).holds.clm (matOf n)).congr
    (g:=Hess u) (fun _ _ => matOf_Hess u _)
  have hc := uniform_slice hr.low (fun i => Ioc_subset_Icc_self (ht i)) (h.pre hh)
  have h₃ := Uniform.ap (X:=Mat n) (Y:=ℝ) h₂ hc
  have hb := ha.holds.uniform (ι:=ι) hr.low (disk_compact _ _)
  have he := (h.error_bound hr ht hu hf).linear (matOf n)
  have h₄ := Uniform.ap (X:=Mat n) (Y:=ℝ) hb he
  refine ((h₁.sub h₃).add h₄).congr ?_
  intro i x hx
  have hh' := h.error_eq hu (Ioc_subset_Icc_self (ht i)) hx A
  simp only [DiskSpace.quotient,Function.comp_apply,h.zero,id_eq,smul_eq_mul]
  exact hh'.symm

private theorem secant_reg (h : Moves R r Φ V) (hr : RangeCondition R α)
    (hn : 0 < n) (ha : PrincipalPart R α A) (hs : Regular R α 1 A)
    (hu : C2 R u) (hb : Robin R u) (hf : Regular R α 2 u)
    (hg : Regular R α 1 (linearOp A u)) :
    Regular R α 2 (fun x => fderiv ℝ u x (V x)) := by
  obtain ⟨T,ht,hl⟩ := secant_sequence h.pos
  have hc (i) := h.sec_c2 hu (Ioc_subset_Icc_self (ht i))
  have he (i) := h.sec_robin hu hb (Ioc_subset_Icc_self (ht i))
  have hv := h.sec_uniform hr ht hu hf
  have hd := h.sec_gradient hr ht hu hf
  have hh := (ha.common hr.low).schauder hn hr.pos hr.low hr.high hc he hv hd
    (secant_source h hr ht hu hf hs hg)
  exact uniform_closed_two hr.low hc hv hd hh (fun _ hx => h.limit hl hu hx)

theorem first_direction (hr : RangeCondition R α)
    (hn : 0 < n) (ha : PrincipalPart R α A) (hs : Regular R α 1 A)
    (hu : C2 R u) (hb : Robin R u) (hf : Regular R α 2 u)
    (hg : Regular R α 1 (linearOp A u)) (a : E n) :
    Regular R α 2 (fun x => fderiv ℝ u x (dir R a x)) := by
  obtain ⟨_,h⟩ := dir_moves hr.pos a
  exact secant_reg h hr hn ha hs hu hb hf hg

private theorem normal (hr : RangeCondition R α) (hs : Regular R α m A) :
    Regular R α m (fun x => normalCoeff R x (A x)) := by
  have ht := regular_smooth (n:=n) (R:=R) (f:=fun x => trim R x ^ 2) hr.high.le
    (fun _ _ => ((trim_cd R n).pow 2).contDiffAt) m
  have hp := regular_smooth (n:=n) (R:=R) (f:=spoke) hr.high.le
    (fun _ _ => (spoke_cd n).contDiffAt) m
  have hg := regular_smooth (n:=n) (R:=R) (f:=radialGap R) hr.high.le
    (fun _ _ => (radialGap_cd R n).contDiffAt) m
  exact (ht.mul (Regular.ap (X:=Mat n) (Y:=ℝ) hs
    (hp.linear (matOf n)) hr.low) hr.low).add hg

private theorem radial (hr : RangeCondition R α) (ha : PrincipalPart R α A) (hs : Regular R α m A)
    (ht : Regular R α m (fun x => residue R x (D2 u x)))
    (hg : Regular R α m (linearOp A u)) : Regular R α m (fun x => D2 u x x x) := by
  have hh := Regular.ap (X:=Mat n) (Y:=ℝ) hs
    (ht.linear (matOf n)) hr.low
  have hi := regular_smooth (n:=n) (R:=R) (f:=id) hr.high.le (fun _ _ => contDiffAt_id) m
  have hc := (((stretch_reg hr n m).mul hg hr.low).sub hh).add ((ht.ap hi hr.low).ap hi hr.low)
  have he (x) (hx : x ∈ disk n R) := (normalCoeff_pos hr.pos hx (ha.pos x hx)).ne'
  refine (hc.div (normal hr hs) hr.low he).congr ?_
  intro x hx
  simp only [id_eq]
  rw [div_eq_iff (he x hx),mul_comm (D2 u x x x),normalCoeff_mul,matOf_Hess]
  rfl

theorem recover (hr : RangeCondition R α) (ha : PrincipalPart R α A) (hs : Regular R α m A)
    (hu : C2 R u) (hf : Regular R α (m+1) u)
    (ht : ∀ a, Regular R α (m+1) (fun x => fderiv ℝ u x (dir R a x)))
    (hg : Regular R α m (linearOp A u)) : Regular R α (m+2) u := by
  have hh := residue_reg hr hu hf ht
  have h₀ := radial hr ha hs hh hg
  have h₁ := regular_smooth (n:=n) (R:=R) (f:=fun x => trim R x ^ 2) hr.high.le
    (fun _ _ => ((trim_cd R n).pow 2).contDiffAt) m
  have h₂ := regular_smooth (n:=n) (R:=R) (f:=spoke) hr.high.le
    (fun _ _ => (spoke_cd n).contDiffAt) m
  have he := hh.add ((h₁.mul h₀ hr.low).smul h₂ hr.low)
  have hi := (stretch_reg hr n m).inv hr.low (fun x _ => (pow_pos (stretch_pos hr.pos x) 2).ne')
  apply Regular.of_hess hr.high.le hu
  refine (hi.smul he hr.low).congr ?_
  intro x _
  simp only
  erw [residue,sub_add_cancel,inv_smul_smul₀ (pow_pos (stretch_pos hr.pos x) 2).ne']

end CapillaryCurvature.Regularity
