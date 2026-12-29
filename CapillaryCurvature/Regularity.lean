import CapillaryCurvature.RegularitySource

/-! # Smoothness up to the capillary boundary

The right hand side is smooth for positive supports. At each finite order
we extend the support across the rim, differentiate the equation and apply
the oblique estimates to its tangential derivatives. -/
noncomputable section

open CapillaryLp Set
open scoped NNReal ContDiff

namespace CapillaryCurvature

variable {n k m : ℕ} {u v φ : E n → ℝ} {R p : ℝ} {α : ℝ≥0}

theorem Solution.congr (hu : Solution R k p φ u) (hR : 0 < R)
    (hv : C2 R v) (he : EqOn v u (disk n R)) : Solution R k p φ v := by
  have hh := disk_Hess_eq hR hv hu.cap.reg he
  refine ⟨⟨hv,fun x hx a ha => ?_,fun x hx => ?_⟩,fun x hx => ?_,fun x hx => ?_⟩
  · rw [← form_Hess (hv _ hx),hh hx,form_Hess (hu.cap.reg _ hx)]
    exact hu.cap.pos _ hx a ha
  · have hm := mem_disk.mpr hx.le
    rw [disk_deriv_eq hR hm (hv.diff hm) (hu.cap.reg.diff hm) he,he hm,hu.cap.robin _ hx]
  · rw [he hx]
    exact hu.pos _ hx
  · rw [support,he hx,curvature,mixedHess,hh hx]
    exact hu.eqn _ hx

open DiskSpace in
theorem Solution.all_orders (hu : CapillaryCurvature.Solution R k p φ u)
    (hr : RangeCondition R α) (hk : 1 ≤ k) (hkn : k < n)
    (hf : Smooth R φ) (hfp : Positive R φ) (hs : Regular R α 3 u)
    (m : ℕ) : Regular R α (m+3) u := by
  induction m with
  | zero => exact hs
  | succ m ih =>
    obtain ⟨v,hv,he,hv'⟩ := ih.extension hr.pos hr.low
    have hc : C3 R v :=
      fun x _ => hv.contDiffAt.of_le (by exact_mod_cast (show 3 ≤ m+3 by omega))
    have h := hu.congr hr.pos hc.c2 he
    have hA := (Regularity.coefficients hr hkn.le hc.c2 hv' h.pos hf p).1
    have ha := Regularity.principal hr hk hkn hfp h hA
    have hd := fun x hx => Regularity.symbol_diff hc h.pos hf k p (x:=x) hx
    exact (Regularity.step hr (by omega) ha hA hd hc h.cap.robin hv'
      (fun _ hV => Regularity.field_source hr hkn.le hc h hf hv' hV)).congr he

/-- Smoothness for positive, strictly convex solutions. No symmetry or exponent
restriction enters the regularity argument. -/
theorem Solution.smooth_rep (hu : Solution R k p φ u)
    (hr : DiskSpace.RangeCondition R α) (hk : 1 ≤ k) (hkn : k < n)
    (hf : Smooth R φ) (hfp : Positive R φ) (hs : DiskSpace.Regular R α 3 u) :
    ∃ v, Smooth R v ∧ EqOn v u (disk n R) := by
  have h : ContDiffOn ℝ ∞ u (disk n R) := by
    apply contDiffOn_infty.mpr
    intro m
    exact ((hu.all_orders hr hk hkn hf hfp hs m).of_le (show m ≤ m+3 by omega)).cd hr.pos hr.low
  obtain ⟨v,hv,he⟩ := extend_disk (m:=⊤) hr.pos h
  exact ⟨v,fun _ _ => hv.contDiffAt,he⟩

/-- The order-four support formulation used in the homotopy. -/
theorem smooth_representative (hr : DiskSpace.RangeCondition R α) (hk : 1 ≤ k)
    (hkn : k < n) (_hp : 1 < p) (_hpk : p < k+1)
    (hf : Smooth R φ) (hfp : Positive R φ) (_hfe : EvenOn R φ)
    (hs : DiskSpace.Regular R α 4 (support u)) (hu : Solution R k p φ u)
    (_he : EvenOn R u) : ∃ v, Smooth R v ∧ EqOn v u (disk n R) := by
  have hw : Smooth R (w (n:=n)) := fun _ _ => w_smooth.contDiffAt
  have h := (DiskSpace.regular_smooth hr.high.le hw 3).mul hs.down hr.low
  have hl : DiskSpace.Regular R α 3 (CapillaryLp.lift (support u)) := h
  rw [lift_support] at hl
  exact hu.smooth_rep hr hk hkn hf hfp hl

end CapillaryCurvature
