import CapillaryCurvature.Linearized

/-! # Symmetric homogeneous curvature functions of the principal radii

A pair (H,P) represents the endomorphism P⁻¹H. In the cap chart the
two forms are w τ and w g. Simultaneous congruence expresses independence
of the basis. Smoothness is formulated using an extension to ambient
matrix pairs at positive definite forms. The remaining conditions concern
only values on positive definite pairs.
-/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate Matrix Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature

/-- Ellipticity means monotonicity in the positive semidefinite order.
This permits vanishing first derivatives. -/
structure CurvatureFunction (n : ℕ) (k : ℝ) where
  eval : Mat n × Mat n → ℝ
  smooth : ∀ {H P : Mat n}, H.PosDef → P.PosDef → ContDiffAt ℝ ∞ eval (H,P)
  invariant : ∀ {H P J : Mat n}, H.PosDef → P.PosDef → IsUnit J →
    eval (Jᵀ * H * J, Jᵀ * P * J) = eval (H,P)
  homogeneous : ∀ {H P : Mat n} {t : ℝ}, H.PosDef → P.PosDef → 0 < t →
    eval (t • H,P) = t ^ k * eval (H,P)
  elliptic : ∀ {H P Y : Mat n}, H.PosDef → P.PosDef → Y.PosSemidef →
    eval (H,P) ≤ eval (H + Y,P)

namespace CurvatureFunction

variable {n : ℕ} {k : ℝ} {H P : Mat n} (F : CurvatureFunction n k)

def left (H P : Mat n) : Mat n →L[ℝ] ℝ :=
  (fderiv ℝ F.eval (H,P)).comp (ContinuousLinearMap.inl ℝ _ _)

def right (H P : Mat n) : Mat n →L[ℝ] ℝ :=
  (fderiv ℝ F.eval (H,P)).comp (ContinuousLinearMap.inr ℝ _ _)

theorem chain {h p : ℝ → Mat n} {Y Z : Mat n} {t : ℝ}
    (hh : H.PosDef) (hp : P.PosDef) (hd : HasDerivAt h Y t) (hd' : HasDerivAt p Z t)
    (he : H = h t) (he' : P = p t) :
    HasDerivAt (fun s ↦ F.eval (h s,p s)) (F.left H P Y + F.right H P Z) t := by
  have hf := ((F.smooth hh hp).differentiableAt (by simp)).hasFDerivAt
  have hc := hf.comp_hasDerivAt_of_eq t (hd.prodMk hd') (Prod.ext he he')
  rw [show (Y,Z) = (Y,0) + (0,Z) by simp, map_add] at hc
  exact hc

/-- Euler's identity by scaling the radii and keeping the metric fixed. -/
theorem euler (hh : H.PosDef) (hp : P.PosDef) : F.left H P H = k * F.eval (H,P) := by
  have hd := F.chain hh hp ((hasDerivAt_id' (1:ℝ)).smul_const H)
    (hasDerivAt_const (1:ℝ) P) (by simp) rfl
  simp only [one_smul, map_zero, add_zero] at hd
  have hg := ((hasDerivAt_id' (1:ℝ)).rpow_const (p := k)
    (Or.inl one_ne_zero)).mul_const (F.eval (H,P))
  have he := hd.unique (hg.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
    exact F.homogeneous hh hp ht))
  simpa using he

theorem left_nonneg (hh : H.PosDef) (hp : P.PosDef) (b : E n) :
    0 ≤ F.left H P (outer b b) := by
  have hd := F.chain hh hp (((hasDerivAt_id' (0:ℝ)).smul_const (outer b b)).const_add H)
    (hasDerivAt_const (0:ℝ) P) (by simp) rfl
  simp only [one_smul, map_zero, add_zero] at hd
  apply along_nonneg hd
  intro t ht
  simp only [zero_smul, add_zero]
  exact F.elliptic hh hp ((outer_psd b).smul ht.1)

/-- Differentiate the change of basis I + t a bᵀ. -/
theorem link (hh : H.PosDef) (hp : P.PosDef) {a : E n} {r : ℝ}
    (hr : act H a = r • act P a) (b : E n) :
    r * F.left H P (symOuter (act P a) b) + F.right H P (symOuter (act P a) b) = 0 := by
  have hd := F.chain hh hp (congr_line hh.isHermitian a b) (congr_line hp.isHermitian a b)
    (by simp) (by simp)
  have he := hd.unique ((hasDerivAt_const (0:ℝ) (F.eval (H,P))).congr_of_eventuallyEq (by
    have hc : ContinuousAt (fun t : ℝ ↦ 1 + t * ⟪b,a⟫) 0 := by fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds (by simp : (0:ℝ) < 1 + 0 * ⟪b,a⟫))] with t ht
    apply F.invariant hh hp
    rw [Matrix.isUnit_iff_isUnit_det, outer, det_rank_one]
    exact isUnit_iff_ne_zero.mpr ht.ne'))
  rwa [hr, symOuter_smul, map_smul, smul_eq_mul] at he

end CurvatureFunction

end CapillaryCurvature
