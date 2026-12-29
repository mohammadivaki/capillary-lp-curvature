import CapillaryCurvature.GeneralOperator

/-! # Reflection in a principal direction -/

noncomputable section

open CapillaryLp CapillaryLp.TraceEstimate Matrix Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature

namespace CurvatureFunction

variable {n : ℕ} {k : ℝ} {H P : Mat n} {a b d : E n} {r : ℝ}

private theorem outer_mul_outer (a b c d : E n) :
    outer a b * outer c d = ⟪b,c⟫ • outer a d := by
  rw [outer, outer, outer, vecMulVec_mul_vecMulVec, vecMulVec_smul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private def flipAxis (a d : E n) := 1 + (-2:ℝ) • outer a d

private theorem flip_unit (ha : ⟪d,a⟫ = 1) : IsUnit (flipAxis a d) := by
  rw [Matrix.isUnit_iff_isUnit_det, flipAxis, outer, det_rank_one, ha]
  norm_num

private theorem flip_square (ha : ⟪d,a⟫ = 1) : flipAxis a d * flipAxis a d = 1 := by
  rw [flipAxis, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.mul_smul, outer_mul_outer, ha, one_smul]
  module

private theorem flip_form (hh : H.PosDef) (ha : ⟪d,a⟫ = 1) (hr : act H a = r • d) :
    (flipAxis a d)ᵀ * H * flipAxis a d = H := by
  have he : H * outer a d = r • outer d d := by
    change H * vecMulVec a.ofLp d.ofLp = r • vecMulVec d.ofLp d.ofLp
    rw [mul_vecMulVec]
    have hm := congrArg WithLp.ofLp hr
    simp only [act, WithLp.ofLp_toLp, WithLp.ofLp_smul] at hm
    rw [hm, smul_vecMulVec]
  have hs := congrArg Matrix.transpose he
  rw [transpose_mul, hh.isHermitian.isSymm, transpose_smul,
    show (outer d d)ᵀ = outer d d by simp [outer,transpose_vecMulVec]] at hs
  have hj : (flipAxis a d)ᵀ * H = H * flipAxis a d := by
    rw [flipAxis, transpose_add, transpose_one, transpose_smul, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul, hs, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, he]
  rw [hj, Matrix.mul_assoc, flip_square ha, Matrix.mul_one]

private theorem flip_shear (ha : ⟪d,a⟫ = 1) (hb : ⟪b,a⟫ = 0) (t : ℝ) :
    (1 + t • outer a b) * flipAxis a d = flipAxis a d * (1 + (-t) • outer a b) := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul, flipAxis, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    outer_mul_outer, hb, zero_smul, smul_zero, add_zero, Matrix.add_mul, Matrix.one_mul,
    Matrix.smul_mul, outer_mul_outer, ha, one_smul]
  module

private theorem flip_congruence (hh : H.PosDef) (ha : ⟪d,a⟫ = 1) (hr : act H a = r • d)
    (hb : ⟪b,a⟫ = 0) (t : ℝ) :
    (flipAxis a d)ᵀ * ((1 + t • outer a b)ᵀ * H * (1 + t • outer a b)) * flipAxis a d =
    (1 + (-t) • outer a b)ᵀ * H * (1 + (-t) • outer a b) := by
  have he (A B C : Mat n) : Bᵀ * (Aᵀ * C * A) * B = (A*B)ᵀ * C * (A*B) := by
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [he, flip_shear ha hb, ← he, flip_form hh ha hr]

private theorem shear_pos (hh : H.PosDef) (hb : ⟪b,a⟫ = 0) (t : ℝ) :
    ((1 + t • outer a b)ᵀ * H * (1 + t • outer a b)).PosDef := by
  have he : IsUnit (1 + t • outer a b) := by
    rw [Matrix.isUnit_iff_isUnit_det, outer, det_rank_one, hb, mul_zero, add_zero]
    exact isUnit_one
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hh.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit he)


variable (F : CurvatureFunction n k)

/-- Reflection fixes both forms and reverses the shear. The directional
derivative therefore vanishes even at a repeated eigenvalue. -/
theorem left_cross (hh : H.PosDef) (hp : P.PosDef) (ha : ⟪d,a⟫ = 1)
    {s : ℝ} (hr : act H a = r • d) (hs : act P a = s • d) (hpos : 0 < r)
    (hb : ⟪b,a⟫ = 0) : F.left H P (symOuter d b) = 0 := by
  let f (t : ℝ) := F.eval ((1 + t • outer a b)ᵀ * H * (1 + t • outer a b), P)
  have he (t : ℝ) : f t = f (-t) := by
    have hh' := F.invariant (shear_pos hh hb t) hp (flip_unit ha)
    rw [flip_congruence hh ha hr hb, flip_form hp ha hs] at hh'
    exact hh'.symm
  have hd : HasDerivAt f (r * F.left H P (symOuter d b)) 0 := by
    have hd' := F.chain hh hp (congr_line hh.isHermitian a b) (hasDerivAt_const (0:ℝ) P)
      (by simp) rfl
    rwa [hr, symOuter_smul, map_smul, smul_eq_mul, map_zero, add_zero] at hd'
  have hg := hd.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)
  have hz := hd.unique (hg.congr_of_eventuallyEq (Eventually.of_forall he))
  exact (mul_eq_zero.mp (show r * F.left H P (symOuter d b) = 0 from by
    linarith only [hz])).resolve_left hpos.ne'

open Interior.Ortho

variable {x : E n}

theorem dual_link (hh : H.PosDef) (hr : act H a = r • act (Hess w x) a) (b : E n) :
    F.right H (Hess w x) (symOuter (dual x a) b) =
      -(r * F.left H (Hess w x) (symOuter (dual x a) b)) := by
  have he := F.link hh (Hess_w_pos x) hr b
  rw [dual, symOuter_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linear_combination (w x)⁻¹ * he

theorem dual_cross (hh : H.PosDef) (ha : metric x a a = 1)
    (hr : act H a = r • act (Hess w x) a) (hpos : 0 < r)
    (hb : ⟪b,a⟫ = 0) : F.left H (Hess w x) (symOuter (dual x a) b) = 0 := by
  have hs : act (Hess w x) a = w x • dual x a := by
    rw [dual, smul_inv_smul₀ (w_pos x).ne']
  have ht := hr.trans (congrArg (r • ·) hs)
  rw [smul_smul] at ht
  exact F.left_cross hh (Hess_w_pos x) ((dual_pair x a a).trans ha) ht hs
    (mul_pos hpos (w_pos x)) hb

end CurvatureFunction

end CapillaryCurvature
