import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # A smooth reciprocal away from zero -/

noncomputable section

open scoped ContDiff

namespace CapillaryCurvature.Continuation.Symbol

def reciprocal (a : ℝ) (x : ℝ) :=
  (Real.smoothTransition (x/a) * x + (1 - Real.smoothTransition (x/a)) * a)⁻¹

theorem reciprocal_smooth {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (reciprocal a) := by
  let t (r : ℝ) := Real.smoothTransition (r/a)
  have ht : ContDiff ℝ ∞ t := Real.smoothTransition.contDiff.comp (contDiff_id.div_const a)
  have hp (r : ℝ) : 0 < t r * r + (1 - t r) * a := by
    rcases le_or_gt r 0 with hr|hr
    · simp [t,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hr ha.le),ha]
    exact add_pos_of_pos_of_nonneg (mul_pos (Real.smoothTransition.pos_of_pos (div_pos hr ha)) hr)
      (mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)) ha.le)
  exact ((ht.mul contDiff_id).add ((contDiff_const.sub ht).mul contDiff_const)).inv
    (fun r => (hp r).ne')

theorem reciprocal_eq {a x : ℝ} (ha : 0 < a) (hx : a < x) : reciprocal a x = x⁻¹ := by
  simp [reciprocal,Real.smoothTransition.one_of_one_le ((one_le_div ha).mpr hx.le)]

end CapillaryCurvature.Continuation.Symbol
