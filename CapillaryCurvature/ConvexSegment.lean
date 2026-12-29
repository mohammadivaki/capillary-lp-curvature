import CapillaryCurvature.ConvexInverse
import CapillaryCurvature.ConvexSum

/-! # The tangent bound along a segment of positive definite forms -/

noncomputable section

open CapillaryLp Matrix Set Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.QuotientEK

variable {n k : ℕ} {X Y P Q : Mat n}

variable {J : Mat n} {d : Fin n → ℝ} {t : ℝ}

private theorem unit_frame (hx : X.PosDef) (he : X = J * Jᵀ) : IsUnit J.det := by
  have hh : IsUnit (J.det * Jᵀ.det) := by
    rw [← det_mul, ← he]
    exact isUnit_iff_ne_zero.mpr hx.det_pos.ne'
  exact isUnit_of_mul_isUnit_left hh

private theorem positive_diagonal (hj : IsUnit J.det) (hy : Y.PosDef)
    (he : Y = J * diagonal d * Jᵀ) : ∀ i, 0 < d i := by
  have hi : IsUnit J⁻¹ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv]
    exact hj.inv
  have hl := hy.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hi)
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, he, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hj,Matrix.one_mul, Matrix.mul_assoc,
    ← transpose_mul,Matrix.nonsing_inv_mul _ hj, transpose_one, Matrix.mul_one] at hl
  exact posDef_diagonal_iff.mp hl

def step (d : Fin n → ℝ) (t : ℝ) (i : Fin n) := 1 + t * (d i - 1)

private theorem segment (he : X = J * Jᵀ) (hf : Y = J * diagonal d * Jᵀ) (t : ℝ) :
    X + t • (Y-X) = J * diagonal (step d t) * Jᵀ := by
  have hd : diagonal (step d t) = 1 + t • (diagonal d - 1) := by
    ext i j
    by_cases h : i = j <;> simp [step,h]
  rw [he, hf, hd, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul]

private theorem segment_value (k : ℕ) (hj : IsUnit J.det) (hp : P.PosDef)
    (he : X = J * Jᵀ) (hf : Y = J * diagonal d * Jᵀ)
    (ht : ∀ i, 0 < step d t i) :
    value k (X + t • (Y-X)) P =
      md k (∑ i, factor (d i) t • vecMulVec (fun j ↦ J⁻¹ᵀ j i) (fun j ↦ J⁻¹ᵀ j i))
        P⁻¹ * P.det := by
  have hu : IsUnit Jᵀ := by
    rwa [Matrix.isUnit_iff_isUnit_det, det_transpose]
  have hl := (PosDef.diagonal ht).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu)
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at hl
  have hm : (diagonal (step d t))⁻¹ = diagonal (fun i ↦ factor (d i) t) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (ht i).ne'
  rw [segment he hf, value_inverse k hl hp, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    ← transpose_nonsing_inv, hm, ← Matrix.mul_assoc,
    ← congr_diag_sum J⁻¹ᵀ (fun i ↦ factor (d i) t), transpose_transpose]

theorem segment_supported (hn : 0 < n) (k : ℕ) (hx : X.PosDef) (hy : Y.PosDef)
    (hp : P.PosDef) :
    Supported (fun t : ℝ ↦ value k (X + t • (Y-X)) P) := by
  obtain ⟨J,d,he,hf,_⟩ := simultaneous hx hy.isHermitian
  have hj := unit_frame hx he
  have hd := positive_diagonal hj hy hf
  let C (i : Fin n) := vecMulVec (fun j ↦ J⁻¹ᵀ j i) (fun j ↦ J⁻¹ᵀ j i)
  have hc (i : Fin n) : (C i).PosSemidef := posSemidef_vecMulVec_self _
  obtain ⟨a,ha,hb⟩ := (supported_sum hn k hp.inv.posSemidef hd C hc).mul hp.det_pos.le
  refine ⟨a,ha.congr_of_eventuallyEq ?_,?_⟩
  · have hs : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < step d t i := by
      rw [eventually_all]
      intro i
      have hh : ContinuousAt (fun t : ℝ ↦ step d t i) 0 := by unfold step; fun_prop
      exact hh.eventually (lt_mem_nhds (by simp [step]))
    exact hs.mono fun _ ht ↦ segment_value k hj hp he hf ht
  · have h₀ (i : Fin n) : 0 < step d 0 i := by simp [step]
    have h₁ (i : Fin n) : 0 < step d 1 i := by simpa [step] using hd i
    dsimp only
    rw [segment_value k hj hp he hf h₁, segment_value k hj hp he hf h₀]
    exact hb

end CapillaryCurvature.QuotientEK
