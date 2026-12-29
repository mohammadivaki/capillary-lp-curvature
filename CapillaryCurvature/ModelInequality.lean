import CapillaryCurvature.ModelData
import CapillaryLp.Maclaurin

/-! # The pointwise comparison for the model equation

Write Hⱼ for the normalized mean curvatures and b for the k-th root of Hₖ.
Maclaurin's inequalities give b ≤ H₁ and Hₖ₊₁ ≤ b Hₖ. -/
noncomputable section

open CapillaryLp Set

namespace CapillaryCurvature

variable {n k : ℕ} {R p : ℝ} {u : E n → ℝ} {x : E n}

private theorem maclaurin_pair {A B : Mat n} {b : ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hk : 1 ≤ k) (hkn : k < n)
    (hb : 0 < b) (he : md k A B = b^k * B.det) :
    b * B.det ≤ md 1 A B ∧ md (k+1) A B ≤ b * md k A B := by
  have hd := hB.det_pos
  constructor
  · have h := md_maclaurin hA hB hk hkn.le hk
    rw [he,pow_one] at h
    apply le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (md_pos hA hB _).le
    rw [mul_pow]
    convert h using 1
    rw [← mul_assoc, mul_comm _ (b^k),mul_assoc,← pow_succ,Nat.sub_add_cancel hk]
  · have h := md_maclaurin hA hB (by omega : 1 ≤ k+1) hkn (Nat.le_succ k)
    rw [Nat.add_sub_cancel_left,pow_one,pow_succ (md k A B)] at h
    apply le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (mul_pos hb (md_pos hA hB _)).le
    apply le_of_mul_le_mul_left _ hd
    exact h.trans_eq (by rw [mul_pow,he]; ring)

private theorem model_sign {U M D : ℝ} (hk : 1 ≤ k) (hp : 1 < p) (hpk : p < k+1)
    (hu : 0 < U) (hm : 0 < M) (hd : 0 < D) :
    let b := (U / M) ^ ((1-p)/(k:ℝ))
    let P := (U * b - M) * (D - (U / M) ^ (1-p) * D)
    0 ≤ P ∧ (P = 0 → U = M) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he : 0 < (1-p)/(k:ℝ) + 1 := by
    rw [← neg_lt_iff_pos_add,lt_div_iff₀ hk']
    linarith
  have hr := div_pos hu hm
  have hv : U * (U / M) ^ ((1-p)/(k:ℝ)) = (U / M) ^ ((1-p)/(k:ℝ) + 1) * M := by
    rw [Real.rpow_add_one hr.ne',mul_assoc,div_mul_cancel₀ _ hm.ne',mul_comm]
  dsimp only
  rw [hv]
  rcases lt_trichotomy U M with h|h|h
  · have h₁ := (div_lt_one hm).mpr h
    have hl := Real.rpow_lt_one hr.le h₁ he
    have hh := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr h₁ (sub_neg.mpr hp)
    have hpos := mul_pos_of_neg_of_neg
      (sub_neg.mpr (mul_lt_of_lt_one_left hm hl)) (sub_neg.mpr (lt_mul_of_one_lt_left hd hh))
    exact ⟨hpos.le,fun h => (hpos.ne' h).elim⟩
  · simp [h,div_self hm.ne']
  · have h₁ := (one_lt_div hm).mpr h
    have hl := Real.one_lt_rpow h₁ he
    have hh := Real.rpow_lt_one_of_one_lt_of_neg h₁ (sub_neg.mpr hp)
    have hpos := mul_pos
      (sub_pos.mpr (lt_mul_of_one_lt_left hm hl)) (sub_pos.mpr (mul_lt_of_lt_one_left hd hh))
    exact ⟨hpos.le,fun h => (hpos.ne' h).elim⟩

/-- The two sides have equal integrals by the capillary Minkowski identities.
Pointwise equality forces the two supports to coincide. -/
theorem Solution.model_comparison (h : Solution R k p (modelData k R p) u)
    (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hx : x ∈ disk n R) :
    let L := model R x * area n u x + u x * area (n-(k+1)) u x
    let T := u x * area (n-1) u x + model R x * area (n-k) u x
    L ≤ T ∧ (L = T → u x = model R x) := by
  let b := (u x / model R x) ^ ((1-p)/(k:ℝ))
  have hu := h.pos _ hx
  have hm := model_pos hR x
  have hb : 0 < b := Real.rpow_pos_of_pos (div_pos hu hm) _
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he := h.model_area hR hkn.le hx
  have hb' : area (n-k) u x = b^k * area n u x := by
    unfold b
    rw [← Real.rpow_mul_natCast (div_pos hu hm).le,div_mul_cancel₀ _ hk'.ne',he]
  have hw (j : ℕ) (hj : j ≤ n) : md j (Hess w x) (Hess u x) = area (n-j) u x :=
    md_rev _ _ hj
  have hd : (Hess u x).det = area n u x := (md_top _ _).symm
  have hv := maclaurin_pair (Hess_w_pos x) (h.cap.Hess_posDef hx) hk hkn hb
    (by rw [hw _ hkn.le,hd,hb'])
  rw [hw 1 (by omega),hw k hkn.le,hw (k+1) hkn,hd] at hv
  have hs := model_sign hk hp hpk hu hm (area_pos h.cap n hx)
  rw [← he] at hs
  dsimp only at hs ⊢
  change 0 ≤ (u x * b - model R x) * (area n u x - area (n-k) u x) ∧ _ at hs
  have h₁ := mul_le_mul_of_nonneg_left hv.1 hu.le
  have h₂ := mul_le_mul_of_nonneg_left hv.2 hu.le
  refine ⟨by linarith only [hs.1,h₁,h₂],fun heq => hs.2 ?_⟩
  change (u x * b - model R x) * (area n u x - area (n-k) u x) = 0
  linarith only [hs.1,h₁,h₂,heq]

end CapillaryCurvature
