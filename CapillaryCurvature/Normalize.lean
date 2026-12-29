import CapillaryCurvature.Domain

/-! # Normalizing the determinant residual by the complementary symmetric function -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace CapillaryLp.DiskSpace.HolderModel Set Filter Topology
open scoped NNReal ContDiff

namespace CapillaryCurvature.Continuation

variable {n k : ℕ} {R p C c δ : ℝ} {α : ℝ≥0} {φ f g s : E n → ℝ} {x : E n}
    {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {z z₀ : M.Even} {O : Operators M N n}


structure Normalizer (M : HolderModel n R α 4 ℝ) (N : HolderModel n R α 2 ℝ) (k : ℕ) where
  D : Operators M N (n-k)
  op : M.Even → N.Even →L[ℝ] N.Even
  smooth : ∀ z, Positive R (N.function (D.S z)) → ContDiffAt ℝ ∞ op z
  value : ∀ z, Positive R (N.function (D.S z)) → ∀ y x, x ∈ disk n R →
    N.function (op z y) x =
      ((n.choose k : ℝ) / N.function (D.S z) x) * N.function y x

set_option backward.isDefEq.respectTransparency false in
theorem normalizer_nonempty (M : HolderModel n R α 4 ℝ) (N : HolderModel n R α 2 ℝ)
    (hr : RangeCondition R α) (k : ℕ) : Nonempty (Normalizer M N k) := by
  obtain ⟨D⟩ := operators_nonempty M N (n-k) hr
  obtain ⟨P,hP⟩ := N.power_exists hr
  obtain ⟨A,hA⟩ := N.bilinear hr
  refine ⟨D,fun z => A ((n.choose k:ℝ) • P (-1,D.S z)),fun z hz => ?_,fun z hz y x hx => ?_⟩
  · have hh : ContDiffAt ℝ ∞ (fun v => P (-1,D.S v)) z :=
      (hP.smooth (-1,D.S z) hz).comp z (contDiffAt_const.prodMk D.smooth.contDiffAt)
    have ha : ContDiff ℝ ∞ (fun w : N.Even => (A w : N.Even →L[ℝ] N.Even)) := by
      exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (F := N.Even →L[ℝ] N.Even) A
    exact ha.contDiffAt.comp z ((contDiffAt_const (c:=(n.choose k:ℝ))).smul hh)
  rw [hA _ _ hx]
  simp only [← N.atPoint_apply ⟨x,hx⟩,map_smul,smul_eq_mul]
  simp only [N.atPoint_apply,hP.apply _ _ hz hx,Real.rpow_neg_one,div_eq_mul_inv]

namespace Normalizer
variable (L : Normalizer M N k)

theorem inj (hk : k ≤ n) (hz : Positive R (N.function (L.D.S z)))
    (y : N.Even) (h : L.op z y = 0) : y = 0 := by
  apply N.ext_even L.D.range.pos
  intro x hx
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have he := L.value z hz y x hx
  rw [h,← N.atPoint_apply ⟨x,hx⟩,map_zero] at he
  rw [← N.atPoint_apply ⟨x,hx⟩ 0,map_zero]
  exact (mul_eq_zero.mp he.symm).resolve_left (div_pos hc (hz _ hx)).ne'

theorem model (hk : k ≤ n) (he : EqOn (M.function z) (ell R) (disk n R)) :
    Positive R (N.function (L.D.S z)) ∧ L.op z = ContinuousLinearMap.id ℝ N.Even := by
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hv (x : E n) (hx : x ∈ disk n R) : N.function (L.D.S z) x = n.choose k := by
    rw [L.D.symmetric z (ell R) (fun y _ => ell_cd2 R y) he hx]
    change sigma (n-k) (CapillaryLp.lift (support (CapillaryLp.model R))) x = _
    rw [lift_support,sigma_model,Nat.choose_symm hk]
  have hp : Positive R (N.function (L.D.S z)) := fun x hx => (hv x hx).symm ▸ hc
  refine ⟨hp,?_⟩
  apply ContinuousLinearMap.ext
  intro y
  refine N.ext_even L.D.range.pos fun x hx => ?_
  rw [L.value z hp y x hx,hv _ hx,div_self hc.ne',one_mul]
  rfl

end Normalizer

end CapillaryCurvature.Continuation
