import CapillaryCurvature.UniformFamily
import CapillaryCurvature.Path
import CapillaryCurvature.ModelData

/-! # The hypotheses for the derivative estimates along the prescribed path -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace Set Matrix
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.Estimates

variable {ι : Type} {n k m : ℕ} {R p a b δ B : ℝ} {α : ℝ≥0}
    {U Φ : ι → E n → ℝ} {T : ι → ℝ} {φ : E n → ℝ} {V : E n → E n} {d : Orders n}

theorem right_bound (hr : RangeCondition R α) (hkn : k ≤ n) (hf : Smooth R φ)
    (ht : ∀ i, T i ∈ Icc (0:ℝ) 1) (ha : 0 < a)
    (hv : ∀ i x, x ∈ disk n R → a ≤ support (U i) x ∧ support (U i) x ≤ b)
    (hu : Bounded R α d U) (p : ℝ) :
    Bounded R α d (fun i => rhs p (path (modelData k R p) φ (T i)) (U i)) := by
  have hw := invariant (ι:=ι) hr (n:=n) (f:=fun x => (w x)⁻¹)
    (fun x _ => w_smooth.contDiffAt.inv (w_pos x).ne') d
  have hs : Bounded R α d (fun i => support (U i)) :=
    (hu.mul hw).eq (fun _ _ => (div_eq_mul_inv _ _).symm)
  have hc := hs.map_compact (g:=fun t => t^(p-1)) (isCompact_Icc (a:=a) (b:=b))
    (fun i _ hx => hv i _ hx) (fun _ hx => contDiffAt_id.rpow_const_of_ne (ha.trans_le hx.1).ne')
  have ht₁ := Bounded.constant (f:=T) (M:=1) hr (fun i => by
    rw [Real.norm_of_nonneg (ht i).1,NNReal.coe_one]
    exact (ht i).2) d
  have ht₀ := Bounded.constant (f:=fun i => 1-T i) (M:=1) hr (fun i => by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (ht i).2),NNReal.coe_one]
    exact sub_le_self _ (ht i).1) d
  have h₀ := invariant (ι:=ι) (n:=n) hr (modelData_smooth hr.pos hkn p) d
  exact hc.mul ((ht₀.mul h₀).add (ht₁.mul (invariant hr hf d)))

theorem family_of_path (hr : RangeCondition R α) (hk : 1 ≤ k) (hkn : k < n)
    (hf : Smooth R φ) (ht : ∀ i, T i ∈ Icc (0:ℝ) 1)
    (hs : ∀ i, Smooth R (U i))
    (hu : ∀ i, Solution R k p (path (modelData k R p) φ (T i)) (U i))
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hv : ∀ i x, x ∈ disk n R → (a ≤ support (U i) x ∧ support (U i) x ≤ b) ∧
      ‖D2 (U i) x‖ ≤ B ∧ (Hess (U i) x - δ • Hess w x).PosSemidef)
    {C : ℝ≥0} (hc : ∀ i, HolderOnWith C α (D2 (U i)) (disk n R)) :
    Family R α k p (fun i => path (modelData k R p) φ (T i)) U := by
  let M := b * Real.sqrt (1 + R^2)
  have hm : 0 < M := by unfold M; positivity
  have hM (i : ι) : ∀ x ∈ disk n R, U i x ≤ M := by
    intro x hx
    have hh := (div_le_iff₀ (w_pos x)).mp (show U i x / w x ≤ b from (hv i x hx).1.2)
    exact hh.trans (mul_le_mul_of_nonneg_left (w_le hx) hb.le)
  let D : ℝ≥0 := ⟨max M (max (M/R) B),hm.le.trans (le_max_left _ _)⟩
  have hm' : M ≤ D := le_max_left _ _
  have hg' : M/R ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hb' : B ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hj (i : ι) : JetBound R D (U i) := by
    refine ⟨?_,?_,fun _ hx => (hv i _ hx).2.1.trans hb'⟩
    · intro x hx
      rw [Real.norm_of_nonneg ((hu i).pos _ hx).le]
      exact (hM i _ hx).trans hm'
    · intro x hx
      have hh := (hu i).cap.grad_bound (Nat.zero_lt_of_lt hkn) hr.pos (hM i) hx
      simp only [gradient,LinearIsometryEquiv.norm_map] at hh
      exact ((le_div_iff₀ hr.pos).mpr hh).trans hg'
  have hu' (i : ι) := (hu i).cap.reg
  exact ⟨hr,hk,hkn,hu,hs,fun i => path_smooth (modelData_smooth hr.pos hkn.le p) hf (T i),
    ⟨_,D,fun i => ⟨(hj i).val_holder (hu' i) hr.high.le,(hj i).val⟩⟩,
    ⟨_,D,fun i => ⟨(hj i).first_holder (hu' i) hr.high.le,(hj i).first⟩⟩,
    ⟨C,D,fun i => ⟨hc i,(hj i).second⟩⟩,
    ⟨δ,hd,fun i _ hx => (hv i _ hx).2.2⟩,
    fun _ hu => right_bound hr hkn.le hf ht ha (fun i _ hx => (hv i _ hx).1) hu p⟩

end CapillaryCurvature.Estimates
