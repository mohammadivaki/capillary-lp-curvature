import CapillaryCurvature.BoundaryPair
import CapillaryLp.TraceNorm

/-! # The linear homotopy of the prescribed data -/

noncomputable section

open Set Metric Filter Topology CapillaryLp
open scoped ContDiff

namespace CapillaryCurvature

variable {n : ℕ} {R t : ℝ} {x : E n} {f g : E n → ℝ}

def path (f g : E n → ℝ) (t : ℝ) (x : E n) := (1-t) * f x + t * g x

@[simp] theorem path_zero (f g : E n → ℝ) : path f g 0 = f := by
  ext x
  simp [path]

@[simp] theorem path_one (f g : E n → ℝ) : path f g 1 = g := by
  ext x
  simp [path]

theorem path_pos (hf : Positive R f) (hg : Positive R g) (ht : t ∈ Icc (0:ℝ) 1) :
    Positive R (path f g t) := by
  intro x hx
  rcases ht.1.eq_or_lt with h | h
  · rw [← h,path_zero]
    exact hf _ hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hf x hx).le)
    (mul_pos h (hg x hx))

theorem path_even (hf : EvenOn R f) (hg : EvenOn R g) (t : ℝ) :
    EvenOn R (path f g t) := by
  intro x hx
  rw [path,path,hf x hx,hg x hx]

theorem path_smooth (hf : Smooth R f) (hg : Smooth R g) (t : ℝ) :
    Smooth R (path f g t) := fun x hx =>
  (contDiffAt_const.mul (hf x hx)).add (contDiffAt_const.mul (hg x hx))

theorem path_joint (hf : Smooth R f) (hg : Smooth R g) (t : ℝ) (hx : x ∈ disk n R) :
    ContDiffAt ℝ ∞ (Function.uncurry (path f g)) (t,x) :=
  ((contDiffAt_const.sub contDiffAt_fst).mul ((hf x hx).comp (t,x) contDiffAt_snd)).add
    (contDiffAt_fst.mul ((hg x hx).comp (t,x) contDiffAt_snd))

theorem path_global (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (Function.uncurry (path f g)) := by
  unfold Function.uncurry path
  fun_prop

theorem path_joint_c2 (hf : Smooth R f) (hg : Smooth R g) :
    ∀ z ∈ Icc (0:ℝ) 1 ×ˢ disk n R, ContDiffAt ℝ 2 (Function.uncurry (path f g)) z :=
  fun z hz => (path_joint hf hg z.1 hz.2).of_le (by simp)

/-- Bounds for all values along the homotopy, including the endpoints. -/
theorem path_bounds (hf : Positive R f) (hg : Positive R g) (hf' : Smooth R f)
    (hg' : Smooth R g) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ disk n R,
      a ≤ path f g t x ∧ path f g t x ≤ b := by
  have hc : ContinuousOn (Function.uncurry (path f g)) (Icc (0:ℝ) 1 ×ˢ disk n R) :=
    fun z hz => (path_joint hf' hg' z.1 hz.2).continuousAt.continuousWithinAt
  have hs := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (disk_compact n R)
  obtain ⟨a,ha,hl⟩ := compact_positive hs hc (fun z hz => path_pos hf hg hz.1 _ hz.2)
  obtain ⟨b,hb⟩ := hs.bddAbove_image hc
  refine ⟨a,max 1 b,ha,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro t ht x hx
  exact ⟨hl (t,x) ⟨ht,hx⟩, (hb ⟨(t,x),⟨ht,hx⟩,rfl⟩).trans (le_max_right ..)⟩

/-- A single bound on the squared spherical logarithmic gradient suffices
for all parameters in the gradient estimate. -/
theorem path_gradSq_bound (hn : 1 ≤ n) (hf : Positive R f) (hg : Positive R g)
    (hf' : Smooth R f) (hg' : Smooth R g) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ disk n R,
      gradSq (path f g t) x / path f g t x ^ 2 ≤ L := by
  obtain ⟨a,_,ha,_,hl⟩ := path_bounds hf hg hf' hg'
  obtain ⟨B,hB,hb⟩ := TraceEstimate.pair_family hn (isCompact_Icc.prod (disk_compact n R))
    (path_joint_c2 hf' hg')
  refine ⟨B^2 / a^2,by positivity,?_⟩
  intro t ht x hx
  rw [gradSq_eq_gradPair]
  exact div_le_div₀ (sq_nonneg _) (hb (t,x) ⟨ht,hx⟩) (sq_pos_of_pos ha)
    (pow_le_pow_left₀ ha.le (hl t ht x hx).1 2)

private theorem path_second_continuous (hf : Smooth R f) (hg : Smooth R g) :
    ContinuousOn (fun z : ℝ × E n => D2 (path f g z.1) z.2) (Icc (0:ℝ) 1 ×ˢ disk n R) := by
  let S := Icc (0:ℝ) 1 ×ˢ disk n R
  let G (t : ℝ) (x : E n) := fderiv ℝ (path f g t) x
  have hc : ∀ z ∈ S, ContDiffAt ℝ 1 (Function.uncurry G) z :=
    fun z hz => cd_partial (F:=path f g) (y₀:=z.1) (x:=z.2) (path_joint_c2 hf hg z hz)
  have hc' : ContinuousOn (fun z : ℝ × E n => D2 (path f g z.1) z.2) S := by
    intro z hz
    let H (p : ℝ × E n) := G p.1
    have hh : ContDiffAt ℝ 1 (Function.uncurry H) (z,z.2) :=
      (hc z hz).comp (z,z.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact (hh.fderiv (g:=Prod.snd) (m:=0) contDiffAt_snd (by norm_num)).continuousAt.continuousWithinAt
  exact hc'

/-- Bounds for the first two spatial derivatives in the cap chart. -/
theorem path_derivative_bounds (hf : Smooth R f) (hg : Smooth R g) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ disk n R,
      ‖fderiv ℝ (path f g t) x‖ ≤ B ∧ ‖D2 (path f g t) x‖ ≤ B := by
  let S := Icc (0:ℝ) 1 ×ˢ disk n R
  have hS : IsCompact S := isCompact_Icc.prod (disk_compact n R)
  have hd : ContinuousOn (fun z : ℝ × E n => fderiv ℝ (path f g z.1) z.2) S := fun z hz =>
    (cd_partial (F:=path f g) (y₀:=z.1) (x:=z.2) (path_joint_c2 hf hg z hz)).continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := hS.bddAbove_image hd.norm
  have hd' : ContinuousOn (fun z : ℝ × E n => ‖D2 (path f g z.1) z.2‖) S :=
    ContinuousOn.norm (E:=E n →L[ℝ] E n →L[ℝ] ℝ)
      (f:=fun z : ℝ × E n => D2 (path f g z.1) z.2) (path_second_continuous hf hg)
  obtain ⟨B,hB⟩ := hS.bddAbove_image hd'
  refine ⟨max 1 (max A B),zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro t ht x hx
  exact ⟨(hA ⟨(t,x),⟨ht,hx⟩,rfl⟩).trans ((le_max_left ..).trans (le_max_right ..)),
    (hB ⟨(t,x),⟨ht,hx⟩,rfl⟩).trans ((le_max_right ..).trans (le_max_right ..))⟩

theorem path_log_laplace_bound (hn : 1 ≤ n) (hf : Positive R f) (hg : Positive R g)
    (hf' : Smooth R f) (hg' : Smooth R g) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ disk n R,
      -(n*D) ≤ TraceEstimate.laplace (fun y => Real.log (path f g t y)) x := by
  let F (t : ℝ) (x : E n) := Real.log (path f g t x)
  have hc : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ disk n R, ContDiffAt ℝ 2 (Function.uncurry F) z := by
    intro z hz
    exact (path_joint_c2 hf' hg' z hz).log (path_pos hf hg hz.1 _ hz.2).ne'
  obtain ⟨D,hD,hh⟩ := TraceEstimate.laplace_family hn (isCompact_Icc.prod (disk_compact n R)) hc
  exact ⟨D,hD,fun t ht x hx => hh (t,x) ⟨ht,hx⟩⟩

end CapillaryCurvature
