import CapillaryCurvature.StartDerivative

/-! # The curvature equation on the even Hölder spaces

The domain has four derivatives. The interior target has two derivatives
and the boundary target is the trace space of order three. -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace CapillaryLp.DiskSpace.HolderModel Set Filter Topology
open scoped NNReal ContDiff

namespace CapillaryCurvature.Start

variable {n k : ℕ} {R p : ℝ} {α : ℝ≥0} {φ s v : E n → ℝ} {x : E n}
    {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {z z₀ : M.Even}

/-- A realization of the residual and the Robin condition. -/
structure System (M : HolderModel n R α 4 ℝ) (N : HolderModel n R α 2 ℝ)
    (J : HolderModel n R α 3 ℝ) (k : ℕ) (p : ℝ) (φ : E n → ℝ) where
  range : RangeCondition R α
  interior : M.Even → N.Even
  boundary : M.Even →L[ℝ] J.Boundary
  smooth : ∀ z, Positive R (M.function z) → ContDiffAt ℝ ∞ interior z
  value : ∀ z s, Positive R (M.function z) → C2 R s → EqOn (M.function z) s (disk n R) →
    EqOn (N.function (interior z)) (residual k p φ s) (disk n R)
  robin : ∀ z (x : Rim n R), J.boundaryAt x (boundary z) =
    M.gradient z x (mu R x) - R⁻¹ * M.function z x

private theorem apply_product {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : Y →L[ℝ] Y →L[ℝ] Y)
    {f g : X → Y} {a : X} (hf : ContDiffAt ℝ ∞ f a) (hg : ContDiffAt ℝ ∞ g a) :
    ContDiffAt ℝ ∞ (fun z => A (f z) (g z)) a :=
  (A.contDiff.contDiffAt.comp a hf).clm_apply hg

theorem system_nonempty (M : HolderModel n R α 4 ℝ) (N : HolderModel n R α 2 ℝ)
    (J : HolderModel n R α 3 ℝ) (hr : RangeCondition R α)
    (hk : 1 ≤ k) (hkn : k < n) (hp : 1 ≤ p)
    (hs : Smooth R φ) (hf : Positive R φ) (he : EvenOn R φ) :
    Nonempty (System M N J k p φ) := by
  obtain ⟨O⟩ := operators_nonempty M N k hr
  obtain ⟨S⟩ := operators_nonempty M N n hr
  obtain ⟨T⟩ := operators_nonempty M N (n-k) hr
  obtain ⟨F⟩ := family_nonempty O J hk hkn hs hf he p
  obtain ⟨A,hA⟩ := N.bilinear hr
  refine ⟨⟨hr,fun z => S.S z - A (T.S z) (F.power (p,z)), F.boundary,
    fun z hz => ?_,fun z s hz hc hv x hx => ?_,F.robin⟩⟩
  · have hb : ContDiffAt ℝ ∞ (fun y => F.power (p,y)) z :=
      (F.rhs.smooth (p,z) hz).comp z (contDiffAt_const.prodMk contDiffAt_id)
    exact S.smooth.contDiffAt.sub (apply_product A T.smooth.contDiffAt hb)
  rw [← N.atPoint_apply ⟨x,hx⟩,map_sub,N.atPoint_apply,N.atPoint_apply,
    S.symmetric _ _ hc hv hx,hA _ _ hx]
  simp only [T.symmetric _ _ hc hv hx,F.rhs.apply p z hz hx,
    hv hx,psi_end hk hp]
  rfl

namespace System

variable (F : System M N J k p φ)

def equation (z : M.Even) := (F.interior z,F.boundary z)

def linearization (z : M.Even) : M.Even →L[ℝ] N.Even × J.Boundary :=
  (fderiv ℝ F.interior z).prod F.boundary

theorem has_deriv (hz : Positive R (M.function z₀)) :
    HasFDerivAt F.equation (F.linearization z₀) z₀ :=
  ((F.smooth z₀ hz).differentiableAt (by simp)).hasFDerivAt.prodMk F.boundary.hasFDerivAt

theorem boundary_value (hv : C2 R v) (he : EqOn (M.function z) v (disk n R)) (x : Rim n R) :
    J.boundaryAt x (F.boundary z) = fderiv ℝ v x (mu R x) - R⁻¹ * v x := by
  have hx := mem_disk.mpr x.2.le
  rw [F.robin,M.grad_eq F.range.pos (by decide) he hv hx,he hx]

theorem equation_zero_iff (hk : k ≤ n) {u : E n → ℝ} (hu : Cap R u) (hp : Positive R u)
    (he : EqOn (M.function z) (support u) (disk n R)) :
    F.equation z = 0 ↔ Solution R k p φ u := by
  have hz : Positive R (M.function z) := fun x hx => by rw [he hx]; exact support_pos hp _ hx
  have hc : C2 R (support u) := fun x hx => support_cd2 (hu.reg _ hx)
  have hi := F.value z _ hz hc he
  constructor
  · intro h
    have hh : F.interior z = 0 := congrArg Prod.fst h
    refine ⟨hu,hp,fun x hx => (residual_zero_iff hk (hu.Hess_posDef hx)).mp ?_⟩
    rw [← hi hx,hh,← N.atPoint_apply ⟨x,hx⟩,map_zero]
  · intro h
    refine Prod.ext (N.ext_even F.range.pos fun x hx => ?_) (J.boundary_ext fun x => ?_)
    · change N.function (F.interior z) x = N.function 0 x
      rw [hi hx,← N.atPoint_apply ⟨x,hx⟩,map_zero]
      exact (residual_zero_iff hk (hu.Hess_posDef hx)).mpr (h.eqn x hx)
    change J.boundaryAt x (F.boundary z) = J.boundaryAt x 0
    rw [F.boundary_value hc he x,map_zero,← boundary_spherical F.range.pos
      (hc.diff (mem_disk.mpr x.2.le)),lift_support,boundaryOp,hu.robin _ x.2,sub_self,mul_zero]

end System

end CapillaryCurvature.Start
