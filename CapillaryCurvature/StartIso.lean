import CapillaryCurvature.StartSystem

/-! # Invertibility of the linearization at the model cap

After multiplying the interior component by the binomial coefficient
we obtain the known linearization of the power problem at the model.
The Robin component is unchanged. -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace CapillaryLp.DiskSpace.HolderModel Set Filter Topology
open scoped NNReal ContDiff

namespace CapillaryCurvature.Start

variable {n k : ℕ} {R p : ℝ} {α : ℝ≥0} {φ s v : E n → ℝ} {x : E n}
    {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {z z₀ : M.Even}

variable (F : System M N J k p (modelData k R p))

theorem model_positive_at (hR : 0 < R) (he : EqOn (M.function z₀) (ell R) (disk n R)) :
    Positive R (M.function z₀) := fun x hx => by rw [he hx]; exact ell_pos hR _

theorem System.interior_deriv (hk : 1 ≤ k) (hkn : k < n)
    (he : EqOn (M.function z₀) (ell R) (disk n R)) (hv : C2 R v)
    (he' : EqOn (M.function z) v (disk n R)) :
    EqOn (N.function (F.linearization z₀ z).1) (variation k R p v) (disk n R) := by
  intro x hx
  have hp := model_positive_at F.range.pos he
  let g (t : ℝ) := z₀ + t • z
  have hg : HasDerivAt g z 0 := affine_deriv _ _
  have hs : HasFDerivAt F.interior (fderiv ℝ F.interior z₀) (g 0) := by
    rw [show g 0 = z₀ by simp [g]]
    exact ((F.smooth z₀ hp).differentiableAt (by simp)).hasFDerivAt
  have ht := (N.atPoint ⟨x,hx⟩).hasFDerivAt.comp_hasDerivAt 0 (hs.comp_hasDerivAt 0 hg)
  have hg' : ∀ᶠ t : ℝ in 𝓝 0, Positive R (M.function (g t)) :=
    hg.continuousAt.eventually ((M.positive_open F.range.low).eventually_mem
      (show g 0 ∈ {y | Positive R (M.function y)} by simpa [g] using hp))
  rw [← N.atPoint_apply ⟨x,hx⟩]
  refine ht.unique ((model_deriv F.range.pos hk hkn p (hv _ hx)).congr_of_eventuallyEq ?_)
  filter_upwards [hg'] with t ht'
  rw [Function.comp_apply,Function.comp_apply,N.atPoint_apply]
  exact F.value _ _ ht' (fun y hy => (ell_cd2 R y).add ((hv _ hy).const_smul t))
    (function_line he he' t) hx

private theorem scale_bijective {X Y Z : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f g : X → Y × Z)
    {c : ℝ} (hc : 0 < c) (hg : Function.Bijective g)
    (he : ∀ x, g x = (c • (f x).1,(f x).2)) : Function.Bijective f := by
  constructor
  · intro x y heq
    apply hg.1
    rw [he x,he y,heq]
  · rintro ⟨y,z⟩
    obtain ⟨x,hx⟩ := hg.2 (c • y,z)
    rw [he x,Prod.mk.injEq] at hx
    exact ⟨x,Prod.ext (smul_right_injective Y hc.ne' hx.1) hx.2⟩

private def powerData (k : ℕ) (R p : ℝ) (x : E n) :=
  (n.choose k:ℝ)^2 * modelData k R p x

private theorem power_solves (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hp : 1 ≤ p) :
    Solves R k p (psi k p (powerData (n:=n) k R p) p) (model R) := by
  rw [psi_end hk hp]
  refine ⟨model_cap _ _,model_positive n hR,fun x _ => ?_⟩
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have he := Real.rpow_pos_of_pos (ell_pos hR x) (p-1)
  rw [sigma_model,powerData,modelData]
  change (n.choose k:ℝ) = ell R x ^ (p-1) * _
  field_simp

/-- The linearization of the full interior and Robin system is invertible
from the even space of order four onto the spaces of orders two and three. -/
theorem System.initial_iso (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (he : EqOn (M.function z₀) (ell R) (disk n R)) :
    (F.linearization z₀).IsInvertible := by
  have hr := F.range
  have hR := hr.pos
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have hs : Smooth R (powerData (n:=n) k R p) :=
    fun x hx => contDiffAt_const.mul (modelData_smooth hR hkn.le p x hx)
  have hf : Positive R (powerData (n:=n) k R p) :=
    fun x hx => mul_pos (sq_pos_of_pos hc) (modelData_positive hR hkn.le p x hx)
  have hv : EvenOn R (powerData (n:=n) k R p) :=
    fun x hx => by rw [powerData,powerData,modelData_even n k R p x hx]
  have hb : Background R k (model (n:=n) R) :=
    ⟨hk,hkn,fun _ _ => (model_smooth R).contDiffAt,model_cap n R,
      model_positive n hR,model_even n R⟩
  have hq := power_solves hR hk hkn hp.le
  obtain ⟨O⟩ := operators_nonempty M N k hr
  obtain ⟨H⟩ := family_nonempty O J hk hkn hs hf hv p
  apply ContinuousLinearMap.isInvertible_iff_bijective.mpr
  refine scale_bijective _ _ hc (H.bijective hb hq hp.le hpk he) (fun z => ?_)
  obtain ⟨v,hv,_,_,hv'⟩ := M.representative hr (by decide) z
  refine Prod.ext (N.ext_even hR ?_) (J.boundary_ext fun x => ?_)
  · intro x hx
    change N.function (H.linearization p z₀ z).1 x =
      N.function ((n.choose k:ℝ) • (F.linearization z₀ z).1) x
    rw [H.interior_value hkn.le hq he hv hv' hx,variation_shifted hR (by omega) hkn.le,
      ← N.atPoint_apply ⟨x,hx⟩,map_smul,N.atPoint_apply,F.interior_deriv hk hkn he hv hv' hx]
    rfl
  change J.boundaryAt x (H.boundary z) = J.boundaryAt x (F.boundary z)
  rw [H.robin,F.robin]

end CapillaryCurvature.Start
