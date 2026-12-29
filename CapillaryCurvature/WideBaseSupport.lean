import CapillaryLp.TranslatedGauss

/-! # The support of the plane section at every contact angle -/

noncomputable section

open Set Metric Filter Topology CapillaryLp CapillaryLp.Wide
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature.BasePlane

variable {n : ℕ} {θ : ℝ} {Γ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {v y : E (n+1)}

/-- The unit sphere of the horizontal hyperplane. -/
def directions (n : ℕ) := {v ∈ ground n | ‖v‖ = 1}

/-- The intersection of the enclosed body and the horizontal hyperplane. -/
def face (K : Solid (n+1)) := (K : Set (E (n+1))) ∩ ground n

/-- The ordinary support function of the base. -/
def support (K : Solid (n+1)) (v : E (n+1)) :=
  sSup ((fun y => ⟪y,v⟫) '' face K)

def contactPoint (θ : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) (v : E (n+1)) :=
  inverseNormal θ Γ ν (Real.sin θ • v)

theorem rim (θ : ℝ) (hv : v ∈ directions n) : Real.sin θ • v ∈ unitCap n θ := by
  have he : ⟪v,vertical n⟫ = 0 := hv.1
  rw [mem_unitCap]
  refine ⟨show 0 ≤ ⟪Real.sin θ • v, vertical n⟫ by rw [real_inner_smul_left,he,mul_zero], ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [translate,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,he,
    norm_smul,norm_smul,hv.2,vertical_unit,mul_one,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  linarith [Real.sin_sq_add_cos_sq θ]

theorem contact_mem (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hv : v ∈ directions n) :
    contactPoint θ Γ ν v ∈ Γ ∧ contactPoint θ Γ ν v ∈ face K := by
  have hx := (inverse_right h hθ (rim θ hv)).1
  refine ⟨hx,h.mem hx,(floor_iff h hθ hx).mpr ?_⟩
  rw [normal_inverse h hθ (rim θ hv),translated_height,real_inner_smul_left,
    show ⟪v,vertical n⟫ = 0 from hv.1,mul_zero,zero_add]

theorem support_pair (θ : ℝ) (v : E (n+1)) (hy : y ∈ ground n) :
    ⟪y,translate θ (Real.sin θ • v)⟫ = Real.sin θ * ⟪y,v⟫ := by
  rw [translate,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    show ⟪y,vertical n⟫ = 0 from hy,mul_zero,add_zero]

theorem contact_max (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hv : v ∈ directions n) :
    IsGreatest ((fun y => ⟪y,v⟫) '' face K) ⟪contactPoint θ Γ ν v,v⟫ := by
  have hx := (contact_mem h hθ hv).2
  refine ⟨mem_image_of_mem _ hx,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have hm := (support_max h hθ (rim θ hv)).2.2 (mem_image_of_mem _ hy.1)
  change ⟪y,translate θ (Real.sin θ • v)⟫ ≤ ⟪contactPoint θ Γ ν v,translate θ (Real.sin θ • v)⟫ at hm
  rw [support_pair θ v hy.2, support_pair θ v hx.2] at hm
  exact (mul_le_mul_iff_right₀ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)).mp hm

theorem support_eq (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hv : v ∈ directions n) :
    support K v = ⟪contactPoint θ Γ ν v,v⟫ :=
  (contact_max h hθ hv).csSup_eq

theorem cap_support_eq (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hv : v ∈ directions n) :
    capSupport θ Γ ν (Real.sin θ • v) = Real.sin θ * support K v := by
  rw [support_eq h hθ hv]
  exact support_pair θ v (contact_mem h hθ hv).2.2

theorem reflect_ground (hy : y ∈ ground n) : horizontalReflection y = -y := by
  obtain ⟨z,rfl⟩ := (ambient n).surjective y
  have he : z.2 = 0 := (vertical_component z).symm.trans hy
  rw [reflection_ambient, ← map_neg]
  apply congrArg (ambient n)
  apply Prod.ext
  · rfl
  · simp [reflection,he]

/-- Reflection in the vertical axis forces the base support to be strictly positive. -/
theorem support_pos (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (he : EvenSurface Γ)
    (hv : v ∈ directions n) : 0 < support K v := by
  by_contra! h₀
  let d := translate θ (Real.sin θ • v)
  have hd : d ∈ Wide.directions n θ := translate_iff.mpr (rim θ hv)
  have hv' : -v ∈ directions n := by
    refine ⟨show ⟪-v,vertical n⟫ = 0 from ?_,by rw [norm_neg,hv.2]⟩
    rw [inner_neg_left,show ⟪v,vertical n⟫ = 0 from hv.1,neg_zero]
  let z := contactPoint θ Γ ν (-v)
  obtain ⟨hz,hz'⟩ := contact_mem h hθ hv'
  have hn : -z ∈ Γ := (reflect_ground hz'.2) ▸ he hz
  have hb : ⟪-z,v⟫ ≤ support K v := by
    rw [support_eq h hθ hv]
    have hm : -z ∈ face K := by
      refine ⟨h.mem hn,show ⟪-z,vertical n⟫ = 0 from ?_⟩
      rw [inner_neg_left,show ⟪z,vertical n⟫ = 0 from hz'.2,neg_zero]
    exact (contact_max h hθ hv).2 (mem_image_of_mem _ hm)
  rw [inner_neg_left] at hb
  have hle : support K v ≤ ⟪z,v⟫ := by linarith
  have hm : d ∈ supportingNormals K z := by
    refine ⟨hz'.1,fun y hy => ?_⟩
    have hh := (support_max h hθ (rim θ hv)).2.2 (mem_image_of_mem _ hy)
    rw [cap_support_eq h hθ hv] at hh
    change ⟪y,d⟫ ≤ ⟪z,translate θ (Real.sin θ • v)⟫
    rw [support_pair θ v hz'.2]
    exact hh.trans (mul_le_mul_of_nonneg_left hle (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)
  have hi := ground_normal h hm ⟨hz,hz'.2⟩ hd
  have hx : ν z = translate θ (Real.sin θ • (-v)) := normal_inverse h hθ (rim θ hv')
  rw [hx] at hi
  unfold d translate at hi
  rw [add_left_inj] at hi
  have hv₀ := (smul_right_injective _ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne') hi
  have hh := congrArg (fun z => ⟪z,v⟫) hv₀
  simp only [inner_neg_left,real_inner_self_eq_norm_sq,hv.2] at hh
  norm_num at hh

end CapillaryCurvature.BasePlane
