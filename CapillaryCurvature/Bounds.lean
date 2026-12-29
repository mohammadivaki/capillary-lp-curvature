import CapillaryCurvature.BoundsGeometry

/-! # The uniform support bounds of Theorem 3.3 -/
noncomputable section

open CapillaryLp Set Metric
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCurvature

variable {n k : ℕ} {θ γ C D r l H p M : ℝ} {u φ : E n → ℝ}

/-- The coefficient of the lower bound for the cap height. -/
def lowerFactor (n k : ℕ) (D H p : ℝ) :=
  ((n.choose k : ℝ) / (D ^ (p-1) * H)) ^ (k : ℝ)⁻¹ / 2

theorem lowerFactor_pos (hkn : k ≤ n) (hD : 0 < D) (hH : 0 < H) (p : ℝ) :
    0 < lowerFactor n k D H p := by
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  unfold lowerFactor
  positivity

theorem height_lower (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : 1 < p)
    (hD : 0 < D) (hH : 0 < H)
    (hu : Solves (Real.tan θ) k p φ u) (hs : Smooth (Real.tan θ) u)
    (he : EvenOn (Real.tan θ) u) (hφ : ∀ x ∈ disk n (Real.tan θ), φ x ≤ H)
    (hm : ∀ x ∈ disk n (Real.tan θ), support u x ≤ D * r)
    (hr : 0 < r) (hf : ∀ y ∈ frontier (footprint (Real.tan θ) u), r ≤ ‖y‖) :
    lowerFactor n k D H p * r ^ (1-(p-1)/k) * r ≤ u 0 := by
  let a := (p-1)/(k:ℝ)
  let A := ((n.choose k : ℝ) / (D ^ (p-1) * H)) ^ (k : ℝ)⁻¹
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hA : 0 < A := by unfold A; positivity
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ht : 0 < A / r^a := by positivity
  have hpow : (r^a)^k = r^(p-1) := by
    rw [← Real.rpow_mul_natCast hr.le,show a * (k:ℝ) = p-1 from div_mul_cancel₀ _ hk'.ne']
  have hb : ∀ x ∈ disk n (Real.tan θ),
      (A / r^a)^k * sigma k u x ≤ (n.choose k : ℝ) := by
    intro x hx
    have hu' := support_pos hu.pos x hx
    have h₁ := Real.rpow_le_rpow hu'.le (hm x hx) (sub_nonneg.mpr hp.le)
    rw [Real.mul_rpow hD.le hr.le] at h₁
    have hσ : sigma k u x ≤ D^(p-1) * r^(p-1) * H := by
      rw [hu.eqn x hx]
      exact (mul_le_mul_of_nonneg_left (hφ x hx) (by positivity)).trans
        (mul_le_mul_of_nonneg_right h₁ hH.le)
    refine (mul_le_mul_of_nonneg_left hσ (pow_nonneg ht.le k)).trans_eq ?_
    unfold A
    rw [div_pow,hpow,Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    have hd := Real.rpow_pos_of_pos hD (p-1)
    have hrr := Real.rpow_pos_of_pos hr (p-1)
    field_simp
  have h := base_barrier hθ hk hkn hu.cap hs he hr hf ht hb
  refine le_trans (le_of_eq ?_) h
  change A / 2 * r^(1-a) * r = _
  rw [Real.rpow_sub hr,Real.rpow_one]
  ring

/-- Theorem 3.3, uniform in the datum between its positive lower and upper
bounds for a fixed gradient constant. The power argument only needs
0 < γ < 2 after the gradient estimate has been established. -/
theorem bounds_of_gradient (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hp : 1 < p) (hpk : p < k+1) (hg : 0 < γ) (hg' : γ < 2)
    (hC : 0 ≤ C) (hl : 0 < l) (hH : 0 < H) :
    ∃ B : ℝ, 0 < B ∧ ∀ (φ u : E n → ℝ) (M : ℝ),
      Solves (Real.tan θ) k p φ u → Smooth (Real.tan θ) u → EvenOn (Real.tan θ) u →
      Between (Real.tan θ) l H φ → IsGreatest (support u '' disk n (Real.tan θ)) M →
      GradientBound (Real.tan θ) γ C M u → Between (Real.tan θ) B⁻¹ B (support u) := by
  have hn : 0 < n := by omega
  have ht := hθ.tan_pos
  have hcos := hθ.cos_pos
  have hl' := lt_min hl zero_lt_one
  obtain ⟨D,hD,hradii⟩ := radii_uniform hn hθ hg hg' hC
  let c₀ := Rotation.minimumSupport n k θ (min l 1) p
  let c₁ := lowerFactor n k D H p
  let b := 1 - (p-1)/(k:ℝ)
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hb : 0 < b := sub_pos.mpr ((div_lt_one hk').mpr (by linarith))
  have h₀ : 0 < c₀ := Rotation.minimumSupport_pos hθ hkn hl' p
  have h₁ : 0 < c₁ := lowerFactor_pos hkn hD hH p
  let r₀ := c₀ / D
  have hr₀ : 0 < r₀ := div_pos h₀ hD
  let c₂ := c₁ * r₀^b * r₀
  let c₃ := (Real.tan θ / c₁) ^ b⁻¹
  have h₂ : 0 < c₂ := by unfold c₂; positivity
  have h₃ : 0 < c₃ := by unfold c₃; positivity
  let B := max (c₂ * Real.cos θ)⁻¹ (D * c₃)
  have hB : 0 < B := lt_of_lt_of_le (mul_pos hD h₃) (le_max_right _ _)
  refine ⟨B,hB,?_⟩
  intro φ u M hu hs he hφ hm hgr
  obtain ⟨r,hr,hMr,hheight,hfront⟩ := hradii u M hu.cap hs he hm hgr
  obtain ⟨x,hx,hx'⟩ := CapillaryLp.lemma_3_3 hθ hkn hpk hl' (min_le_right _ _)
    le_rfl hu (fun x hx => (min_le_left _ _).trans (hφ x hx).1)
  have hc₀ : c₀ ≤ M := hx'.trans (hm.2 (mem_image_of_mem _ hx))
  have hr' : r₀ ≤ r := by
    rw [show r₀ = c₀ / D from rfl,div_le_iff₀ hD,mul_comm]
    exact hc₀.trans hMr
  have hlower : c₁ * r^b * r ≤ u 0 :=
    height_lower hθ hk hkn hp hD hH hu hs he (fun x hx => (hφ x hx).2)
      (fun _ hx => (hm.2 (mem_image_of_mem _ hx)).trans hMr) hr hfront
  have hlow : c₂ ≤ u 0 := by
    have hpow := Real.rpow_le_rpow hr₀.le hr' hb.le
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow h₁.le) hr' hr₀.le
      (by positivity)).trans hlower
  have hr₃ : r ≤ c₃ := by
    have hk₁ := (mul_le_mul_iff_left₀ hr).mp (hlower.trans hheight)
    have hk₂ : r^b ≤ Real.tan θ / c₁ := by
      rw [le_div_iff₀ h₁,mul_comm]
      exact hk₁
    have h := Real.rpow_le_rpow (by positivity) hk₂ (inv_pos.mpr hb).le
    rw [Real.rpow_rpow_inv hr.le hb.ne'] at h
    exact h
  intro y hy
  refine ⟨?_,(hm.2 (mem_image_of_mem _ hy)).trans (hMr.trans
    ((mul_le_mul_of_nonneg_left hr₃ hD.le).trans (le_max_right _ _)))⟩
  have hsmall : B⁻¹ ≤ c₂ * Real.cos θ :=
    (inv_le_comm₀ hB (mul_pos h₂ hcos)).mpr (le_max_left _ _)
  refine hsmall.trans ?_
  rw [← Real.inv_sqrt_one_add_tan_sq hcos,← div_eq_mul_inv]
  exact div_le_div₀ (hu.pos y hy).le (hlow.trans (hu.cap.pole_min he hy)) (w_pos y) (w_le hy)

end CapillaryCurvature
