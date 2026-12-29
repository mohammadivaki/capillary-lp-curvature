import CapillaryCurvature.AprioriContact
import CapillaryCurvature.AprioriSupport
import CapillaryCurvature.AprioriRadius
import CapillaryCurvature.MainLemma

/-! # Uniform support bounds for the curvature quotient

The upper bound follows from comparison at a minimum of the difference
with a dilated model cap. The lower bound uses the pole estimate and
comparison at a maximum of the ratio. Neither argument uses a second
derivative estimate. -/

noncomputable section

open Set Metric CapillaryLp

namespace CapillaryCurvature

variable {n k : ℕ} {θ p γ C l H : ℝ}

/-- The inner radius of the base controls the largest value of the support.
Here the equation is expressed in the principal curvatures. -/
theorem maximum_upper_of_gradient (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hp : 1 < p) (hpk : p < (k:ℝ)+1) (hg : 0 < γ) (hg' : γ < 2)
    (hC : 0 ≤ C) (hH : 0 < H) :
    ∃ B : ℝ, 0 < B ∧ ∀ (φ u : E n → ℝ) (M : ℝ), Solution (Real.tan θ) k p φ u →
      Smooth (Real.tan θ) u → EvenOn (Real.tan θ) u →
      (∀ x ∈ disk n (Real.tan θ), φ x ≤ H) →
      IsGreatest (support u '' disk n (Real.tan θ)) M →
      GradientBound (Real.tan θ) γ C M u → M ≤ B := by
  have hn : 0 < n := hk.trans hkn
  obtain ⟨D,hD,hradii⟩ := radii_uniform hn hθ hg hg' hC
  let A := D^k * ((n.choose k:ℝ) * H)
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have ha : 0 < A := by unfold A; positivity
  refine ⟨max 1 (A^((k:ℝ)-(p-1))⁻¹),zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro φ u M hu hs he hφ hm hgr
  obtain ⟨r,hr,hMr,_,hf⟩ := hradii u M hu.cap hs he hm hgr
  obtain ⟨x,hx,hb⟩ := inner_contact hn hθ.tan_pos hu.cap he hr hf
  have hi := hu.curvature_upper hkn hx hr hb
  have hsup := support_pos hu.pos _ hx
  have hxM : support u x ≤ M := hm.2 (mem_image_of_mem _ hx)
  have hM := hsup.trans_le hxM
  have hq := Real.rpow_le_rpow hsup.le hxM (sub_nonneg.mpr hp.le)
  have hf' := mul_le_mul (hφ x hx) hq (Real.rpow_pos_of_pos hsup _).le hH.le
  have hu' := hi.trans (mul_le_mul_of_nonneg_left hf' hc.le)
  apply scale_upper le_rfl (by linarith : p-1 < (k:ℝ)) hM ha
  refine (pow_le_pow_left₀ hM.le hMr k).trans ?_
  rw [mul_pow,show A = _ from rfl,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu' (pow_nonneg hD.le _)

/-- Uniform positive lower and upper bounds for the support of every smooth
even solution, assuming just the indicated bounds on the data. -/
theorem apriori_support (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hp : 1 < p) (hpk : p < (k:ℝ)+1) (hl : 0 < l) (hH : 0 < H) (L : ℝ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (φ u : E n → ℝ),
      Smooth (Real.tan θ) φ →
      (∀ x ∈ disk n (Real.tan θ), l ≤ φ x ∧ φ x ≤ H) →
      (∀ x ∈ disk n (Real.tan θ), gradSq φ x / φ x ^ 2 ≤ L) →
      Solution (Real.tan θ) k p φ u → Smooth (Real.tan θ) u → EvenOn (Real.tan θ) u →
      ∀ x ∈ disk n (Real.tan θ), a ≤ support u x ∧ support u x ≤ b := by
  have hn := hk.trans hkn.le
  have hR := hθ.tan_pos
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let γ := (p-1)/(k:ℝ)
  have hg : 0 < γ := div_pos (sub_pos.mpr hp) hk'
  have hg' : γ < 2*(p-1)/k := (div_lt_div_iff_of_pos_right hk').mpr (by linarith)
  have hg'' := gamma_lt_two hk hpk hg'
  obtain ⟨C,hC,hgrad⟩ := lemma_3_1_uniform hR hn hk hpk hg hg' L
  obtain ⟨c,hc,hpole⟩ := support_lower_of_gradient hn hθ hg hg'' hC.le
  obtain ⟨B,hB,hmax⟩ := maximum_upper_of_gradient hθ hk hkn.le hp hpk hg hg'' hC.le hH
  let d := min 1 (((n.choose k:ℝ) * l * (1-Real.cos θ)^k) ^ ((k:ℝ)-(p-1))⁻¹)
  have hcs := sub_pos.mpr (cos_lt_one hθ)
  have hnk : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have hd : 0 < d := by unfold d; positivity
  refine ⟨c*d,B,mul_pos hc hd,hB,?_⟩
  intro φ u hs hφ hL hu hu' he x hx
  have hf : Positive (Real.tan θ) φ := fun y hy => hl.trans_le (hφ y hy).1
  have hm := maximum hR hu.cap
  have hgr := hgrad φ u _ hf hs hL hu.cap hu.pos hu' hm (hu.linearized hR hkn hu' hs hf)
  obtain ⟨y,hy,hy'⟩ := hu.support_large hθ hkn.le hpk hl (fun z hz => (hφ z hz).1)
  have hm' := hmax φ u _ hu hu' he (fun z hz => (hφ z hz).2) hm hgr
  exact ⟨(mul_le_mul_of_nonneg_left (hy'.trans (hm.2 (mem_image_of_mem _ hy))) hc.le).trans
    (hpole u _ hu.cap hu.pos he hm hgr x hx), (hm.2 (mem_image_of_mem _ hx)).trans hm'⟩

end CapillaryCurvature
