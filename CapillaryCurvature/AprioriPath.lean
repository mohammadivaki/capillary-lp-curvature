import CapillaryCurvature.Apriori
import CapillaryCurvature.PathGradient
import CapillaryLp.Radii

/-! # A priori bounds along the homotopy

The support bounds follow from the equation and the gradient estimate.
For the radius bounds, the only additional estimate used here is an
upper bound on the sum of the principal radii. -/

noncomputable section

open Set CapillaryLp

namespace CapillaryCurvature

variable {n k : ℕ} {R θ p δ : ℝ} {u φ : E n → ℝ} {x : E n}

/-- The degree domain uses the product of the principal radii. -/
theorem radius_determinant_lower (hδ : 0 < δ) (hl : (Hess u x - δ • Hess w x).PosSemidef) :
    δ^n ≤ sigma n u x := by
  have hw := Hess_w_pos x
  have hm := md_mono_left (hw.smul hδ).posSemidef hw.posSemidef hl n
  rw [md_smul _ le_rfl,md_self] at hm
  rw [sigma,area,mixedHess,Nat.choose_self,Nat.cast_one,one_mul,le_div_iff₀ hw.det_pos]
  exact hm

/-- Uniform support bounds for the whole path, including both endpoints. -/
theorem path_support_bounds (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hp : 1 < p) (hpk : p < (k:ℝ)+1) (hφ : Positive (Real.tan θ) φ)
    (hs : Smooth (Real.tan θ) φ) (he : EvenOn (Real.tan θ) φ) :
    let R := Real.tan θ
    let F := path (modelData k R p) φ
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ u,
      Solution R k p (F t) u → Smooth R u → EvenOn R u →
      ∀ x ∈ disk n R, a ≤ support u x ∧ support u x ≤ b := by
  obtain ⟨l,H,L,hl,hH,_,hF⟩ :=
    path_model_bounds hθ.tan_pos (hk.trans hkn.le) hkn.le p hφ hs he
  obtain ⟨a,b,ha,hb,h⟩ := apriori_support hθ hk hkn hp hpk hl hH L
  refine ⟨a,b,ha,hb,?_⟩
  intro t ht u
  obtain ⟨_,hc,_,h₁,h₂⟩ := hF t ht
  exact h _ u hc h₁ h₂

/-- A second derivative estimate for the specified homotopy of curvature
data. The trace is taken with respect to the round metric. -/
def UpperTraceEstimate (R : ℝ) (k : ℕ) (p : ℝ) (F : ℝ → E n → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∃ B : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ u,
    Solution R k p (F t) u → Smooth R u → EvenOn R u →
    (∀ x ∈ disk n R, a ≤ support u x ∧ support u x ≤ b) →
    ∀ x ∈ disk n R, sigma 1 u x ≤ B

/-- The extra upper trace estimate gives a lower bound for every principal
radius and a uniform positive lower bound for the determinant. -/
theorem path_radius_bounds (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hp : 1 < p) (hpk : p < (k:ℝ)+1) (hφ : Positive (Real.tan θ) φ)
    (hs : Smooth (Real.tan θ) φ) (he : EvenOn (Real.tan θ) φ)
    (htrace : UpperTraceEstimate (Real.tan θ) k p (path (modelData k (Real.tan θ) p) φ)) :
    let R := Real.tan θ
    let F := path (modelData k R p) φ
    ∃ a b δ B : ℝ, 0 < a ∧ 0 < b ∧ 0 < δ ∧ 0 < B ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ u,
      Solution R k p (F t) u → Smooth R u → EvenOn R u → ∀ x ∈ disk n R,
      (a ≤ support u x ∧ support u x ≤ b) ∧ ‖D2 u x‖ ≤ B ∧
      (B • Hess w x - Hess u x).PosSemidef ∧
      (Hess u x - δ • Hess w x).PosSemidef ∧ δ^n ≤ sigma n u x := by
  have hn := hk.trans hkn.le
  obtain ⟨a,b,ha,hb,hsup⟩ := path_support_bounds hθ hk hkn hp hpk hφ hs he
  obtain ⟨l,_,hl,_,hL⟩ := path_bounds (modelData_positive hθ.tan_pos hkn.le p) hφ
    (modelData_smooth hθ.tan_pos hkn.le p) hs
  obtain ⟨T,hT⟩ := htrace a b ha hb
  let B := max 1 T
  have hB : 1 ≤ B := le_max_left ..
  have hB' := zero_lt_one.trans_le hB
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  let δ := (n.choose k:ℝ) * (l * a ^ (p-1)) / ((n:ℝ) * B^(k-1))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨a,b,δ,B,ha,hb,hδ,hB',?_⟩
  intro t ht u hu hs' he' x hx
  have hv := hsup t ht u hu hs' he'
  have ht' := (hT t ht u hu hs' he' hv x hx).trans (le_max_right 1 _)
  obtain ⟨_,hd,hm⟩ := trace_controls_hessian hn hu.cap hx hB ht'
  have hr := hu.radius_lower hk hkn.le hp.le hx hl (hL t ht x hx).1 ha (hv x hx).1 hB' hm
  exact ⟨hv x hx,hd,hm,hr,radius_determinant_lower hδ hr⟩

end CapillaryCurvature
