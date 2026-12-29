import CapillaryCurvature.Zeros
import CapillaryCurvature.AprioriPath
import CapillaryLp.LLNDegree

/-! # The estimates used to choose the open set for the degree -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace CapillaryLp.DiskSpace.HolderModel Set Filter Topology
open scoped NNReal ContDiff

namespace CapillaryCurvature.Continuation

variable {n k : ℕ} {R p C c δ : ℝ} {α : ℝ≥0} {φ f g s : E n → ℝ} {x : E n}
    {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {z z₀ : M.Even} {O : Operators M N n}


/-- The higher regularity input, for solutions originally in C⁴᾽ᵅ. -/
def Regularity (R : ℝ) (α : ℝ≥0) (k : ℕ) (p : ℝ) (φ : E n → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ u, Solution R k p (path (modelData k R p) φ t) u →
    EvenOn R u → Regular R α 4 (support u) →
    ∃ v, Smooth R v ∧ EqOn v u (disk n R)

/-- Uniform higher derivative estimate after the support and the radii
are bounded on both sides. -/
def HigherEstimate (M : HolderModel n R α 4 ℝ) (k : ℕ) (p : ℝ) (φ : E n → ℝ) : Prop :=
  ∀ a b d B : ℝ, 0 < a → 0 < b → 0 < d → 0 < B →
    ∃ K : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ u,
      Solution R k p (path (modelData k R p) φ t) u → Smooth R u → EvenOn R u →
      (∀ x ∈ disk n R, (a ≤ support u x ∧ support u x ≤ b) ∧ ‖D2 u x‖ ≤ B ∧
        (B • Hess w x - Hess u x).PosSemidef ∧ (Hess u x - d • Hess w x).PosSemidef) →
      ∀ z, EqOn (M.function z) (support u) (disk n R) → ‖z‖ ≤ K

def Margin (O : Operators M N n) (k : ℕ) (p : ℝ) (φ : E n → ℝ) (C c δ : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ u, Solution R k p (path (modelData k R p) φ t) u →
    Smooth R u → EvenOn R u → ∀ z, EqOn (M.function z) (support u) (disk n R) →
    z ∈ O.domain C c δ

theorem change_rep {u v : E n → ℝ} (hR : 0 < R) (hu : Solution R k p φ u)
    (he : EvenOn R u) (hv : Smooth R v) (heq : EqOn v u (disk n R)) :
    Solution R k p φ v ∧ EvenOn R v ∧ EqOn (support v) (support u) (disk n R) := by
  have hh := disk_Hess_eq hR hv.reg hu.cap.reg heq
  have hs : EqOn (support v) (support u) (disk n R) :=
    fun x hx => congrArg (· / w x) (heq hx)
  refine ⟨⟨⟨hv.reg,?_,?_⟩,fun x hx => (hu.pos _ hx).trans_eq (heq hx).symm,?_⟩,?_,hs⟩
  · intro x hx
    apply posAt_of_pd (hv.reg _ hx)
    rw [hh hx]
    exact hu.cap.Hess_posDef hx
  · intro x hx
    have hm := mem_disk.mpr hx.le
    rw [disk_deriv_eq hR hm (hv.reg.diff hm) (hu.cap.reg.diff hm) heq,heq hm]
    exact hu.cap.robin _ hx
  · intro x hx
    rw [CapillaryLp.curvature,mixedHess,hh hx,hs hx]
    exact hu.eqn _ hx
  · intro x hx
    rw [heq (show -x ∈ disk n R by simpa using hx),heq hx,he _ hx]

theorem margin_exists {θ : ℝ} {M : HolderModel n (Real.tan θ) α 4 ℝ}
    {N : HolderModel n (Real.tan θ) α 2 ℝ} (O : Operators M N n)
    (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hp : 1 < p) (hpk : p < (k:ℝ)+1) (hφ : Positive (Real.tan θ) φ)
    (hs : Smooth (Real.tan θ) φ) (he : EvenOn (Real.tan θ) φ)
    (ht : UpperTraceEstimate (Real.tan θ) k p (path (modelData k (Real.tan θ) p) φ))
    (hH : HigherEstimate M k p φ) :
    ∃ C c δ, 0 < c ∧ 0 < δ ∧ Margin O k p φ C c δ := by
  obtain ⟨a,b,d,B,ha,hb,hd,hB,h⟩ := path_radius_bounds hθ hk hkn hp hpk hφ hs he ht
  obtain ⟨K,hK⟩ := hH a b d B ha hb hd hB
  refine ⟨K+1,a,d^n/2,ha,by positivity,?_⟩
  intro t htm u hu hsm hem z hz
  have hm := h t htm u hu hsm hem
  have hn := hK t htm u hu hsm hem (fun x hx => by
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hm x hx
    exact ⟨h₁,h₂,h₃,h₄⟩) z hz
  refine Operators.domain_intro hz (smooth_support hsm).reg (by linarith) ?_
  intro x hx
  obtain ⟨h₁,_,_,_,h₂⟩ := hm x hx
  rw [lift_support]
  exact ⟨by linarith [h₁.1],tauMat_pos hu.cap hx,
    (half_lt_self (pow_pos hd _)).trans_le h₂⟩

end CapillaryCurvature.Continuation
