import CapillaryCurvature.EKEstimate
import CapillaryCurvature.Inputs
import CapillaryCurvature.Uniform

/-! # The uniform estimates for the degree argument -/
noncomputable section

open CapillaryLp CapillaryLp.DiskSpace Set
open scoped NNReal ContDiff

namespace CapillaryCurvature.Continuation

variable {n k : ℕ} {R p : ℝ} {β : ℝ≥0} {φ : E n → ℝ}

private structure Candidate (R a b d B p : ℝ) (k : ℕ) (φ : E n → ℝ) where
  t : ℝ
  u : E n → ℝ
  mem : t ∈ Icc (0:ℝ) 1
  sol : Solution R k p (path (modelData k R p) φ t) u
  smooth : Smooth R u
  even : EvenOn R u
  bounds : ∀ x ∈ disk n R, (a ≤ support u x ∧ support u x ≤ b) ∧ ‖D2 u x‖ ≤ B ∧
    (B • Hess w x - Hess u x).PosSemidef ∧ (Hess u x - d • Hess w x).PosSemidef

/-- The Hölder exponent for the Hessian may depend on the bounds for the
support and the principal radii. The higher estimates hold at the prescribed
exponent of the space on which we compute the degree. -/
theorem uniform_higher (M : HolderModel n R β 4 ℝ) (hr : RangeCondition R β)
    (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hφ : Positive R φ) (hf : Smooth R φ) :
    HigherEstimate M k p φ := by
  intro a b d B ha hb hd hB
  obtain ⟨δ,D,hδ,h⟩ := QuotientEK.inputs hr.pos hkn.le hp hφ hf ha hb hd hB
  let I := Candidate R a b d B p k φ
  have he (i : I) := h i.t i.mem i.u i.sol i.smooth i.even i.bounds
  have hc (i : I) : C3 R i.u := fun x hx => (i.smooth _ hx).of_le (by simp)
  obtain ⟨α,K,hα,ha',hK⟩ := QuotientEK.uniform_estimate (U:=fun i : I => i.u)
    hr.pos hk hkn hδ (fun i => i.sol.cap) hc (fun i => (he i).1)
    (fun i => (he i).2.1) (fun i => (he i).2.2)
  apply higher_fixed_of_exponent (B:=B) (p:=p) M (α:=α) ⟨hr.pos,hα,ha'⟩ hr hk hkn hf ha hb hd
  exact ⟨K,fun t ht u hu hs hev hb' => hK ⟨t,u,ht,hu,hs,hev,hb'⟩⟩

end CapillaryCurvature.Continuation
