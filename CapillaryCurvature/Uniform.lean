import CapillaryCurvature.UniformDefs
import CapillaryCurvature.UniformPath
import CapillaryCurvature.UniformNorm

/-! # From a uniform Hessian estimate to all higher support estimates -/

noncomputable section

open CapillaryLp CapillaryLp.DiskSpace Set
open scoped NNReal

namespace CapillaryCurvature.Continuation

variable {n k m : ℕ} {R p a b d B : ℝ} {α β : ℝ≥0} {φ : E n → ℝ}

private structure Member (R a b d B p : ℝ) (k : ℕ) (φ : E n → ℝ) where
  t : ℝ
  u : E n → ℝ
  mem : t ∈ Icc (0:ℝ) 1
  sol : Solution R k p (path (modelData k R p) φ t) u
  smooth : Smooth R u
  even : EvenOn R u
  bounds : ∀ x ∈ disk n R, (a ≤ support u x ∧ support u x ≤ b) ∧ ‖D2 u x‖ ≤ B ∧
    (B • Hess w x - Hess u x).PosSemidef ∧ (Hess u x - d • Hess w x).PosSemidef

/-- The Hölder exponent for the Hessian may depend on the four bounds.
The conclusion holds at every prescribed exponent in the open unit interval. -/
theorem higher_fixed_of_exponent (M : HolderModel n R β m ℝ)
    (hr : RangeCondition R α) (hr' : RangeCondition R β) (hk : 1 ≤ k) (hkn : k < n)
    (hf : Smooth R φ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h :
    ∃ K : ℝ≥0, ∀ t ∈ Icc (0:ℝ) 1, ∀ u,
      Solution R k p (path (modelData k R p) φ t) u → Smooth R u → EvenOn R u →
      (∀ x ∈ disk n R, (a ≤ support u x ∧ support u x ≤ b) ∧ ‖D2 u x‖ ≤ B ∧
        (B • Hess w x - Hess u x).PosSemidef ∧ (Hess u x - d • Hess w x).PosSemidef) →
      HolderOnWith K α (D2 u) (disk n R)) :
    ∃ K : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ u,
      Solution R k p (path (modelData k R p) φ t) u → Smooth R u → EvenOn R u →
      (∀ x ∈ disk n R, (a ≤ support u x ∧ support u x ≤ b) ∧ ‖D2 u x‖ ≤ B ∧
        (B • Hess w x - Hess u x).PosSemidef ∧ (Hess u x - d • Hess w x).PosSemidef) →
      ∀ z, EqOn (M.function z) (support u) (disk n R) → ‖z‖ ≤ K := by
  obtain ⟨C,hC⟩ := h
  let I := Member R a b d B p k φ
  have H := Estimates.family_of_path (ι:=I) (T:=fun i => i.t) (U:=fun i => i.u)
    (B:=B) (C:=C) (p:=p) hr hk hkn hf (fun i => i.mem) (fun i => i.smooth)
    (fun i => i.sol) ha hb hd (fun i x hx => by
      obtain ⟨h₁,h₂,_,h₃⟩ := i.bounds x hx
      exact ⟨h₁,h₂,h₃⟩)
    (fun i => hC i.t i.mem i.u i.sol i.smooth i.even i.bounds)
  obtain ⟨K,hK⟩ := H.norm_bound M hr'
  exact ⟨K,fun t ht u hu hs he hB => hK ⟨t,u,ht,hu,hs,he,hB⟩⟩

theorem higher_fixed (M : HolderModel n R α 4 ℝ) (hr : RangeCondition R α)
    (hk : 1 ≤ k) (hkn : k < n) (hf : Smooth R φ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h :
    ∃ K : ℝ≥0, ∀ t ∈ Icc (0:ℝ) 1, ∀ u,
      Solution R k p (path (modelData k R p) φ t) u → Smooth R u → EvenOn R u →
      (∀ x ∈ disk n R, (a ≤ support u x ∧ support u x ≤ b) ∧ ‖D2 u x‖ ≤ B ∧
        (B • Hess w x - Hess u x).PosSemidef ∧ (Hess u x - d • Hess w x).PosSemidef) →
      HolderOnWith K α (D2 u) (disk n R)) :
    ∃ K : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ u,
      Solution R k p (path (modelData k R p) φ t) u → Smooth R u → EvenOn R u →
      (∀ x ∈ disk n R, (a ≤ support u x ∧ support u x ≤ b) ∧ ‖D2 u x‖ ≤ B ∧
        (B • Hess w x - Hess u x).PosSemidef ∧ (Hess u x - d • Hess w x).PosSemidef) →
      ∀ z, EqOn (M.function z) (support u) (disk n R) → ‖z‖ ≤ K :=
  higher_fixed_of_exponent M hr hr hk hkn hf ha hb hd h

theorem higher_estimate (M : HolderModel n R α 4 ℝ) (hr : RangeCondition R α)
    (hk : 1 ≤ k) (hkn : k < n) (hf : Smooth R φ)
    (h : HessianEstimate R α k p φ) : HigherEstimate M k p φ :=
  fun a b d B ha hb hd hB => higher_fixed M hr hk hkn hf ha hb hd (h a b d B ha hb hd hB)

end CapillaryCurvature.Continuation
