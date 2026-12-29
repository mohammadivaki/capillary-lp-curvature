import CapillaryCurvature.InputsBounds
import CapillaryCurvature.InputsRhs

/-! # Uniform inputs for the reflected Evans–Krylov estimate -/

noncomputable section

open CapillaryLp Matrix Set Filter Topology
open scoped NNReal ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace CapillaryCurvature.QuotientEK

variable {n k : ℕ} {R p a b d B t : ℝ} {u φ f : E n → ℝ} {x : E n}


theorem inputs (hR : 0 < R) (hkn : k ≤ n) (_hp : 1 < p)
    (hφ : Positive R φ) (hf : Smooth R φ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hB : 0 < B) :
    ∃ (δ : ℝ) (D : ℝ≥0), 0 < δ ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ u,
      Solution R k p (path (modelData k R p) φ t) u → Smooth R u → EvenOn R u →
      (∀ x ∈ disk n R, (a ≤ CapillaryLp.support u x ∧ CapillaryLp.support u x ≤ b) ∧
        ‖D2 u x‖ ≤ B ∧ (B • Hess w x - Hess u x).PosSemidef ∧
        (Hess u x - d • Hess w x).PosSemidef) →
      DiskSpace.JetBound R D u ∧ (∀ x ∈ disk n R, δ ≤ area n u x) ∧
      LipschitzOnWith D (fun y ↦ value k (Hess u y) (Hess w y)) (disk n R) := by
  obtain ⟨δ,hδ,hl⟩ := area_lower n R hd
  let M : ℝ≥0 := ⟨max (b * Real.sqrt (1 + R^2)) (max (B * R) B), by positivity⟩
  obtain ⟨C,hC⟩ := value_lipschitz hkn p ha M hφ (modelData_positive hR hkn p) hf
    (modelData_smooth hR hkn p)
  refine ⟨δ,max M C,hδ,fun t ht u hu _ he h ↦ ?_⟩
  have h₀ (x : E n) (hx : x ∈ disk n R) := lift_between ha hb hx (h x hx).1
  have hj : DiskSpace.JetBound R M u := by
    refine ⟨fun x hx ↦ ?_,fun x hx ↦ ?_,fun x hx ↦ ?_⟩
    · rw [Real.norm_of_nonneg (hu.pos x hx).le]
      exact (h₀ x hx).2.trans (le_max_left ..)
    · exact (first_bound hR hu.cap.reg he hB (fun _ hx ↦ (h _ hx).2.1) hx).trans
        ((le_max_left ..).trans (le_max_right ..))
    · exact (h x hx).2.1.trans ((le_max_right ..).trans (le_max_right ..))
  have hm : (M : ℝ) ≤ (max M C : ℝ≥0) := NNReal.coe_le_coe.mpr (le_max_left ..)
  refine ⟨⟨fun x hx ↦ (hj.val x hx).trans hm,fun x hx ↦ (hj.first x hx).trans hm,
    fun x hx ↦ (hj.second x hx).trans hm⟩, fun x hx ↦ hl _ x hx (h x hx).2.2.2,?_⟩
  have hv := hC t ht u hu hj (fun _ hx ↦ (h₀ _ hx).1)
  exact LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦
    (hv.dist_le_mul x hx y hy).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right ..)) dist_nonneg)

end CapillaryCurvature.QuotientEK
