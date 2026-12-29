import CapillaryCurvature.ModelInequality

/-! # Uniqueness at the model cap

For the initial datum the normalized k-th mean curvature is (s/ℓ)^(1-p).
The capillary Minkowski identities of orders zero and k give the rigidity
needed at this end of the homotopy. -/
noncomputable section

open CapillaryLp Set MeasureTheory

namespace CapillaryCurvature

variable {n k : ℕ} {R p : ℝ} {u : E n → ℝ}

/-- The model case of the rigidity theorem of Gao and Li. The argument
requires neither higher regularity nor reflection symmetry. -/
theorem model_unique (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hp : 1 < p) (hpk : p < k+1) (h : Solution R k p (modelData k R p) u) :
    EqOn u (model R) (disk n R) := by
  have hn : 0 < n := by omega
  have hm := (model_cap n R).reg.cont
  have hu := h.cap.reg.cont
  have hc := area_cont h.cap.reg
  have hL : ContinuousOn
      (fun x => model R x * area n u x + u x * area (n-(k+1)) u x) (disk n R) :=
    (hm.mul (hc _)).add (hu.mul (hc _))
  have hT : ContinuousOn
      (fun x => u x * area (n-1) u x + model R x * area (n-k) u x) (disk n R) :=
    (hu.mul (hc _)).add (hm.mul (hc _))
  have hcmp := fun x hx => h.model_comparison hR hk hkn hp hpk (x:=x) hx
  have heq := eqOn_of_integral_le hR hL hT (fun _ hx => (hcmp _ hx).1)
  have h₀ := pairing_model hn hR h.cap h.pos (show n-1 < n by omega)
  have hₖ := pairing_model hn hR h.cap h.pos (show n-(k+1) < n by omega)
  rw [show n-1+1 = n by omega] at h₀
  rw [show n-(k+1)+1 = n-k by omega] at hₖ
  have hi := disk_compact n R
  intro x hx
  refine (hcmp x hx).2 (heq ?_ hx)
  have hui (j : ℕ) : IntegrableOn (fun x => u x * area j u x) (disk n R) :=
    (hu.mul (hc j)).integrableOn_compact hi
  have hmi (j : ℕ) : IntegrableOn (fun x => model R x * area j u x) (disk n R) :=
    (hm.mul (hc j)).integrableOn_compact hi
  rw [integral_add (hui (n-1)) (hmi (n-k)),integral_add (hmi n) (hui (n-(k+1)))]
  change pairing R (n-1) u u + pairing R (n-k) (model R) u ≤
    pairing R n (model R) u + pairing R (n-(k+1)) u u
  rw [h₀,hₖ]

end CapillaryCurvature
