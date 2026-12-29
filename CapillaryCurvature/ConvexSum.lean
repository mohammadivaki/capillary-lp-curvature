import CapillaryCurvature.ConvexProduct

/-! # The mixed discriminant along reciprocal diagonal paths

The expansion uses multilinearity in each slot as in CapillaryLp.InverseExpansion.
-/

noncomputable section

open CapillaryLp Matrix Set Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.QuotientEK

variable {n k : ℕ} {X Y P Q : Mat n}

open Finset

theorem supported_mixed (s : Finset (Fin n)) {b : Fin n → ℝ} (hb : ∀ i, 0 < b i) (C : Fin n → Mat n)
    (hc : ∀ i, (C i).PosSemidef) :
    Supported (fun t => mixedDiscriminant
      (fun i => (if i ∈ s then factor (b i) t else 1) • C i)) := by
  have he (t : ℝ) : mixedDiscriminant (fun i => (if i ∈ s then factor (b i) t else 1) • C i) =
      (∏ i ∈ s, factor (b i) t) * mixedDiscriminant C := by
    have hh := (discriminantMap n).map_smul_univ (fun i => if i ∈ s then factor (b i) t else 1) C
    simpa only [RingHom.id_apply,smul_eq_mul,← Finset.prod_filter,filter_mem_eq_inter,
      Finset.univ_inter] using! hh
  simp_rw [he]
  exact (Supported.product s hb).mul (mixedDiscriminant_nonneg_of_posSemidef hc)

theorem supported_sum (hn : 0 < n) (k : ℕ) (hp : P.PosSemidef)
    {b : Fin n → ℝ} (hb : ∀ i, 0 < b i) (C : Fin n → Mat n) (hc : ∀ i, (C i).PosSemidef) :
    Supported (fun t => md k (∑ j, factor (b j) t • C j) P) := by
  let s := univ.filter (fun i : Fin n => i.val < k)
  let A (i j : Fin n) := if i ∈ s then C j else (n:ℝ)⁻¹ • P
  let B (r : Fin n → Fin n) (t : ℝ) :=
    mixedDiscriminant (fun i => (if i ∈ s then factor (b (r i)) t else 1) • A i (r i))
  have he (t : ℝ) : md k (∑ j, factor (b j) t • C j) P = ∑ r, B r t := by
    let T (i j : Fin n) := (if i ∈ s then factor (b j) t else 1) • A i j
    have ht : copies n k (∑ j, factor (b j) t • C j) P = fun i => ∑ j, T i j := by
      funext i
      by_cases hi : i.val < k
      · simp [copies,T,A,s,hi]
      · have h0 : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        simp [copies,T,A,s,hi,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,h0]
    rw [md,ht]
    exact (discriminantMap n).map_sum (α := fun _ => Fin n) T
  simp_rw [he]
  refine Supported.sum B fun r => ?_
  have ha (i : Fin n) : (A i (r i)).PosSemidef := by
    unfold A
    split
    · exact hc _
    · exact hp.smul (by positivity)
  exact supported_mixed s (b:=fun i ↦ b (r i)) (fun _ ↦ hb _) (fun i ↦ A i (r i)) ha

end CapillaryCurvature.QuotientEK
