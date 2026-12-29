module

public import CapillaryCurvature.Interior
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Positivity

/-! # The uniform choice of the constant in Lemma 3.1

The three small parameters are R/Q, T/Q and 1/Q. The two bounded
parameters are 1/ℓ and one component of the gradient of log ℓ.
We complete the square before choosing the common threshold. -/
@[expose] public noncomputable section

open Set
namespace CapillaryCurvature.Interior

private def region (k p γ : ℝ) : Set ((ℝ × ℝ × ℝ) × ℝ × ℝ) :=
  let A := γ - γ^2 / 2
  {x | 0 < 2*(p-1)-k*γ+2*x.1.2.1+2*(p-1-k)*x.1.1} ∩
  {x | 0 < A-(4*x.2.1-2)*x.1.2.2} ∩
  {x | 0 < (A-(4*x.2.1-2)*x.1.2.2)*(γ+2*x.1.1*x.2.1+A*x.2.2^2) -
            (A+2*x.1.1)^2*x.2.2^2}

private theorem region_open (k p γ : ℝ) : IsOpen (region k p γ) := by
  unfold region
  refine IsOpen.inter (IsOpen.inter ?_ ?_) ?_
  all_goals exact isOpen_lt continuous_const (by fun_prop)

private theorem choose_radius {k p γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 2)
    (hgap : k * γ < 2 * (p - 1)) (L : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r t d e b : ℝ, |r| < δ → |t| < δ → |d| < δ →
      |e| ≤ L → |b| ≤ L → ((r,t,d),e,b) ∈ region k p γ := by
  have ha : 0 < γ - γ^2 / 2 := by nlinarith
  let K := Icc (-L) L ×ˢ Icc (-L) L
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : ({0} : Set (ℝ × ℝ × ℝ)) ×ˢ K ⊆ region k p γ := by
    rintro ⟨v,e,b⟩ ⟨hv, _⟩
    change v = 0 at hv
    subst v
    simp only [region, mem_inter_iff, mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero,
      mul_zero, zero_mul, add_zero, sub_zero]
    refine ⟨⟨sub_pos.mpr hgap, ha⟩, ?_⟩
    convert mul_pos ha hγ using 1
    ring
  obtain ⟨u,v,hu,_,hu0,hv,hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hc (region_open k p γ) hsub
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp hu 0 (hu0 rfl)
  refine ⟨δ,hδ,?_⟩
  intro r t d e b hr ht hdi he hb
  refine hprod ⟨hd ?_, hv ⟨abs_le.mp he, abs_le.mp hb⟩⟩
  simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
    max_lt_iff] using And.intro hr (And.intro ht hdi)

private theorem small {X Q δ L : ℝ} (hd : 0 < δ) (hq : 0 < Q)
    (h : L / δ^2 < Q) (hx : X^2 ≤ Q * L) : |X / Q| < δ := by
  have hu := (div_lt_iff₀ (by positivity : 0 < δ^2)).mp h
  have hw : (X / Q)^2 < δ^2 := by
    rw [div_pow, div_lt_iff₀ (by positivity : 0 < Q^2)]
    calc
      _ ≤ Q * L := hx
      _ < Q * (Q * δ^2) := mul_lt_mul_of_pos_left hu hq
      _ = _ := by ring
  rw [← sq_abs] at hw
  nlinarith [abs_nonneg (X / Q)]

private theorem complete {a b A e r γ d : ℝ}
    (hu : 0 < A - (4*e-2)*d)
    (h : 0 < (A-(4*e-2)*d)*(γ+2*r*e+A*b^2) - (A+2*r)^2*b^2) :
    0 < γ + 2*r*e + (4*r+2*A)*a*b + A*b^2 + (A-(4*e-2)*d)*a^2 := by
  apply pos_of_mul_pos_right _ hu.le
  convert add_pos_of_pos_of_nonneg h (sq_nonneg ((A-(4*e-2)*d)*a + (A+2*r)*b)) using 1
  ring

set_option maxHeartbeats 1000000 in
/-- The uniform large-Q contradiction. L bounds 1/ℓ and the two squared
lengths of logarithmic gradients. No bound on the solution enters M. -/
theorem absorption {k p γ L : ℝ} (hγ : 0 < γ) (hγ' : γ < 2)
    (hgap : k * γ < 2 * (p - 1)) (hL : 1 ≤ L) :
    ∃ M : ℝ, 0 < M ∧ ∀ {n : ℕ} (J : Jet n), Conditions J k p γ →
      J.ell⁻¹ ≤ L → (∑ i, J.b i ^ 2) ≤ L → (∑ i, J.c i ^ 2) ≤ L →
      J.Q ≤ M := by
  obtain ⟨δ,hd,hδ⟩ := choose_radius hγ hγ' hgap L
  have hl : 0 < L := by linarith
  refine ⟨max (L / δ^2) (1 / δ), lt_of_lt_of_le (by positivity) (le_max_right ..), ?_⟩
  intro n J h he hb hc
  by_contra! hM
  obtain ⟨hq,hq'⟩ := max_lt_iff.mp hM
  have hr := small (X := J.R) hd h.Q_pos hq
    ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ J.a J.b).trans
      (mul_le_mul_of_nonneg_left hb h.Q_pos.le))
  have ht := small (X := J.T) hd h.Q_pos hq
    ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ J.a J.c).trans
      (mul_le_mul_of_nonneg_left hc h.Q_pos.le))
  have hi : |1 / J.Q| < δ := by
    rw [abs_of_pos (one_div_pos.mpr h.Q_pos), div_lt_iff₀ h.Q_pos, mul_comm]
    exact (div_lt_iff₀ hd).mp hq'
  have hei : |J.ell⁻¹| ≤ L := by rw [abs_of_pos (inv_pos.mpr h.ell_pos)]; exact he
  have hw := (hδ _ _ _ _ 0 hr ht hi hei (by simpa using hl.le)).1.1
  apply (not_lt.mpr (interior_bound h))
  apply add_pos_of_pos_of_nonneg
  · apply mul_pos h.W_pos
    change 0 < 2*(p-1)-k*γ+2*(J.T/J.Q)+2*(p-1-k)*(J.R/J.Q) at hw
    simpa only [mul_div_assoc] using hw
  apply Finset.sum_nonneg
  intro i _
  have hbi : |J.b i| ≤ L := by
    have hu : J.b i ^ 2 ≤ L :=
      (Finset.single_le_sum (f := fun m => J.b m ^ 2)
        (fun m _ => sq_nonneg _) (Finset.mem_univ i)).trans hb
    nlinarith [sq_abs (J.b i)]
  have htube := hδ _ _ _ _ _ hr ht hi hei hbi
  apply mul_nonneg (h.F_nonneg i)
  have hc' := complete (a := J.a i) (A := γ - γ^2 / 2)
    (e := J.ell⁻¹) (d := 1/J.Q) (r := J.R/J.Q) (b := J.b i) (γ := γ)
    htube.1.2 htube.2
  apply le_of_lt
  convert hc' using 1
  have he0 := h.ell_pos.ne'
  have hQ0 := h.Q_pos.ne'
  field_simp
  ring

end CapillaryCurvature.Interior
