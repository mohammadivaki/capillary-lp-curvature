import CapillaryCurvature.AprioriPath
import CapillaryCurvature.ConvexDefs
import CapillaryLp.PathHolder

/-! # The inverse quotient as a Lipschitz function of the path data and the affine lift -/

noncomputable section

open CapillaryLp Matrix Set Filter Topology
open scoped NNReal ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace CapillaryCurvature.QuotientEK

variable {n k : ℕ} {R p a b d B t : ℝ} {u φ f : E n → ℝ} {x : E n}

def inverseRhs (k : ℕ) (p : ℝ) (f φ : E n → ℝ) (z : ℝ × E n × ℝ) :=
  (((z.2.2 / w z.2.1) ^ (p-1) * path f φ z.1 z.2.1) * n.choose k)⁻¹

theorem value_eq_inverseRhs (hkn : k ≤ n) (hu : Solution R k p (path f φ t) u)
    (hx : x ∈ disk n R) :
    value k (Hess u x) (Hess w x) = inverseRhs k p f φ (t,x,u x) := by
  have he := hu.quotient hkn hx
  rw [md_top] at he
  have hm := md_pos (hu.cap.Hess_posDef hx) (Hess_w_pos x) (n-k)
  rw [value, md_rev _ _ hkn, he, div_mul_eq_div_div_swap, div_self hm.ne', one_div]
  rfl

theorem inverseRhs_smooth (hkn : k ≤ n) (p : ℝ)
    (hφ : Positive R φ) (hf : Positive R f) (hφ' : Smooth R φ) (hf' : Smooth R f)
    {z : ℝ × E n × ℝ} (ht : z.1 ∈ Icc (0:ℝ) 1) (hx : z.2.1 ∈ disk n R)
    (ha : 0 < z.2.2) : ContDiffAt ℝ ∞ (inverseRhs k p f φ) z := by
  have hh : ContDiffAt ℝ ∞ (fun z : ℝ × E n × ℝ ↦ path f φ z.1 z.2.1) z :=
    (path_joint hf' hφ' z.1 hx).comp z
      (f:=fun z : ℝ × E n × ℝ ↦ (z.1,z.2.1)) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  have hw : ContDiffAt ℝ ∞ (fun z : ℝ × E n × ℝ ↦ z.2.2 / w z.2.1) z :=
    contDiffAt_snd.snd.div (w_smooth.contDiffAt.comp z contDiffAt_snd.fst) (w_pos _).ne'
  have hu := div_pos ha (w_pos z.2.1)
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  exact (((hw.rpow_const_of_ne (p:=p-1) hu.ne').mul hh).mul
    (contDiffAt_const (c:=(n.choose k:ℝ)))).inv
    (mul_pos (mul_pos (Real.rpow_pos_of_pos hu _) (path_pos hf hφ ht _ hx)) hc).ne'

theorem value_lipschitz (hkn : k ≤ n) (p : ℝ) (ha : 0 < a) (D : ℝ≥0)
    (hφ : Positive R φ) (hf : Positive R f) (hφ' : Smooth R φ) (hf' : Smooth R f) :
    ∃ C : ℝ≥0, ∀ t ∈ Icc (0:ℝ) 1, ∀ u, Solution R k p (path f φ t) u →
      DiskSpace.JetBound R D u → (∀ x ∈ disk n R, a ≤ u x) →
      LipschitzOnWith C (fun y ↦ value k (Hess u y) (Hess w y)) (disk n R) := by
  let V : Set (ℝ × E n × ℝ) := Icc (0:ℝ) 1 ×ˢ disk n R ×ˢ Icc a (D:ℝ)
  let G := inverseRhs k p f φ
  have hs : IsCompact V := isCompact_Icc.prod ((disk_compact n R).prod isCompact_Icc)
  have hc : ∀ z ∈ V, ContDiffAt ℝ 1 G z :=
    fun z hz => (inverseRhs_smooth hkn p hφ hf hφ' hf' (z:=z)
      hz.1 hz.2.1 (ha.trans_le hz.2.2.1)).of_le (by simp)
  obtain ⟨C,hC⟩ := DiskSpace.compact_lipschitz hs hc
  refine ⟨C * max 1 D,fun t ht u hu hj ha' ↦ ?_⟩
  have hv (x : E n) (hx : x ∈ disk n R) : (t,x,u x) ∈ V :=
    ⟨ht,hx,ha' _ hx,(le_abs_self _).trans (hj.val _ hx)⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [value_eq_inverseRhs hkn hu hx,value_eq_inverseRhs hkn hu hy,NNReal.coe_mul,mul_assoc]
  refine (hC.dist_le_mul _ (hv x hx) _ (hv y hy)).trans
    (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  simp only [Prod.dist_eq,dist_self,NNReal.coe_max,NNReal.coe_one]
  refine max_le (by positivity) (max_le ?_ ?_)
  · exact le_mul_of_one_le_left dist_nonneg (le_max_left _ _)
  · exact ((hj.val_lip hu.cap.reg).dist_le_mul x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

end CapillaryCurvature.QuotientEK
