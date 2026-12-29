import CapillaryCurvature.ConvexDefs

/-! # Differentiating the inverse quotient in a symmetric direction -/

noncomputable section

open CapillaryLp Matrix Set Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCurvature.QuotientEK

variable {n k : ℕ} {X Y P Q : Mat n}

theorem direction (hkn : k ≤ n) (hx : X.PosDef) (hp : P.PosDef)
    (hy : Y.IsHermitian) :
    HasDerivAt (fun t : ℝ ↦ value k (X + t • Y) P) (-(plane k X P Y)) 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ X + t • Y) Y 0 := by
    have hh := ((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add X
    rw [one_smul] at hh
    exact hh
  have hn := md_hasDeriv hkn (hasDerivAt_const (0:ℝ) P) hd
  have hv := md_hasDeriv (le_refl n) hd (hasDerivAt_const (0:ℝ) P)
  have hh := hn.fun_div hv (by simp [hx.det_pos.ne'])
  simp only [zero_smul,add_zero,md_top,map_zero,mul_zero,zero_add] at hh
  have hm := md_pos hp hx k
  have he : -(plane k X P Y) =
      (((n-k:ℕ):ℝ) * slot (n-k) X P Y * X.det -
        md k P X * (n * slot n X P Y)) / X.det ^ 2 := by
    rw [plane_apply k X P hy, Interior.A_apply]
    have ht := hx.det_pos
    field_simp
    ring
  rw [he]
  exact hh

end CapillaryCurvature.QuotientEK
