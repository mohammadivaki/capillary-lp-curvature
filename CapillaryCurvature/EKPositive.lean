import CapillaryCurvature.SymbolStrict
import CapillaryLp.ReflectedEstimate

/-! # Positivity of the reflected linearization -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open CapillaryLp CapillaryLp.DiskSpace Matrix
open CapillaryLp.EK hiding plane plane_apply plane_symm planes_compact planes_elliptic Frame

namespace CapillaryCurvature.QuotientEK

variable {n k : ℕ} {R δ l L B J : ℝ} {D : ℝ≥0} {x y a b : E n}
    {X Y P Q : Mat n} {V W : Set (Mat n)} {u : E n → ℝ}

open CapillaryCurvature.Continuation.Symbol

theorem cleared (hk : 1 ≤ k) (hkn : k < n) (hx : X.PosDef) (y : E n) (hb : b ≠ 0) :
    0 < Interior.A k (X.det / md k (Hess w y) X) X (Hess w y) (CapillaryLp.outer b b) := by
  have hm := md_pos (Hess_w_pos y) hx k
  apply cleared_pos hk hkn hx (div_pos hx.det_pos hm) _ hb
  rw [md_top,← md_rev _ _ hkn.le,div_mul_cancel₀ _ hm.ne']

theorem reflected_positive (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n) (hx : X.PosDef)
    (hp : P ∈ conjugates R (weightSet n R)) (hb : b ≠ 0) :
    0 < Interior.A k (X.det / md k P X) X P (CapillaryLp.outer b b) := by
  rcases hp with ⟨y,_,rfl⟩|⟨⟨v,Z⟩,⟨hv,⟨y,_,rfl⟩⟩,rfl⟩
  · exact cleared hk hkn hx y hb
  have hn := outer_ne hR hv.2
  have hm : mirror v b ≠ 0 := norm_pos_iff.mp (by rw [mirror_norm hn]; exact norm_pos_iff.mpr hb)
  have he (j : ℕ) (H T : Mat n) :
      md j (conjugate (mirror v) H) (conjugate (mirror v) T) = md j H T := by
    rw [conjugate_apply,conjugate_apply,md_congr,mirror_det hn,one_mul]
  have hd : (conjugate (mirror v) X).det = X.det := by
    simpa only [md_top] using he n X X
  have ha := cleared hk hkn (mirror_pd hn hx) y hm
  rw [hd,← he k (Hess w y) (conjugate (mirror v) X),mirror_twice hn,← mirror_outer hn,
    Interior.A_apply] at ha
  have hz (j : ℕ) : slot j (conjugate (mirror v) X) (Hess w y)
      (conjugate (mirror v) (CapillaryLp.outer b b)) =
      slot j X (conjugate (mirror v) (Hess w y)) (CapillaryLp.outer b b) := by
    simpa only [mirror_twice hn] using slot_mirror hn j X
      (conjugate (mirror v) (Hess w y)) (CapillaryLp.outer b b)
  rw [hz,hz] at ha
  exact ha

end CapillaryCurvature.QuotientEK
