import CapillaryCurvature.Equation
import CapillaryLp.CapCoordinates
import CapillaryLp.PrincipalCurvatures

/-! # The prescribed principal curvatures on the translated cap

We use the inverse of the translated Gauss map to evaluate the principal
curvatures. The equality in the chart holds up to the boundary. -/
noncomputable section

open CapillaryLp CapillaryLp.Wide Set
open scoped ContDiff

namespace CapillaryCurvature

variable {n k : ℕ} {θ p : ℝ} {Φ : E (n+1) → ℝ} {φ u : E n → ℝ}
  {Γ : Set (E (n+1))} {K : Solid (n+1)} {ν : E (n+1) → E (n+1)}

/-- Hypotheses on the datum in Theorem 1.1. Values off the cap are arbitrary. -/
structure DataOnCap (θ : ℝ) (Φ : E (n+1) → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ Φ (unitCap n θ)
  positive : ∀ q ∈ unitCap n θ, 0 < Φ q
  even : ∀ q ∈ unitCap n θ, Φ (horizontalReflection q) = Φ q

theorem DataOnCap.extend (hΦ : DataOnCap θ Φ) (hθ : Acute θ) :
    ∃ φ : E n → ℝ, Smooth (Real.tan θ) φ ∧ Positive (Real.tan θ) φ ∧
      EvenOn (Real.tan θ) φ ∧ EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ)) := by
  obtain ⟨φ,hφ,hf⟩ := extend_pull hθ hΦ.smooth
  have hm := (zeta_bijective n hθ).mapsTo
  refine ⟨φ,hφ,fun _ hx => ?_,fun x hx => ?_,hf⟩
  · rw [hf hx]
    exact hΦ.positive _ (hm hx)
  · rw [hf (by simpa using hx : -x ∈ disk n (Real.tan θ)),hf hx]
    simpa only [Wide.pull,Function.comp_apply,zeta_reflect] using hΦ.even _ (hm hx)

/-- Equation (1.1), with the elementary symmetric function evaluated on the
roots of the characteristic polynomial of the shape operator. -/
def PrescribedCurvature (θ : ℝ) (k : ℕ) (p : ℝ) (Φ : E (n+1) → ℝ)
    (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) : Prop :=
  ∀ q ∈ unitCap n θ, Φ q * capSupport θ Γ ν q ^ (p-1) *
    (principalCurvatures Γ ν (inverseNormal θ Γ ν q)).esymm k = 1

/-- An even, smooth, strictly convex capillary hypersurface solving (1.1). -/
def GeometricSolution (θ : ℝ) (k : ℕ) (p : ℝ) (Φ : E (n+1) → ℝ)
    (Γ : Set (E (n+1))) : Prop :=
  EvenSurface Γ ∧ ∃ K ν, CapillarySurface θ Γ K ν ∧ PrescribedCurvature θ k p Φ Γ ν

theorem curvature_in_chart (hθ : Acute θ) (hk : k ≤ n)
    (hu : Cap (Real.tan θ) u) (hΓ : CapillarySurface θ (sheet (Real.tan θ) u) K ν)
    (hν : ∀ y ∈ disk n (Real.tan θ), ν (position u y) = direction y)
    {x : E n} (hx : x ∈ disk n (Real.tan θ)) :
    (principalCurvatures (sheet (Real.tan θ) u) ν
      (inverseNormal θ (sheet (Real.tan θ) u) ν (zeta (Real.tan θ) x))).esymm k =
        curvature k u x := by
  have hm : MapsTo (position u) (disk n (Real.tan θ)) (sheet (Real.tan θ) u) :=
    fun _ hy => mem_image_of_mem _ hy
  have hi := (normal_bijective hΓ (of_acute hθ)).injOn
    (inverse_right hΓ (of_acute hθ) ((zeta_bijective n hθ).mapsTo hx)).1 (hm hx)
    ((normal_inverse hΓ (of_acute hθ) ((zeta_bijective n hθ).mapsTo hx)).trans
      ((zeta_rhs hθ x).trans (hν x hx).symm))
  rw [hi]
  exact principal_esymm hu hθ.tan_pos hx (hΓ.charts _ (hm hx)) hm hν hk

theorem prescribedCurvature_iff (hθ : Acute θ) (hk : k ≤ n)
    (hu : Cap (Real.tan θ) u) (hΓ : CapillarySurface θ (sheet (Real.tan θ) u) K ν)
    (hν : ∀ y ∈ disk n (Real.tan θ), ν (position u y) = direction y)
    (hf : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ))) :
    PrescribedCurvature θ k p Φ (sheet (Real.tan θ) u) ν ↔
      ∀ x ∈ disk n (Real.tan θ), φ x * support u x ^ (p-1) * curvature k u x = 1 := by
  have hs := hu.supports.unique (support_pull hΓ hθ)
  constructor
  · intro h x hx
    rw [hf hx,hs hx,← curvature_in_chart hθ hk hu hΓ hν hx]
    exact h _ ((zeta_bijective n hθ).mapsTo hx)
  · intro h q hq
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    rw [curvature_in_chart hθ hk hu hΓ hν hx]
    have he := h x hx
    rw [hf hx,hs hx] at he
    exact he

theorem Solution.surface (h : Solution (Real.tan θ) k p φ u)
    (hn : 0 < n) (hθ : Acute θ) (hk : k ≤ n)
    (hs : Smooth (Real.tan θ) u) (he : EvenOn (Real.tan θ) u)
    (hf : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ))) :
    GeometricSolution θ k p Φ (sheet (Real.tan θ) u) := by
  have hΓ := h.cap.capillary hs hn hθ
  refine ⟨(h.cap.even_iff hθ.tan_pos).mpr he,_,_,hΓ,
    (prescribedCurvature_iff hθ hk h.cap hΓ ?_ hf).mpr h.eqn⟩
  intro y hy
  rw [outerNormal,normalIndex_position h.cap hy]

theorem geometricSolution_iff (hn : 0 < n) (hθ : Acute θ) (hk : k ≤ n)
    (hf : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ))) :
    GeometricSolution θ k p Φ Γ ↔
      ∃ u, Solution (Real.tan θ) k p φ u ∧ Smooth (Real.tan θ) u ∧
        EvenOn (Real.tan θ) u ∧ Γ = sheet (Real.tan θ) u := by
  constructor
  · rintro ⟨he,K,ν,hΓ,hp⟩
    obtain ⟨u,hu,hs,rfl,_,hν⟩ := hΓ.parametrization hθ hn
    have hev := (hu.even_iff hθ.tan_pos).mp he
    exact ⟨u,⟨hu,fun _ hx => hu.support_pos hn hθ.tan_pos hev hx,
      (prescribedCurvature_iff hθ hk hu hΓ hν hf).mp hp⟩,hs,hev,rfl⟩
  · rintro ⟨u,h,hs,he,rfl⟩
    exact h.surface hn hθ hk hs he hf

end CapillaryCurvature
