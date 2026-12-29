import CapillaryCurvature.EKFrame
import CapillaryCurvature.Convex

/-! # A common Hölder exponent for the second derivatives up to the boundary -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open CapillaryLp CapillaryLp.DiskSpace Matrix
open CapillaryLp.EK hiding plane plane_apply plane_symm planes_compact planes_elliptic Frame frame_exists frame_estimate uniform_estimate

namespace CapillaryCurvature.QuotientEK

variable {n k : ℕ} {R δ l L B J : ℝ} {D C : ℝ≥0} {x y a b : E n}
    {X Y P Q : Mat n} {V W : Set (Mat n)} {u : E n → ℝ}


theorem frame_exists (hR : 0 < R) (hu : Cap R u) (h : DiskSpace.JetBound R D u)
    (ht : LipschitzOnWith C (reflect R (Hess (w (n:=n)))) (disk n (2*R)))
    (hs : LipschitzOnWith C (shrink (n:=n) R) (disk n (2*R)))
    (hc : LipschitzOnWith C (correction R u) (disk n (2*R)))
    (hb : ∀ x ∈ disk n (2*R), ‖correction R u x‖ ≤ C)
    (hm : LipschitzOnWith C ((fun y => value k (Hess u y) (Hess w y)) ∘ foot R) (disk n (2*R)))
    (hl : ∀ x ∈ disk n R, δ ≤ area n u x) :
    Nonempty (Frame R k δ C (conjugates R (hessSet n D))
      (conjugates R (weightSet n R)) (kelvin R u)) := by
  have he (x : E n) : md n (reflect R (Hess u) x) (reflect R (Hess w) x) =
      (area n u ∘ foot R) x := reflect_md hR n _ _ x
  have he' (x : E n) : value k (reflect R (Hess u) x) (reflect R (Hess w) x) =
      value k (Hess u (foot R x)) (Hess w (foot R x)) := by
    have hh := reflect_md hR n (Hess u) (Hess w) x
    simp only [md_top] at hh
    unfold value
    rw [reflect_md hR k,hh]
  refine ⟨⟨reflect R (Hess u),reflect R (Hess w),shrink R,correction R u,
    (of_c2 hu.reg hu.robin).kelvin_cd hR,fun _ hx => reflect_mem hR ?_ hx,
    fun x _ => reflect_pd hR (fun _ hz => hu.Hess_posDef hz) x,
    fun _ hx => reflect_mem hR (fun _ hz => mem_image_of_mem _ hz) hx,?_,
    fun _ _ => shrink_mem hR _,hb,fun _ _ => kelvin_formula hR hu.reg hu.robin _,
    ht,hs,hc,?_⟩⟩
  · intro y hy
    exact ⟨D2 u y,mem_closedBall_zero_iff.mpr (h.second _ hy),matOf_Hess u y⟩
  · intro x _
    rw [he]; exact hl _ (foot_mem hR _)
  · simp only [he']
    exact hm

theorem uniform_estimate {ι : Type*} {U : ι → E n → ℝ}
    (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n) (hδ : 0 < δ)
    (hu : ∀ i, Cap R (U i)) (hd : ∀ i, C3 R (U i)) (h : ∀ i, DiskSpace.JetBound R D (U i))
    (hl : ∀ i, ∀ x ∈ disk n R, δ ≤ area n (U i) x)
    (hm : ∀ i, LipschitzOnWith C (fun y => value k (Hess (U i) y) (Hess w y)) (disk n R)) :
    ∃ (α B : ℝ≥0), 0 < α ∧ α < 1 ∧ ∀ i, HolderOnWith B α (D2 (U i)) (disk n R) := by
  obtain ⟨T,ht⟩ := reflect_weight_lip n hR
  obtain ⟨S,hs⟩ := shrink_lip n hR
  obtain ⟨L,hf⟩ := foot_lip n hR
  obtain ⟨K,M,hc⟩ := correction_uniform hR (fun i => (hu i).reg) (fun i => (hu i).robin) h
  obtain ⟨J,hT,hS,hK,hM,hL⟩ := common_constant T S K M (C*L)
  obtain ⟨α,B,hα,ha,he⟩ := frame_estimate hR hk hkn hδ (support hk hkn) J
    (conjugates_compact hR (hessSet_compact n D))
  refine ⟨α,B,hα,ha,fun i => ?_⟩
  have hv : LipschitzOnWith J (correction R (U i)) (disk n (2*R)) :=
    holderOnWith_one.mp ((hc i).1.mono_const hK)
  have hg := (hm i).comp hf (show MapsTo (foot R) (disk n (2*R)) (disk n R) from
    fun _ _ => foot_mem hR _)
  obtain ⟨F⟩ := frame_exists hR (hu i) (h i) (ht.weaken hT) (hs.weaken hS)
    hv (fun _ hx => ((hc i).2 _ hx).trans (NNReal.coe_le_coe.mpr hM)) (hg.weaken hL) (hl i)
  have he' := he _ F (kelvin_holds hR (hd i) (hu i).robin hα ha.le hv)
  exact he'.congr (D2_eq hR (fun _ _ => F.reg.contDiffAt) (hu i).reg kelvin_in)

end CapillaryCurvature.QuotientEK


