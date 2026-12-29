import CapillaryCurvature.EKPlanes

/-! # The Evans–Krylov oscillation estimate for reflected quotient equations -/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open CapillaryLp CapillaryLp.DiskSpace Matrix
open CapillaryLp.EK hiding plane plane_apply plane_symm planes_compact planes_elliptic Frame

namespace CapillaryCurvature.QuotientEK

variable {n k : ℕ} {R δ l L B J K : ℝ} {D : ℝ≥0} {x y a b : E n}
    {X Y P Q : Mat n} {V W : Set (Mat n)} {u : E n → ℝ}

def Supporting (n k : ℕ) : Prop :=
  ∀ {X Y P : Mat n}, X.PosDef → Y.PosDef → P.PosDef →
    plane k X P (X - Y) ≤ value k Y P - value k X P

theorem displaced {s t c e : ℝ} (h : Supporting n k)
    (hx : X.PosDef) (hy : Y.PosDef) (hp : P.PosDef)
    (hL : 0 ≤ L) (he : value k Y P - value k X P ≤ L)
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (h₁ : |plane k X P Y| ≤ B) (h₂ : |plane k X P 1| ≤ B)
    (hs : s ∈ Icc (0:ℝ) 1) (h₃ : |s-t| ≤ K) (h₄ : |c-e| ≤ J) :
    plane k X P ((s • X + c • 1) - (t • Y + e • 1)) ≤ L + K*B + J*B := by
  have ha := (h hx hy hp).trans he
  have hb := (mul_le_mul_of_nonneg_left ha hs.1).trans (mul_le_of_le_one_left hL hs.2)
  have hc : (s-t) * plane k X P Y ≤ K*B :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul h₃ h₁ (abs_nonneg _) hK)
  have hd : (c-e) * plane k X P 1 ≤ J*B :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul h₄ h₂ (abs_nonneg _) hJ)
  rw [map_sub] at hb
  simp only [map_sub,map_add,map_smul,smul_eq_mul]
  linarith only [hb,hc,hd]

structure Frame (R : ℝ) (k : ℕ) (δ : ℝ) (D : ℝ≥0) (V W : Set (Mat n)) (u : E n → ℝ) where
  Z : E n → Mat n
  T : E n → Mat n
  s : E n → ℝ
  c : E n → ℝ
  reg : ContDiff ℝ 2 u
  mem : ∀ x ∈ disk n (2*R), Z x ∈ V
  pos : ∀ x ∈ disk n (2*R), (Z x).PosDef
  coeff : ∀ x ∈ disk n (2*R), T x ∈ W
  level : ∀ x ∈ disk n (2*R), δ ≤ md n (Z x) (T x)
  scale : ∀ x ∈ disk n (2*R), s x ∈ Icc (0:ℝ) 1
  offset : ∀ x ∈ disk n (2*R), |c x| ≤ D
  formula : ∀ x ∈ disk n (2*R), Hess u x = s x • Z x + c x • 1
  lT : LipschitzOnWith D T (disk n (2*R))
  ls : LipschitzOnWith D s (disk n (2*R))
  lc : LipschitzOnWith D c (disk n (2*R))
  lm : LipschitzOnWith D (fun x => value k (Z x) (T x)) (disk n (2*R))

def Frame.field (F : Frame R k δ D V W u) (x : E n) :=
  principal n (plane k (F.Z x) (F.T x))

theorem Frame.state (F : Frame R k δ D V W u) (hx : x ∈ disk n (2*R)) :
    (F.Z x,F.T x) ∈ states n δ V W :=
  ⟨F.mem _ hx,F.coeff _ hx,(F.pos _ hx).posSemidef,F.level _ hx⟩

theorem Frame.bound (F : Frame R k δ D V W u)
    (hB : ∀ X ∈ V, ∀ a : E n, ‖a‖ = 1 → |form X a a| ≤ B)
    (hx : x ∈ disk n (2*R)) (ha : ‖a‖ = 1) : |D2 u x a a| ≤ B + D := by
  rw [← form_Hess F.reg.contDiffAt,F.formula _ hx,form_add,form_smul,form_smul,form_one,
    real_inner_self_eq_norm_sq,ha,one_pow,mul_one]
  refine (abs_add_le _ _).trans (add_le_add ?_ (F.offset _ hx))
  rw [abs_mul,abs_of_nonneg (F.scale _ hx).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (F.scale _ hx).2).trans (hB _ (F.mem _ hx) a ha)

set_option maxHeartbeats 800000 in
theorem Frame.change (F : Frame R k δ D V W u) (hkn : k < n)
    (hδ : 0 < δ) (hL : 0 ≤ L)
    (hm : ∀ X ∈ V, ∀ P ∈ W, ∀ Q ∈ W, md (n-k) X Q - md (n-k) X P ≤ L * dist P Q)
    (hx : x ∈ disk n (2*R)) (hy : y ∈ disk n (2*R)) :
    value k (F.Z y) (F.T x) - value k (F.Z x) (F.T x) ≤
      D * dist x y + (L/δ) * (D * dist x y) := by
    have hg := hm _ (F.mem _ hy) _ (F.coeff _ hy) _ (F.coeff _ hx)
    have hc := hg.trans (mul_le_mul_of_nonneg_left (F.lT.dist_le_mul y hy x hx) hL)
    have hh := lip_sub F.lm hy hx
    rw [dist_comm y x] at hh hc
    have hd := F.level _ hy
    rw [md_top] at hd
    have hv : value k (F.Z y) (F.T x) - value k (F.Z y) (F.T y) ≤
        (L/δ) * (D * dist x y) := by
      unfold value
      rw [← sub_div,md_rev _ _ hkn.le,md_rev (F.T y) _ hkn.le, div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) hc hδ hd
    linarith only [hv,hh]

theorem pairing_displaced {Y₁ Y₂ : Mat n} {s t c e D₁ r : ℝ} (h : Supporting n k)
    (hx : X.PosDef) (hy : Y.PosDef) (hp : P.PosDef)
    (hL : 0 ≤ L) (hD : 0 ≤ D₁) (hr : 0 ≤ r)
    (he : value k Y P - value k X P ≤ D₁*r + L*(D₁*r))
    (h₁ : |plane k X P Y| ≤ B) (h₂ : |plane k X P 1| ≤ B)
    (hs : s ∈ Icc (0:ℝ) 1) (h₃ : |s-t| ≤ D₁*r) (h₄ : |c-e| ≤ D₁*r)
    (ha : Y₁ = s • X + c • 1) (hb : Y₂ = t • Y + e • 1) :
    EK.pairing (principal n (plane k X P)) (Y₁ - Y₂) ≤ (D₁ + L*D₁ + D₁*B + D₁*B)*r := by
  rw [EK.pairing,CapillaryLp.contract,ha,hb]
  have hK := mul_nonneg hD hr
  have hh := displaced h hx hy hp (add_nonneg hK (mul_nonneg hL hK)) he hK hK h₁ h₂ hs h₃ h₄
  exact hh.trans_eq (by ring)
  
theorem sub_bound {G : E n → ℝ} (h : LipschitzOnWith D G (disk n (2*R)))
    (hx : x ∈ disk n (2*R)) (hy : y ∈ disk n (2*R)) :
    |G x - G y| ≤ (D:ℝ) * dist x y := by
  rw [← Real.dist_eq]
  exact h.dist_le_mul x hx y hy

set_option maxHeartbeats 800000 in
theorem Frame.test (F : Frame R k δ D V W u) (hsup : Supporting n k) (hkn : k < n)
    (hδ : 0 < δ) (hp : ∀ P ∈ W, P.PosDef) (hL : 0 ≤ L)
    (hm : ∀ X ∈ V, ∀ P ∈ W, ∀ Q ∈ W, md (n-k) X Q - md (n-k) X P ≤ L * dist P Q)
    (hb : ∀ z ∈ states n δ V W, ∀ Y ∈ V ∪ {1}, |plane k z.1 z.2 Y| ≤ B)
    (hx : x ∈ disk n (2*R)) (hy : y ∈ disk n (2*R)) :
    pairing (F.field x) (Hess u x - Hess u y) ≤ (D + L/δ*D + D*B + D*B) * dist x y := by
  have hi := hb (F.Z x,F.T x) (F.state hx)
  exact pairing_displaced (L:=L/δ) (r:=dist x y) (D₁:=(D:ℝ)) hsup (F.pos x hx) (F.pos y hy)
    (hp (F.T x) (F.coeff x hx)) (div_nonneg hL hδ.le) D.coe_nonneg dist_nonneg
    (F.change hkn hδ hL hm hx hy) (hi (F.Z y) (Or.inl (F.mem y hy))) (hi 1 (Or.inr rfl))
    (F.scale x hx) (sub_bound F.ls hx hy) (sub_bound F.lc hx hy) (F.formula x hx) (F.formula y hy)

theorem frame_estimate (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n) (hδ : 0 < δ)
    (hsup : Supporting n k) (D : ℝ≥0) (hv : IsCompact V) :
    ∃ (α C : ℝ≥0), 0 < α ∧ α < 1 ∧ ∀ u, Frame R k δ D V (conjugates R (weightSet n R)) u →
      Holds α (D2 u) (disk n (2*R)) → HolderOnWith C α (D2 u) (disk n R) := by
  have hw := conjugates_compact hR (weightSet_compact n R)
  have hp := conjugates_pd hR (weightSet_pd (n:=n) (R:=R))
  obtain ⟨l,L,hl,hL,he⟩ := planes_elliptic hk hkn hδ hv hR
  obtain ⟨M,hM,hm⟩ := form_bound hv
  obtain ⟨B,hB,hb⟩ := plane_bound hk hkn hδ hv hw hp
  obtain ⟨K,hK,hg⟩ := md_lip (n-k) hv hw
  obtain ⟨α,C,hα,ha,hh⟩ := estimate (n:=n) (by omega) hl hL hR
    (show 0 ≤ (D:ℝ) + K/δ*D + D*B + D*B by positivity) (show 0 ≤ M + D by positivity)
  refine ⟨α,C,hα,ha,fun u F hu => hh u F.field ?_ hu⟩
  refine ⟨F.reg,⟨hl,hL,fun x hx => ?_⟩,fun _ _ => plane_symm _ _ _,
    fun _ hx _ hy => F.test hsup hkn hδ hp hK hg hb hx hy,fun _ hx _ ha => F.bound hm hx ha⟩
  have hc := he _ (F.state hx)
  exact ⟨fun a => by rw [toQuadraticForm'_apply]; exact hc.1 a,fun a b => hc.2 b a⟩

end CapillaryCurvature.QuotientEK






