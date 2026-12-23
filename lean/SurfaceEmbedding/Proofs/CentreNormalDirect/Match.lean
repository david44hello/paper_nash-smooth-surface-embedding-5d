-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.NormalFields.Index
public import SurfaceEmbedding.Defs.Disks

@[expose] public section

/-!
# Making two normal fields equal on a disk

Let two normal fields have the same index at a point `c` of a coordinate disk and no other singular points
near the closed disk. Then one of them can be changed near the disk, so that it is equal to the other one
on the closed disk. The complex quotient `b` has order zero at `c`. First `b` is composed with a contraction
towards `c`, so that it becomes an exponential on the disk, and then the exponent is cut off.
-/

namespace SurfaceEmbedding.CentreNormalDirect

open Set Topology Filter Manifold NormalFields
open scoped ContDiff Manifold ComplexConjugate

/-- A function of order zero can be changed to be one on a closed ball, off the point. -/
theorem exists_flat {c₀ y₀ : E 2} {r R : ℝ} (hr : 0 < r) (hR : r < R) (hy₀ : y₀ ∈ Metric.ball c₀ r)
    {b : E 2 → ℂ} (hb : ∀ y ∈ Metric.ball c₀ R, y ≠ y₀ → ContDiffAt ℝ ∞ b y ∧ b y ≠ 0)
    (h0 : HasOrd b y₀ 0) :
    ∃ (b' : E 2 → ℂ) (R' : ℝ), r ≤ R' ∧ R' < R ∧
      (∀ y ∈ Metric.ball c₀ R, y ≠ y₀ → ContDiffAt ℝ ∞ b' y ∧ b' y ≠ 0) ∧
      (∀ y ∈ Metric.closedBall c₀ r, y ≠ y₀ → b' y = 1) ∧ ∀ y ∉ Metric.ball c₀ R', b' y = b y := by
  obtain ⟨β, hβ⟩ := h0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hβ)
  obtain ⟨d, hd, hdR⟩ : ∃ d : ℝ, 0 < d ∧ r + 4 * d = R := ⟨(R - r) / 4, by linarith, by ring⟩
  let χ : ContDiffBump c₀ := ⟨r + 2 * d, r + 3 * d, by linarith, by linarith⟩
  let χ₂ : ContDiffBump c₀ := ⟨r, r + d, hr, by linarith⟩
  have hR0 : 0 < 4 * R := by linarith
  obtain ⟨ε, hε, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * (4 * R) ≤ δ := by
    refine ⟨min 1 (δ / (4 * R)), lt_min one_pos (div_pos hδ hR0), min_le_left _ _, ?_⟩
    calc min 1 (δ / (4 * R)) * (4 * R) ≤ δ / (4 * R) * (4 * R) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le
      _ = δ := div_mul_cancel₀ _ hR0.ne'
  let ρ : E 2 → ℝ := fun y => 1 - (1 - ε) * χ y
  have hρ0 : ∀ y, 0 < ρ y := fun y => by
    have h1 : χ y ≤ 1 := χ.le_one
    have h2 : 0 ≤ χ y := χ.nonneg
    simp only [ρ]
    nlinarith
  have hρ1 : ∀ y, ρ y ≤ 1 := fun y => by
    have h2 : 0 ≤ χ y := χ.nonneg
    simp only [ρ]
    nlinarith
  let T : E 2 → E 2 := fun y => y₀ + ρ y • (y - y₀)
  have hTs : ContDiff ℝ ∞ T := contDiff_const.add
    ((contDiff_const.sub (contDiff_const.mul χ.contDiff)).smul (contDiff_id.sub contDiff_const))
  have hT0 : ∀ y, y ≠ y₀ → T y ≠ y₀ := fun y hy h => by
    have h1 : ρ y • (y - y₀) = 0 := by simpa [T] using h
    exact (smul_ne_zero (hρ0 y).ne' (sub_ne_zero.2 hy)) h1
  have hTR : ∀ y ∈ Metric.ball c₀ R, T y ∈ Metric.ball c₀ R := fun y hy =>
    (convex_ball c₀ R).add_smul_sub_mem (Metric.ball_subset_ball hR.le hy₀) hy ⟨(hρ0 y).le, hρ1 y⟩
  have hTin : ∀ y ∈ Metric.closedBall c₀ (r + 2 * d), dist (T y) y₀ < δ := fun y hy => by
    have h1 : χ y = 1 := χ.one_of_mem_closedBall hy
    have h2 : T y - y₀ = ε • (y - y₀) := by simp [T, ρ, h1]
    rw [dist_eq_norm, h2, norm_smul, Real.norm_of_nonneg hε.le, ← dist_eq_norm]
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball] at hy₀
    have h3 : dist y y₀ < 4 * R := by linarith [dist_triangle_right y y₀ c₀]
    exact (mul_lt_mul_of_pos_left h3 hε).trans_le hεδ
  have hTout : ∀ y ∉ Metric.ball c₀ (r + 3 * d), T y = y := fun y hy => by
    have h1 : χ y = 0 := χ.zero_of_le_dist (by simpa using hy)
    simp [T, ρ, h1]
  let γ : E 2 → ℂ := fun y => -((χ₂ y : ℝ) : ℂ) * β (T y)
  have hγ : ∀ y ∈ Metric.ball c₀ R, y ≠ y₀ → ContDiffAt ℝ ∞ γ y := by
    intro y hy hy0
    by_cases h1 : y ∈ Metric.closedBall c₀ (r + d)
    · have h2 := (hball (hTin y (Metric.closedBall_subset_closedBall (by linarith) h1))
        (hT0 y hy0)).1
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y χ₂.contDiffAt).neg.mul
        (h2.comp y hTs.contDiffAt)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h1] with z hz
      have h2 : χ₂ z = 0 := by
        refine χ₂.zero_of_le_dist ?_
        rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hz
        exact hz.le
      simp [γ, h2]
  refine ⟨fun y => b (T y) * Complex.exp (γ y), r + 3 * d, by linarith, by linarith, ?_, ?_, ?_⟩
  · intro y hy hy0
    have h1 := hb (T y) (hTR y hy) (hT0 y hy0)
    exact ⟨(h1.1.comp y hTs.contDiffAt).mul (hγ y hy hy0).cexp,
      mul_ne_zero h1.2 (Complex.exp_ne_zero _)⟩
  · intro y hy hy0
    have h1 := (hball (hTin y (Metric.closedBall_subset_closedBall (by linarith) hy))
      (hT0 y hy0)).2
    have h2 : χ₂ y = 1 := χ₂.one_of_mem_closedBall hy
    simp only [h1, γ, h2, zpow_zero, one_mul, Complex.ofReal_one, neg_mul, Complex.exp_neg]
    exact mul_inv_cancel₀ (Complex.exp_ne_zero _)
  · intro y hy
    have h1 : χ₂ y = 0 := by
      refine χ₂.zero_of_le_dist ?_
      rw [Metric.mem_ball, not_lt] at hy
      exact le_trans (by simp only [χ₂]; linarith) hy
    simp [γ, h1, hTout y hy]

section Quotient

theorem coor_act {a b n : E 4} (h : 0 < gramDet a b) (ha : inner ℝ a n = 0) (hb : inner ℝ b n = 0)
    (hn : n ≠ 0) (z : ℂ) : coor a b n (act a b z n) = z := by
  have hnn : inner ℝ n n ≠ 0 := fun h0 => hn (inner_self_eq_zero.1 h0)
  have h1 : inner ℝ (rot a b n) n = 0 := by rw [real_inner_comm, inner_self_rot]
  have h2 := inner_rot_rot h ha hb
  apply Complex.ext
  · simp only [coor, act, inner_add_left, real_inner_smul_left, h1]
    field_simp
    ring
  · simp only [coor, act, inner_add_left, real_inner_smul_left, h2, inner_self_rot]
    field_simp
    ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]
  {F τ s : M → E 4} {φ : OpenPartialHomeomorph M (E 2)} {p x : M} {k : ℤ}

/-- The complex quotient of two normal fields, in a chart. -/
noncomputable def quot (F τ s : M → E 4) (φ : OpenPartialHomeomorph M (E 2)) (y : E 2) : ℂ :=
  coor (tv F φ 0 (φ.symm y)) (tv F φ 1 (φ.symm y)) (τ (φ.symm y)) (s (φ.symm y))

theorem quot_eq (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hx : x ∈ φ.source)
    (hτ : Reg F τ x) {z : ℂ} (h : s x = actF F φ x z (τ x)) : quot F τ s φ (φ x) = z := by
  have h1 := (normal_iff hF.1 hφ hx).1 hτ.normal
  rw [quot, φ.left_inv hx, h]
  exact coor_act (gramDet_tv_pos hF hφ hx) h1.1 h1.2 hτ.ne_zero z

theorem actF_quot (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hx : x ∈ φ.source)
    (hτ : Reg F τ x) (hs : Reg F s x) : actF F φ x (quot F τ s φ (φ x)) (τ x) = s x := by
  have h1 := (normal_iff hF.1 hφ hx).1 hτ.normal
  have h2 := (normal_iff hF.1 hφ hx).1 hs.normal
  rw [quot, φ.left_inv hx]
  exact act_coor (gramDet_tv_pos hF hφ hx) h1.1 h1.2 hτ.ne_zero h2.1 h2.2

theorem contDiffAt_quot (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hx : x ∈ φ.source) (hτ : Reg F τ x) (hs : Reg F s x) :
    ContDiffAt ℝ ∞ (quot F τ s φ) (φ x) :=
  contDiffAt_symm hφ hx (contMDiffAt_coor hF hφ hx hτ.smooth hτ.ne_zero hs.smooth)

theorem quot_ne_zero (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hx : x ∈ φ.source) (hτ : Reg F τ x) (hs : Reg F s x) : quot F τ s φ (φ x) ≠ 0 := by
  intro h0
  have h1 := actF_quot hF hφ hx hτ hs
  rw [h0] at h1
  refine hs.ne_zero (h1.symm.trans ?_)
  simp [actF, act]

theorem actF_mul (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hx : x ∈ φ.source)
    (hτ : Reg F τ x) (z w : ℂ) :
    actF F φ x (z * w) (τ x) = actF F φ x z (actF F φ x w (τ x)) := by
  have h1 := (normal_iff hF.1 hφ hx).1 hτ.normal
  exact act_mul (gramDet_tv_pos hF hφ hx) h1.1 h1.2

omit [ChartedSpace (E 2) M] in
theorem eventually_symm (hp : p ∈ φ.source) {P : M → Prop} (h : ∀ᶠ x in 𝓝[≠] p, P x) :
    ∀ᶠ y in 𝓝[≠] (φ p), y ∈ φ.target ∧ P (φ.symm y) := by
  have h1 : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
    have := φ.continuousAt_symm (φ.map_source hp)
    rwa [ContinuousAt, φ.left_inv hp] at this
  have h2 := h1.eventually (eventually_nhdsWithin_iff.1 h)
  filter_upwards [nhdsWithin_le_nhds h2, nhdsWithin_le_nhds (φ.open_target.mem_nhds
    (φ.map_source hp)), self_mem_nhdsWithin] with y h3 h4 h5
  refine ⟨h4, h3 fun h6 => h5 ?_⟩
  rw [mem_singleton_iff] at h6 ⊢
  rw [← h6, φ.right_inv h4]

/-- The quotient of two fields with the same index has order zero. -/
theorem hasOrd_quot [T1Space M] (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ φ.source) (hs : HasIdx F s p k) (hτ : HasIdx F τ p k) :
    HasOrd (quot F τ s φ) (φ p) 0 := by
  have hr := (hτ φ hφ hp).eventually_reg hF hφ hp
  obtain ⟨n₁, f₁, hn₁, hf₁, h₁⟩ := hs φ hφ hp
  obtain ⟨n₂, f₂, hn₂, hf₂, h₂⟩ := hτ φ hφ hp
  have hg : HasOrd (quot F n₂ n₁ φ) (φ p) 0 := by
    refine hasOrd_zero ?_ (quot_ne_zero hF hφ hp hn₂.self_of_nhds hn₁.self_of_nhds)
    have h1 : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
      have := φ.continuousAt_symm (φ.map_source hp)
      rwa [ContinuousAt, φ.left_inv hp] at this
    filter_upwards [h1.eventually hn₁, h1.eventually hn₂, φ.open_target.mem_nhds (φ.map_source hp)]
      with y h2 h3 h4
    have h5 := contDiffAt_quot hF hφ (φ.map_target h4) h3 h2
    rwa [φ.right_inv h4] at h5
  have h := (hf₁.mul hg).mul (hf₂.zpow (-1))
  rw [show k + 0 + k * (-1) = 0 by ring] at h
  refine h.congr ?_
  filter_upwards [eventually_symm hp (nhdsWithin_le_nhds hn₁),
    eventually_symm hp (nhdsWithin_le_nhds hn₂), eventually_symm hp h₁, eventually_symm hp h₂,
    eventually_symm hp hr, hf₂.eventually] with y h3 h4 h5 h6 h7 h8
  have hy := φ.map_target h3.1
  have h9 := h5.2
  have h10 := h6.2
  have h11 := actF_quot hF hφ hy h4.2 h3.2
  rw [φ.right_inv h3.1] at h9 h10 h11
  have key := quot_eq (s := s) hF hφ hy h7.2 (z := f₁ y * quot F n₂ n₁ φ y * f₂ y ^ (-1 : ℤ)) (by
    rw [h10, ← actF_mul hF hφ hy h4.2, mul_assoc, zpow_neg_one, inv_mul_cancel₀ h8.2, mul_one,
      actF_mul hF hφ hy h4.2, h11, h9])
  rwa [φ.right_inv h3.1] at key

end Quotient

section Disk

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [T2Space M] {F τ s : M → E 4}
  {k : ℤ} {c : M} {N : Set M}

/-- **Two normal fields with the same index at the only singular point in a disk can be made equal on the
closed disk.** The field `s` changes only in the neighbourhood `N` of the disk. -/
theorem exists_match (hF : Imm F) (D : CoordDisk M) (hN : IsOpen N) (hD : D.closedDisk ⊆ N)
    (hc : c ∈ D.carrier) (hτ : ∀ x ∈ N, x ≠ c → Reg F τ x) (hs : ∀ x ∈ N, x ≠ c → Reg F s x)
    (hτk : HasIdx F τ c k) (hsk : HasIdx F s c k) :
    ∃ s', EqOn s' s Nᶜ ∧ (∀ x, x ≠ c → Reg F s x → Reg F s' x) ∧
      ∀ q ∈ D.closedDisk, q ≠ c → s' q = τ q := by
  classical
  set φ := D.round with hφ'
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := D.round_mem
  obtain ⟨y₀, hy₀, hyc⟩ := hc
  have hy₀t : y₀ ∈ φ.target := D.closedBall_subset (Metric.ball_subset_closedBall hy₀)
  have hcs : c ∈ φ.source := by
    rw [← hyc]
    exact φ.map_target hy₀t
  have hφc : φ c = y₀ := by
    rw [← hyc]
    exact φ.right_inv hy₀t
  have hG : IsOpen (φ.target ∩ φ.symm ⁻¹' N) := φ.isOpen_inter_preimage_symm hN
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall D.center D.radius).exists_cthickening_subset_open hG
    fun y hy => ⟨D.closedBall_subset hy, hD ⟨y, hy, rfl⟩⟩
  rw [cthickening_closedBall hδ.le D.radius_pos.le] at hsub
  set R := δ + D.radius with hR
  have hrR : D.radius < R := by linarith
  let O : Set M := φ.source ∩ φ ⁻¹' Metric.ball D.center R
  have hO : IsOpen O := φ.isOpen_inter_preimage Metric.isOpen_ball
  have hON : O ⊆ N := by
    rintro x ⟨hx, hxR⟩
    have h1 := (hsub (Metric.ball_subset_closedBall hxR)).2
    rwa [mem_preimage, φ.left_inv hx] at h1
  have hbs : ∀ y ∈ Metric.ball D.center R, y ≠ y₀ →
      ContDiffAt ℝ ∞ (quot F τ s φ) y ∧ quot F τ s φ y ≠ 0 := by
    intro y hy hy0
    have h1 := hsub (Metric.ball_subset_closedBall hy)
    have h2 : φ.symm y ≠ c := fun h => hy0 (by rw [← hφc, ← h, φ.right_inv h1.1])
    have h3 := contDiffAt_quot hF hφ (φ.map_target h1.1) (hτ _ h1.2 h2) (hs _ h1.2 h2)
    have h4 := quot_ne_zero hF hφ (φ.map_target h1.1) (hτ _ h1.2 h2) (hs _ h1.2 h2)
    rw [φ.right_inv h1.1] at h3 h4
    exact ⟨h3, h4⟩
  have hb0 : HasOrd (quot F τ s φ) y₀ 0 := hφc ▸ hasOrd_quot hF hφ hcs hsk hτk
  obtain ⟨b, R', hrR', hR', hb, hb1, hbout⟩ := exists_flat D.radius_pos hrR hy₀ hbs hb0
  let s' : M → E 4 := fun x => if x ∈ O then actF F φ x (b (φ x)) (τ x) else s x
  let C : Set M := φ.symm '' Metric.closedBall D.center R'
  have hCt : Metric.closedBall D.center R' ⊆ φ.target := fun y hy =>
    (hsub (Metric.closedBall_subset_closedBall hR'.le hy)).1
  have hC : IsClosed C := ((isCompact_closedBall D.center R').image_of_continuousOn
    (φ.continuousOn_symm.mono hCt)).isClosed
  have hCO : C ⊆ O := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨φ.map_target (hCt hy), ?_⟩
    rw [mem_preimage, φ.right_inv (hCt hy)]
    exact Metric.closedBall_subset_ball hR' hy
  have hoff : ∀ x ∉ C, s' x = s x := by
    intro x hx
    by_cases hxO : x ∈ O
    · have h1 : φ x ∉ Metric.closedBall D.center R' := fun h => hx ⟨φ x, h, φ.left_inv hxO.1⟩
      have h2 : x ≠ c := by
        rintro rfl
        exact h1 (hφc ▸ Metric.closedBall_subset_closedBall hrR' (Metric.ball_subset_closedBall hy₀))
      simp only [s', ite_eq_left hxO, hbout _ fun h => h1 (Metric.ball_subset_closedBall h)]
      exact actF_quot hF hφ hxO.1 (hτ x (hON hxO) h2) (hs x (hON hxO) h2)
    · simp only [s', ite_eq_right hxO]
  refine ⟨s', fun x hx => hoff x fun h => hx (hON (hCO h)), fun x hxc hxs => ?_, ?_⟩
  · by_cases hxO : x ∈ O
    · have h1 : φ x ≠ y₀ := fun h => hxc (φ.injOn hxO.1 hcs (h.trans hφc.symm))
      have h2 := hb (φ x) hxO.2 h1
      refine ((hτ x (hON hxO) hxc).act hF hφ hxO.1 h2.1 h2.2).congr ?_
      filter_upwards [hO.mem_nhds hxO] with y hy
      simp only [s', ite_eq_left hy]
    · refine hxs.congr ?_
      filter_upwards [hC.isOpen_compl.mem_nhds fun h => hxO (hCO h)] with y hy using hoff y hy
  · rintro _ ⟨y, hy, rfl⟩ hyc'
    have hyt := D.closedBall_subset hy
    have h1 : φ (φ.symm y) = y := φ.right_inv hyt
    have h2 : φ.symm y ∈ O := by
      refine ⟨φ.map_target hyt, ?_⟩
      rw [mem_preimage, h1]
      exact Metric.closedBall_subset_ball hrR hy
    have h3 : y ≠ y₀ := by
      rintro rfl
      exact hyc' hyc
    change s' (φ.symm y) = τ (φ.symm y)
    simp only [s', ite_eq_left h2, h1, hb1 y hy h3]
    exact act_one

end Disk

end SurfaceEmbedding.CentreNormalDirect
