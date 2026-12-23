-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LocalCore.Choice
public import SurfaceEmbedding.Proofs.LocalCore.Deficit

@[expose] public section

/-!
# The situation at the centre after the change of the map
-/

namespace SurfaceEmbedding.LocalCore

open Set Topology Manifold Filter Paper CrossingControl
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The disk of radius `ρ` around the centre of a chart, with the chart as coordinates. -/
def centreDisk (φ : OpenPartialHomeomorph M (E 2)) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (ρ : ℝ)
    (h0 : 0 < ρ) (hsub : Metric.closedBall 0 ρ ⊆ φ.target) : CoordDisk M where
  round := φ
  coord := φ
  round_mem := hφ
  coord_mem := hφ
  center := 0
  radius := ρ
  radius_pos := h0
  closedBall_subset := hsub
  image_subset := image_subset_iff.2 fun _ hx => φ.map_target (hsub hx)

variable [IsManifold (𝓡 2) ∞ M]

lemma Y_ne_zero (d : CoordDisk M) {q : M} (hq : q ∈ d.coord.source) : d.Y q ≠ 0 := fun h0 =>
  coef_ne_zero hq hq ((congrArg (mfderiv (𝓡 2) (𝓡 2) d.coord q) h0).trans (map_zero _))

variable {g : Met M} {φ : OpenPartialHomeomorph M (E 2)} {σ s κ θ a b₀ b₁ r₀ r₁ δ : ℝ} {N : ℕ}
  {d : Fin N → CoordDisk M} {b : Fin N → M → ℝ} {ψ : M → ℝ} {U : Set M} {Φ : E 2 → E 4}
  {F : M → E 4} {y : E 4} {A : E 4 ≃ₗᵢ[ℝ] E 4} {r R : ℝ} {p : M} {W : Set M}

namespace PlaneData

variable (hP : PlaneData g φ σ s κ θ a b₀ b₁ r₀ r₁ δ d b ψ U Φ) (hF : Reads φ F y A Φ r) (hr : b₁ < r)
include hP hF hr

/-- The induced metric on the inner ball. -/
lemma gam_eq {q : M} (hq : q ∈ φ.symm '' Metric.ball 0 b₀) (v w : TangentSpace (𝓡 2) q) :
    gam F q v w = g.inner q v w - δ * ringTen g d b ψ q v w := by
  obtain ⟨x, hx, rfl⟩ := hq
  have hxr := Metric.ball_subset_ball (hP.lt.trans hr).le hx
  have h1 : tenMat (gam F) φ x =
      tenMat ((fun q => g.inner q) - (fun q => δ • ringTen g d b ψ q : Ten M)) φ x :=
    (hF.tenMat_eq hxr).trans (hP.induced x hx)
  exact congrArg (fun X : E 2 →L[ℝ] E 2 →L[ℝ] ℝ => X v w) (ten_eq_at hF.mem (hF.sub hxr) h1)

omit hF hr in
/-- The annulus lies in the ball of radius `a`, off the centre. -/
lemma ring_sub {q : M} (hsub : Metric.ball 0 a ⊆ φ.target)
    (hq : q ∈ φ.symm '' {x | r₀ < ‖x‖ ∧ ‖x‖ < r₁}) : q ∈ φ.symm '' Metric.ball 0 a ∧ φ q ≠ 0 := by
  obtain ⟨x, hx, rfl⟩ := hq
  have hxa : x ∈ Metric.ball (0 : E 2) a := mem_ball_zero_iff.2 (hx.2.trans hP.ring.lt_a)
  refine ⟨mem_image_of_mem _ hxa, ?_⟩
  rw [φ.right_inv (hsub hxa)]
  exact norm_pos_iff.1 (hP.ring.pos.trans hx.1)

omit hF hr in
lemma ball_mono : φ.symm '' Metric.ball 0 a ⊆ φ.symm '' Metric.ball 0 b₀ :=
  image_mono (Metric.ball_subset_ball hP.a_le)

lemma isOpen_inner : IsOpen (φ.symm '' Metric.ball (0 : E 2) b₀) :=
  isOpen_ball_image (Metric.ball_subset_closedBall.trans (hF.closedBall_sub (hP.lt.trans hr)))

theorem smooth_h [T2Space M] : IsSmoothSym (hTen g F (φ.symm '' Metric.ball 0 b₀) δ) := by
  have hr₁ : r₁ < b₀ := hP.ring.lt_a.trans_le hP.a_le
  refine isSmoothSym_hTen hF.smooth (hP.isOpen_inner hF hr)
    (isCompact_ball_image (hF.closedBall_sub ((hr₁.trans hP.lt).trans hr))).isClosed
    (image_mono (Metric.closedBall_subset_ball hr₁)) fun q hq hqC => ?_
  obtain ⟨x, hx, rfl⟩ := hq
  have hxr := Metric.ball_subset_ball (hP.lt.trans hr).le hx
  have hx₁ : r₁ ≤ ‖x‖ := by
    by_contra h1
    exact hqC ⟨x, mem_closedBall_zero_iff.2 (not_le.1 h1).le, rfl⟩
  have h1 : tenMat (gam F) φ x = tenMat (fun q => (1 - δ) • g.inner q : Ten M) φ x :=
    ((hF.tenMat_eq hxr).trans (hP.induced x hx)).trans (hP.ring.family_out
      (Metric.ball_subset_closedBall.trans (hF.closedBall_sub ((hr₁.trans hP.lt).trans hr)))
      (hF.sub hxr) hx₁ δ)
  exact ten_eq_at hF.mem (hF.sub hxr) h1

/-- The map is strictly short off the inner ball. -/
lemma short_off {q : M} (hq : q ∉ φ.symm '' Metric.ball 0 b₀)
    (hsh : q ∉ φ.symm '' Metric.closedBall 0 b₁ → ∀ v : TangentSpace (𝓡 2) q, v ≠ 0 →
      gam F q v v < g.inner q v v) {v : TangentSpace (𝓡 2) q} (hv : v ≠ 0) :
    gam F q v v < g.inner q v v := by
  by_cases hq₁ : q ∈ φ.symm '' Metric.closedBall 0 b₁
  · obtain ⟨x, hx, rfl⟩ := hq₁
    have hx₀ : b₀ ≤ ‖x‖ := by
      by_contra h1
      exact hq ⟨x, mem_ball_zero_iff.2 (not_le.1 h1), rfl⟩
    have hxr := Metric.closedBall_subset_ball hr hx
    have h1 : tenMat ((fun q => g.inner q : Ten M) - gam F) φ x = metMat g φ x - inducedMat Φ x := by
      rw [tenMat_sub, hF.tenMat_eq hxr]
      rfl
    have h2 := hP.short x hx₀ (mem_closedBall_zero_iff.1 hx)
    rw [← h1] at h2
    exact sub_pos.1 (pos_of_posDef_at hF.mem (hF.sub hxr) h2 hv)
  · exact hsh hq₁ v hv

theorem metric (q : M) : g.inner q = (gam F + ∑ i, (d i).sq fun q => scaledBump δ b i q ^ 2) q +
    ψ q • hTen g F (φ.symm '' Metric.ball 0 b₀) δ q := by
  by_cases hq : q ∈ φ.symm '' Metric.ball 0 b₀
  · exact metric_in hP.δ_pos hq (hP.gam_eq hF hr hq)
  · have hq₁ : q ∉ φ.symm '' Metric.ball 0 r₁ := fun h1 => hq (image_mono
      (Metric.ball_subset_ball (hP.ring.lt_a.le.trans hP.a_le)) h1)
    refine metric_out hP.δ_pos hq (hP.ring.one_ψ q hq₁) (hP.ring.sum_eq_zero _ fun h1 => hq₁ ?_)
    exact image_mono (fun x hx => mem_ball_zero_iff.2 hx.2) h1

theorem hess_pos (i : Fin N) {q : M} (hq : q ∈ (d i).closedDisk) :
    0 < (d i).hess (gam F + ∑ j with j < i, (d j).sq fun q => scaledBump δ b j q ^ 2) q := by
  have hsub : Metric.ball (0 : E 2) a ⊆ φ.target := (Metric.ball_subset_ball hP.a_le).trans
    (Metric.ball_subset_closedBall.trans (hF.closedBall_sub (hP.lt.trans hr)))
  have hqB := hP.ball_mono (hP.ring_sub hsub (hP.ring.disks i hq)).1
  rw [CoreAssembly.hess_congr (d i) (T' := shifted (fun q => g.inner q)
    ((∑ j with j < i, (d j).sq fun q => b j q ^ 2) - ringTen g d b ψ) δ) ?_ ((d i).image_subset hq)]
  · exact hP.hess i q hq
  · filter_upwards [(hP.isOpen_inner hF hr).mem_nhds hqB] with z hz
      using partial_eq hP.δ_pos (hP.gam_eq hF hr hz) _

/-- All conditions at the centre. -/
theorem coreAt [T2Space M] (htra : SecondFormTransfer.{u}) (hφ : IsNormalChart g φ p R)
    (hRW : φ.symm '' Metric.closedBall 0 R ⊆ W) (hbR : b₁ < R)
    (hdet : LinearMap.det (A.toLinearEquiv : E 4 →ₗ[ℝ] E 4) = 1)
    (hsh : ∀ q ∈ W, q ∉ φ.symm '' Metric.closedBall 0 b₁ → ∀ v : TangentSpace (𝓡 2) q, v ≠ 0 →
      gam F q v v < g.inner q v v) :
    ∃ D : CoordDisk M, CoreAt g F s p W D d (scaledBump δ b) ψ
      (hTen g F (φ.symm '' Metric.ball 0 b₀) δ) U (φ.symm '' Metric.ball 0 a) (tau κ φ A Φ) := by
  obtain ⟨ρ, hρ₁, hρa⟩ := exists_between hP.ring.lt_a
  have hρ : 0 < ρ := (hP.ring.pos.trans hP.ring.lt).trans hρ₁
  have ha : 0 < a := hρ.trans hρa
  have hab : a < b₁ := hP.a_le.trans_lt hP.lt
  have hT := hP.tests
  have hFa := hF.mono (hab.trans hr).le
  have hsub := hFa.sub
  have hsubρ : Metric.closedBall (0 : E 2) ρ ⊆ φ.target := hF.closedBall_sub ((hρa.trans hab).trans hr)
  have hp : φ.symm 0 = p := symm_zero hφ
  have hDV : φ.symm '' Metric.closedBall (0 : E 2) ρ ⊆ φ.symm '' Metric.ball 0 a :=
    image_mono (Metric.closedBall_subset_ball hρa)
  have hVW : φ.symm '' Metric.ball (0 : E 2) a ⊆ W := (image_mono (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (hab.trans hbR).le))).trans hRW
  have hrD : φ.symm '' {x : E 2 | r₀ < ‖x‖ ∧ ‖x‖ < r₁} ⊆ φ.symm '' Metric.ball 0 ρ :=
    image_mono fun x hx => mem_ball_zero_iff.2 (hx.2.trans hρ₁)
  have hpr : p ∉ φ.symm '' {x : E 2 | r₀ < ‖x‖ ∧ ‖x‖ < r₁} := fun h1 =>
    (hP.ring_sub hsub h1).2 hφ.center
  have hcirc : ∀ i, ∀ q ∈ (d i).circle, q ∈ (d i).closedDisk := fun i q hq =>
    CoreAssembly.circle_subset _ hq
  have htest : ∀ i j, ∀ q ∈ (d i).closedDisk, q ∈ (d j).closedDisk →
      0 < inner ℝ (secondForm F q ((d i).Y q) ((d i).Y q)) (tau κ φ A Φ q) ∧
        0 < crossTest F q ((d i).Y q) ((d j).Y q) := fun i j q hqi hqj => by
    have h1 := hP.ring_sub hsub (hP.ring.disks i hqi)
    exact tests_read htra hFa hT hP.κ_pos h1.1 h1.2 (Y_ne_zero _ ((d i).image_subset hqi))
      (Y_ne_zero _ ((d j).image_subset hqj)) (hP.ring.near i q hqi) (hP.ring.near j q hqj)
  refine ⟨centreDisk φ hφ.mem ρ hρ hsubρ, ?_⟩
  exact {
    center := ⟨0, Metric.mem_ball_self hρ, hp⟩
    disk_subset := hDV.trans hVW
    list := fixedList_scaled hP.ring.list hP.δ_pos
    list_subset := fun i => (hP.ring.disks i).trans hrD
    center_list := fun i h1 => hpr (hP.ring.disks i h1)
    isOpen_U := hP.ring.isOpen_U
    U_subset := hP.ring.U_subset.trans hrD
    center_U := fun h1 => hpr (hP.ring.U_subset h1)
    smooth_ψ := hP.ring.smooth_ψ
    nonneg_ψ := hP.ring.nonneg_ψ
    center_ψ := hP.ring.zero_ψ p ⟨0, Metric.mem_closedBall_self hP.ring.pos.le, hp⟩
    one_ψ := fun q hq => hP.ring.one_ψ q fun h1 =>
      hq (image_mono (Metric.ball_subset_ball hρ₁.le) h1)
    overlap := hP.ring.overlap
    smooth_h := hP.smooth_h hF hr
    pos_h := fun q hq v hv => hTen_pos hP.δ_pos (fun h1 v hv => hP.short_off hF hr h1 (hsh q hq) hv) hv
    metric := fun q _ => hP.metric hF hr q
    hess := fun i q hq => hP.hess_pos hF hr i hq
    isOpen_V := isOpen_ball_image hsub
    disk_subset_V := hDV
    V_subset := hVW
    normal := isNormalOn_tau htra hFa hT
    ne_zero := fun q hq hqp => tau_ne_zero hFa hT hP.κ_pos hq fun h1 => hqp (by
      rw [← hp, ← h1, φ.left_inv (mem_source hFa hq).1])
    quad := quadZero_tau hFa hT hφ.source hφ.center ha hP.κ_pos hdet
    nonzero := fun q hq => nonzeroOn htra hFa hT q (hDV (image_mono Metric.ball_subset_closedBall hq))
    pairing := fun i q hq => (htest i i q (hcirc i q hq) (hcirc i q hq)).1
    cross := fun i j _ q hq => (htest i j q (hcirc i q hq.1) (hcirc j q hq.2)).2 }

end PlaneData

end SurfaceEmbedding.LocalCore
