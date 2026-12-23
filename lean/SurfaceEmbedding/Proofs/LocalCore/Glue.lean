-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Core
public import SurfaceEmbedding.Proofs.CoreAssembly.Combine

@[expose] public section

/-!
# The change of the map inside the linear patch

The map is equal to a contracted linear isometry on a coordinate ball. It is replaced by a map of the plane
that agrees with the linear one outside a smaller ball.
-/

namespace SurfaceEmbedding.LocalCore

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

section Plane

lemma incl_apply (v : E 2) : incl v = WithLp.toLp 2 ![v 0, v 1, 0, 0] := rfl

/-- The inclusion of the plane as a linear map. -/
noncomputable def inclL : E 2 →L[ℝ] E 4 := LinearMap.toContinuousLinearMap
  { toFun := incl
    map_add' := fun v w => by ext i; fin_cases i <;> simp [incl]
    map_smul' := fun c v => by ext i; fin_cases i <;> simp [incl] }

lemma inclL_apply (v : E 2) : inclL v = incl v := rfl

/-- The projection to the first two coordinates as a linear map. -/
noncomputable def firstL : E 4 →L[ℝ] E 2 := LinearMap.toContinuousLinearMap
  { toFun := firstTwo
    map_add' := fun v w => by ext i; fin_cases i <;> simp [firstTwo]
    map_smul' := fun c v => by ext i; fin_cases i <;> simp [firstTwo] }

lemma firstL_apply (y : E 4) : firstL y = firstTwo y := rfl

lemma firstTwo_incl (v : E 2) : firstTwo (incl v) = v := by
  ext i; fin_cases i <;> simp [firstTwo, incl]

lemma norm_incl (v : E 2) : ‖incl v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [incl, Fin.sum_univ_four, Fin.sum_univ_two]

/-- The projection of `ℝ⁴` to the plane in the frame `A`. -/
noncomputable def frameProj (A : E 4 ≃ₗᵢ[ℝ] E 4) : E 4 →L[ℝ] E 2 :=
  firstL.comp (A.symm.toContinuousLinearEquiv : E 4 →L[ℝ] E 4)

lemma frameProj_apply (A : E 4 ≃ₗᵢ[ℝ] E 4) (y : E 4) : frameProj A (A y) = firstTwo y := by
  change firstTwo (A.symm (A y)) = _
  rw [A.symm_apply_apply]

/-- A map of the plane, moved by a linear isometry and a translation. -/
noncomputable def moved (y : E 4) (A : E 4 ≃ₗᵢ[ℝ] E 4) (Φ : E 2 → E 4) (x : E 2) : E 4 := y + A (Φ x)

lemma contDiff_moved {y : E 4} {A : E 4 ≃ₗᵢ[ℝ] E 4} {Φ : E 2 → E 4} (h : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (moved y A Φ) :=
  contDiff_const.add ((A.toContinuousLinearEquiv : E 4 →L[ℝ] E 4).contDiff.comp h)

lemma fderiv_moved {y : E 4} {A : E 4 ≃ₗᵢ[ℝ] E 4} {Φ : E 2 → E 4} {x : E 2}
    (h : DifferentiableAt ℝ Φ x) (v : E 2) :
    fderiv ℝ (moved y A Φ) x v = A (fderiv ℝ Φ x v) := by
  have h1 : HasFDerivAt (moved y A Φ)
      ((A.toContinuousLinearEquiv : E 4 →L[ℝ] E 4).comp (fderiv ℝ Φ x)) x :=
    ((A.toContinuousLinearEquiv : E 4 →L[ℝ] E 4).hasFDerivAt.comp x h.hasFDerivAt).const_add y
  rw [h1.fderiv]
  rfl

lemma inducedMat_moved {y : E 4} {A : E 4 ≃ₗᵢ[ℝ] E 4} {Φ : E 2 → E 4} {x : E 2}
    (h : DifferentiableAt ℝ Φ x) : inducedMat (moved y A Φ) x = inducedMat Φ x := by
  ext i j
  rw [inducedMat_apply, inducedMat_apply, pdv, pdv, fderiv_moved h, fderiv_moved h,
    A.inner_map_map]
  rfl

end Plane

section Glue

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]
  {φ : OpenPartialHomeomorph M (E 2)}

omit [ChartedSpace (E 2) M] in
/-- A point of a coordinate set, given by its coordinates. -/
lemma mem_image_iff {S : Set (E 2)} {x : E 2} {T : Set (E 2)} (hT : T ⊆ φ.target) (hx : x ∈ φ.target)
    (hS : S ⊆ T) : φ.symm x ∈ φ.symm '' S ↔ x ∈ S := by
  refine ⟨?_, fun h => mem_image_of_mem _ h⟩
  rintro ⟨z, hz, hzx⟩
  rwa [← φ.symm.injOn (hT (hS hz)) hx hzx]

omit [ChartedSpace (E 2) M] in
lemma isCompact_ball_image {ρ : ℝ} (hsub : Metric.closedBall 0 ρ ⊆ φ.target) :
    IsCompact (φ.symm '' Metric.closedBall (0 : E 2) ρ) :=
  (isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hsub)

omit [ChartedSpace (E 2) M] in
lemma isOpen_ball_image {ρ : ℝ} (hsub : Metric.ball 0 ρ ⊆ φ.target) :
    IsOpen (φ.symm '' Metric.ball (0 : E 2) ρ) :=
  φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball hsub

open Classical in
/-- A map that is replaced inside a coordinate ball by a smooth map in the coordinates. -/
theorem exists_glue [T2Space M] {F : M → E 4} (hF : Smooth F)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {b r : ℝ} (hbr : b < r)
    (hsub : Metric.closedBall 0 r ⊆ φ.target) {G : E 2 → E 4} (hG : ContDiff ℝ ∞ G)
    (h0 : ∀ x ∈ Metric.ball (0 : E 2) r, b ≤ ‖x‖ → G x = F (φ.symm x)) :
    ∃ F' : M → E 4, Smooth F' ∧ (∀ x ∈ Metric.ball (0 : E 2) r, F' (φ.symm x) = G x) ∧
      ∀ q ∉ φ.symm '' Metric.closedBall 0 b, F' q = F q := by
  have hball : Metric.ball (0 : E 2) r ⊆ φ.target := Metric.ball_subset_closedBall.trans hsub
  have hcb : Metric.closedBall (0 : E 2) b ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball hbr
  have hB := isOpen_ball_image hball
  have hK := (isCompact_ball_image (hcb.trans hball)).isClosed
  have hoff : ∀ q ∉ φ.symm '' Metric.closedBall 0 b,
      (if q ∈ φ.symm '' Metric.ball 0 r then G (φ q) else F q) = F q := fun q hq => by
    split_ifs with hs
    · obtain ⟨x, hx, rfl⟩ := hs
      rw [φ.right_inv (hball hx)]
      refine h0 x hx ?_
      by_contra hlt
      exact hq ⟨x, mem_closedBall_zero_iff.2 (not_le.1 hlt).le, rfl⟩
    · rfl
  refine ⟨fun q => if q ∈ φ.symm '' Metric.ball 0 r then G (φ q) else F q, fun q => ?_,
    fun x hx => ?_, hoff⟩
  · by_cases hs : q ∈ φ.symm '' Metric.ball 0 r
    · have hq : q ∈ φ.source := by
        obtain ⟨x, hx, rfl⟩ := hs
        exact φ.map_target (hball hx)
      have h1 : ContMDiffAt (𝓡 2) (𝓡 4) ∞ (G ∘ φ) q :=
        ContMDiffAt.comp q hG.contDiffAt.contMDiffAt (contMDiffAt_of_mem_maximalAtlas hφ hq)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hB.mem_nhds hs] with p hp using ite_eq_left hp
    · refine (hF q).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hs (image_mono hcb h)] with p hp using hoff p hp
  · exact (ite_eq_left (mem_image_of_mem _ hx)).trans (congrArg G (φ.right_inv (hball hx)))

end Glue

section Change

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]
  {φ : OpenPartialHomeomorph M (E 2)} {F F' : M → E 4} {y : E 4} {A : E 4 ≃ₗᵢ[ℝ] E 4}
  {Φ : E 2 → E 4} {r : ℝ}

/-- The map `F` has the expression `y + A Φ` on the coordinate ball of radius `r`. -/
structure Reads (φ : OpenPartialHomeomorph M (E 2)) (F : M → E 4) (y : E 4) (A : E 4 ≃ₗᵢ[ℝ] E 4)
    (Φ : E 2 → E 4) (r : ℝ) : Prop where
  mem : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M
  smooth : Smooth F
  plane : ContDiff ℝ ∞ Φ
  sub : Metric.ball (0 : E 2) r ⊆ φ.target
  eq : ∀ x ∈ Metric.ball (0 : E 2) r, F (φ.symm x) = y + A (Φ x)

namespace Reads

lemma mono (h : Reads φ F y A Φ r) {r' : ℝ} (hr : r' ≤ r) : Reads φ F y A Φ r' where
  mem := h.mem
  smooth := h.smooth
  plane := h.plane
  sub := (Metric.ball_subset_ball hr).trans h.sub
  eq x hx := h.eq x (Metric.ball_subset_ball hr hx)

lemma closedBall_sub (h : Reads φ F y A Φ r) {t : ℝ} (ht : t < r) :
    Metric.closedBall (0 : E 2) t ⊆ φ.target := (Metric.closedBall_subset_ball ht).trans h.sub

lemma eventuallyEq (h : Reads φ F y A Φ r) {x : E 2} (hx : x ∈ Metric.ball (0 : E 2) r) :
    F ∘ φ.symm =ᶠ[𝓝 x] moved y A Φ := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz using h.eq z hz

lemma differentiableAt (h : Reads φ F y A Φ r) (x : E 2) : DifferentiableAt ℝ Φ x :=
  h.plane.contDiffAt.differentiableAt (by simp)

lemma fderiv_eq (h : Reads φ F y A Φ r) {x : E 2} (hx : x ∈ Metric.ball (0 : E 2) r) (v : E 2) :
    fderiv ℝ (F ∘ φ.symm) x v = A (fderiv ℝ Φ x v) := by
  rw [(h.eventuallyEq hx).fderiv_eq, fderiv_moved (h.differentiableAt x)]

/-- The induced metric in the chart. -/
lemma tenMat_eq [IsManifold (𝓡 2) ∞ M] (h : Reads φ F y A Φ r) {x : E 2}
    (hx : x ∈ Metric.ball (0 : E 2) r) : tenMat (gam F) φ x = inducedMat Φ x := by
  rw [← inducedMat_moved (y := y) (A := A) (h.differentiableAt x),
    ← inducedMat_congr (h.eventuallyEq hx)]
  ext i j
  exact tenMat_gam h.smooth h.mem (h.sub hx) i j

/-- The positivity of the projected derivative. -/
lemma pos (h : Reads φ F y A Φ r)
    (hΦ : ∀ x v : E 2, v ≠ 0 → 0 < inner ℝ v (firstTwo (fderiv ℝ Φ x v))) :
    ∀ x ∈ Metric.ball (0 : E 2) r, ∀ v : E 2, v ≠ 0 →
      0 < inner ℝ v (frameProj A (fderiv ℝ (F ∘ φ.symm) x v)) := by
  intro x hx v hv
  rw [h.fderiv_eq hx, frameProj_apply]
  exact hΦ x v hv

end Reads

lemma contDiff_scaled (σ : ℝ) : ContDiff ℝ ∞ fun x : E 2 => incl (σ • x) := by
  have h : (fun x : E 2 => incl (σ • x)) = fun x => inclL (σ • x) := rfl
  rw [h]
  fun_prop

lemma fderiv_scaled (σ : ℝ) (x v : E 2) :
    fderiv ℝ (fun x : E 2 => incl (σ • x)) x v = incl (σ • v) := by
  have h : (fun x : E 2 => incl (σ • x)) = (inclL.comp (σ • ContinuousLinearMap.id ℝ (E 2))) := rfl
  rw [h, ContinuousLinearMap.fderiv]
  rfl

lemma scaled_pos {σ : ℝ} (hσ : 0 < σ) (x v : E 2) (hv : v ≠ 0) :
    0 < inner ℝ v (firstTwo (fderiv ℝ (fun x : E 2 => incl (σ • x)) x v)) := by
  rw [fderiv_scaled, firstTwo_incl, real_inner_smul_right]
  exact mul_pos hσ (real_inner_self_pos.2 hv)

/-- The replaced map. It is close to the old one if the radius `b` is small. -/
theorem exists_change [T2Space M] {σ b : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    (hF : Reads φ F y A (fun x => incl (σ • x)) r) (hsub : Metric.closedBall 0 r ⊆ φ.target)
    (hb : 0 < b) (hbr : b < r) (hΦ : ContDiff ℝ ∞ Φ) (hout : ∀ x, b ≤ ‖x‖ → Φ x = incl (σ • x))
    (hle : ∀ x, ‖Φ x‖ ≤ 2 * ‖x‖) :
    ∃ F' : M → E 4, Reads φ F' y A Φ r ∧ (∀ q ∉ φ.symm '' Metric.closedBall 0 b, F' q = F q) ∧
      ∀ q, dist (F' q) (F q) ≤ 3 * b := by
  have hball : Metric.ball (0 : E 2) r ⊆ φ.target := Metric.ball_subset_closedBall.trans hsub
  obtain ⟨F', h1, h2, h3⟩ := exists_glue hF.smooth hF.mem hbr hsub (contDiff_moved (y := y) (A := A) hΦ)
    fun x hx hbx => by rw [hF.eq x hx, moved, hout x hbx]
  refine ⟨F', ⟨hF.mem, h1, hΦ, hball, h2⟩, h3, fun q => ?_⟩
  by_cases hq : q ∈ φ.symm '' Metric.closedBall 0 b
  · obtain ⟨x, hx, rfl⟩ := hq
    have hxr := Metric.closedBall_subset_ball hbr hx
    have hxb := mem_closedBall_zero_iff.1 hx
    rw [h2 x hxr, hF.eq x hxr, moved, dist_add_left, A.dist_map, dist_eq_norm]
    have h4 : ‖incl (σ • x)‖ ≤ ‖x‖ := by
      rw [norm_incl, norm_smul, Real.norm_of_nonneg hσ.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hσ1.le
    linarith [norm_sub_le (Φ x) (incl (σ • x)), hle x]
  · rw [h3 q hq, dist_self]
    positivity

end Change

end SurfaceEmbedding.LocalCore
