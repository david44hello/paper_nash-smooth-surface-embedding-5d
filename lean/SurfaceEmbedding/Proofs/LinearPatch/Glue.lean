-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.TensorBasics

@[expose] public section

/-!
# Changes of a map inside a coordinate ball
-/

namespace SurfaceEmbedding.LinearPatch

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]
  {φ : OpenPartialHomeomorph M (E 2)} {n : ℕ}

/-- A map that is changed only in a closed coordinate ball, by a smooth map in the coordinates, is
smooth. -/
theorem exists_glue [T2Space M] {F : M → E n} (hF : Smooth F)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {ρ : ℝ} (hsub : Metric.closedBall 0 ρ ⊆ φ.target)
    {g : E 2 → E n} (hg : ContDiffOn ℝ ∞ g φ.target)
    (h0 : ∀ x ∈ φ.target, ρ ≤ ‖x‖ → g x = F (φ.symm x)) :
    ∃ F' : M → E n, Smooth F' ∧ (∀ x ∈ φ.target, F' (φ.symm x) = g x) ∧
      ∀ q ∉ φ.symm '' Metric.closedBall 0 ρ, F' q = F q := by
  classical
  have hK : IsClosed (φ.symm '' Metric.closedBall 0 ρ) :=
    ((isCompact_closedBall (0 : E 2) ρ).image_of_continuousOn
      (φ.continuousOn_symm.mono hsub)).isClosed
  have hoff : ∀ q ∉ φ.symm '' Metric.closedBall 0 ρ,
      (if q ∈ φ.source then g (φ q) else F q) = F q := fun q hq => by
    split_ifs with hs
    · rw [h0 _ (φ.map_source hs), φ.left_inv hs]
      by_contra hlt
      exact hq ⟨φ q, mem_closedBall_zero_iff.2 (not_le.1 hlt).le, φ.left_inv hs⟩
    · rfl
  refine ⟨fun q => if q ∈ φ.source then g (φ q) else F q, fun q => ?_, fun x hx => ?_, hoff⟩
  · by_cases hs : q ∈ φ.source
    · have h1 : ContMDiffAt (𝓡 2) (𝓡 n) ∞ (g ∘ φ) q :=
        ContMDiffAt.comp q (hg.contDiffAt (φ.open_target.mem_nhds (φ.map_source hs))).contMDiffAt
          (contMDiffAt_of_mem_maximalAtlas hφ hs)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [φ.open_source.mem_nhds hs] with p hp using ite_eq_left hp
    · refine (hF q).congr_of_eventuallyEq ?_
      have h1 : q ∉ φ.symm '' Metric.closedBall 0 ρ := by
        rintro ⟨x, hx, rfl⟩
        exact hs (φ.map_target (hsub hx))
      filter_upwards [hK.isOpen_compl.mem_nhds h1] with p hp using hoff p hp
  · exact (ite_eq_left (φ.map_target hx)).trans (congrArg g (φ.right_inv hx))

/-- The induced metric in a chart is the square of the derivative. -/
lemma tenForm_gam {F : M → E n} (hF : Smooth F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    {x : E 2} (hx : x ∈ φ.target) (v : E 2) :
    tenForm (gam F) φ x v v = ‖fderiv ℝ (F ∘ φ.symm) x v‖ ^ 2 := by
  rw [tenForm_apply, gam_apply, ← fderiv_read hF hφ hx, real_inner_self_eq_norm_sq]

/-- Strict shortness at a point of a chart, read in the chart. -/
lemma short_iff_read [IsManifold (𝓡 2) ∞ M] {F : M → E n} (hF : Smooth F) (g : Met M)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target) :
    (∀ v : TangentSpace (𝓡 2) (φ.symm x), v ≠ 0 → gam F (φ.symm x) v v < g.inner (φ.symm x) v v) ↔
      ∀ v : E 2, v ≠ 0 →
        ‖fderiv ℝ (F ∘ φ.symm) x v‖ ^ 2 < tenForm (fun p => g.inner p : Ten M) φ x v v := by
  refine ⟨fun h v hv => ?_, fun h v hv => ?_⟩
  · rw [← tenForm_gam hF hφ hx]
    exact h _ (mfderiv_symm_ne_zero hφ hx hv)
  · obtain ⟨a, b, ha, -, hab⟩ := ten_eq_tenForm hφ hx v v
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hv (ha.trans (map_zero _))
    have h1 := h a ha0
    rw [← tenForm_gam hF hφ hx, tenForm_apply, tenForm_apply, ← ha] at h1
    exact h1

end SurfaceEmbedding.LinearPatch
