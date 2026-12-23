-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Core
public import SurfaceEmbedding.Proofs.CoreAssembly.Combine

@[expose] public section

/-!
# Normal coordinates at a centre

A normal chart may be shrunk. The Gauss lemma `G(x) x = x` implies that the first derivatives of the metric
matrix vanish at the centre.
-/

namespace SurfaceEmbedding.LocalCore

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

section Matrix

variable {R : ℝ} {G : E 2 → Matrix (Fin 2) (Fin 2) ℝ}

lemma isNormalMat_mono (h : IsNormalMat R G) {R' : ℝ} (hR : R' ≤ R) : IsNormalMat R' G where
  smooth i j := (h.smooth i j).mono (Metric.ball_subset_ball hR)
  posDef x hx := h.posDef x (Metric.ball_subset_ball hR hx)
  center := h.center
  radial x hx := h.radial x (Metric.ball_subset_ball hR hx)

/-- The Gauss lemma along a ray, divided by the parameter. -/
lemma eventually_radial (hR : 0 < R) (h : IsNormalMat R G) (v : E 2) (i : Fin 2) :
    (fun t : ℝ => ∑ j, G (t • v) i j * v j) =ᶠ[𝓝 0] fun _ => v i := by
  have h1 : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 (0 : E 2)) := by
    have h2 : Continuous fun t : ℝ => t • v := by fun_prop
    simpa using h2.tendsto 0
  filter_upwards [h1.eventually (Metric.ball_mem_nhds (0 : E 2) hR)] with t ht
  rcases eq_or_ne t 0 with rfl | h0
  · simp only [zero_smul, h.center]
    simp [Matrix.one_apply]
  · have h2 := h.radial _ ht i
    simp only [PiLp.smul_apply, smul_eq_mul] at h2
    have h3 : t * ∑ j, G (t • v) i j * v j = t * v i := by
      rw [← h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    exact mul_left_cancel₀ h0 h3

lemma differentiableAt_entry (hR : 0 < R) (h : IsNormalMat R G) (i j : Fin 2) :
    DifferentiableAt ℝ (fun x => G x i j) 0 :=
  ((h.smooth i j).contDiffAt (Metric.ball_mem_nhds 0 hR)).differentiableAt (by simp)

/-- The derivative of the Gauss lemma at the centre. -/
lemma sum_fderiv_eq_zero (hR : 0 < R) (h : IsNormalMat R G) (v : E 2) (i : Fin 2) :
    ∑ j, fderiv ℝ (fun x => G x i j) 0 v * v j = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h2 : ∀ j, HasDerivAt (fun t : ℝ => G (t • v) i j * v j)
      (fderiv ℝ (fun x => G x i j) 0 v * v j) 0 := fun j => by
    have h3 : HasFDerivAt (fun x => G x i j) (fderiv ℝ (fun x => G x i j) 0) ((0 : ℝ) • v) := by
      rw [zero_smul]
      exact (differentiableAt_entry hR h i j).hasFDerivAt
    exact (h3.comp_hasDerivAt (0 : ℝ) h1).mul_const (v j)
  have h4 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h2 j
  exact h4.unique ((hasDerivAt_const (0 : ℝ) (v i)).congr_of_eventuallyEq (eventually_radial hR h v i))

/-- The first derivatives of the matrix vanish at the centre of normal coordinates. -/
theorem fderiv_center (hR : 0 < R) (h : IsNormalMat R G) (i j : Fin 2) :
    fderiv ℝ (fun x => G x i j) 0 = 0 := by
  have hs : ∀ a b, fderiv ℝ (fun x => G x a b) 0 = fderiv ℝ (fun x => G x b a) 0 := fun a b => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E 2) hR] with x hx
    have h1 := (h.posDef x hx).isHermitian.apply b a
    simpa using h1
  have hv := sum_fderiv_eq_zero hR h
  have h0 : ∀ a, fderiv ℝ (fun x => G x a 0) 0 (e 0) = 0 := fun a => by
    simpa [e, Fin.sum_univ_two] using hv (e 0) a
  have h1 : ∀ a, fderiv ℝ (fun x => G x a 1) 0 (e 1) = 0 := fun a => by
    simpa [e, Fin.sum_univ_two] using hv (e 1) a
  have h2 : ∀ a, fderiv ℝ (fun x => G x a 0) 0 (e 1) + fderiv ℝ (fun x => G x a 1) 0 (e 0) = 0 := by
    intro a
    have h3 := hv (e 0 + e 1) a
    simp only [Fin.sum_univ_two, map_add, h0, h1] at h3
    simpa [e] using h3
  have h3 : ∀ a b c, fderiv ℝ (fun x => G x a b) 0 (e c) = 0 := by
    have k1 : fderiv ℝ (fun x => G x 0 1) 0 (e 0) = 0 := by rw [hs 0 1]; exact h0 1
    have k2 : fderiv ℝ (fun x => G x 1 0) 0 (e 1) = 0 := by rw [hs 1 0]; exact h1 0
    have k3 : fderiv ℝ (fun x => G x 0 0) 0 (e 1) = 0 := by
      have := h2 0
      rwa [k1, add_zero] at this
    have k4 : fderiv ℝ (fun x => G x 1 1) 0 (e 0) = 0 := by
      have := h2 1
      rwa [k2, zero_add] at this
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c
    · exact h0 0
    · exact k3
    · exact k1
    · exact h1 0
    · exact h0 1
    · exact k2
    · exact k4
    · exact h1 1
  ext v
  conv_lhs => rw [eq_e_add_e v]
  simp [h3]

end Matrix

section Chart

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {g : Met M} {φ : OpenPartialHomeomorph M (E 2)} {p : M} {R : ℝ}

lemma isNormalChart_mono (h : IsNormalChart g φ p R) {R' : ℝ} (h0 : 0 < R') (hR : R' ≤ R) :
    IsNormalChart g φ p R' where
  mem := h.mem
  source := h.source
  center := h.center
  pos := h0
  closedBall_subset := (Metric.closedBall_subset_closedBall hR).trans h.closedBall_subset
  mat := isNormalMat_mono h.mat hR

lemma symm_zero (h : IsNormalChart g φ p R) : φ.symm 0 = p := by
  rw [← h.center, φ.left_inv h.source]

/-- A normal chart with a closed ball inside a given open set. -/
lemma exists_shrink (h : IsNormalChart g φ p R) {W : Set M} (hW : IsOpen W) (hp : p ∈ W) :
    ∃ R' > 0, IsNormalChart g φ p R' ∧ φ.symm '' Metric.closedBall 0 R' ⊆ W := by
  have h0 : (0 : E 2) ∈ φ.target := h.closedBall_subset (Metric.mem_closedBall_self h.pos.le)
  have h1 : φ.symm ⁻¹' W ∈ 𝓝 (0 : E 2) := (φ.continuousAt_symm h0).preimage_mem_nhds
    (hW.mem_nhds (by rwa [symm_zero h]))
  obtain ⟨t, ht, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  refine ⟨min t R, lt_min ht h.pos, isNormalChart_mono h (lt_min ht h.pos) (min_le_right _ _), ?_⟩
  exact image_subset_iff.2 ((Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hsub)

/-- The curvature at the centre in the normal chart. -/
lemma curvLocal_center (hcur : CurvatureInvariance.{u}) (h : IsNormalChart g φ p R) :
    curvLocal (metMat g φ) 0 = gaussK g p := by
  rw [hcur M g φ h.mem p h.source, h.center]

end Chart

end SurfaceEmbedding.LocalCore
