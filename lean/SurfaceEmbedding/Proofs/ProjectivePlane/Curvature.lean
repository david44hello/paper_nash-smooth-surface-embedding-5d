-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.GaussFormula

@[expose] public section

/-!
# Curvature of a surface in a sphere of `ℝ³`

The curvature in coordinates depends only on the germ of the metric. The metric induced by an
immersion of an open part of the plane into a sphere of `ℝ³` has positive curvature.
-/

namespace SurfaceEmbedding.ProjPlane

open Set Topology Filter
open scoped ContDiff

theorem pd_congr {i : Fin 2} {f f' : E 2 → ℝ} {x : E 2} (h : f =ᶠ[𝓝 x] f') :
    pd i f x = pd i f' x := by
  unfold pd
  rw [h.fderiv_eq]

theorem christoffel_congr {G G' : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {x : E 2} (h : G =ᶠ[𝓝 x] G')
    (k i j : Fin 2) : christoffel G k i j x = christoffel G' k i j x := by
  have h1 : ∀ a b, (fun y => G y a b) =ᶠ[𝓝 x] fun y => G' y a b := fun a b =>
    h.mono fun y hy => by simp only [hy]
  unfold christoffel
  simp only [h.eq_of_nhds, pd_congr (h1 _ _)]

theorem curvLocal_congr {G G' : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {x : E 2} (h : G =ᶠ[𝓝 x] G') :
    curvLocal G x = curvLocal G' x := by
  have h1 : ∀ k i j, christoffel G k i j =ᶠ[𝓝 x] christoffel G' k i j := fun k i j =>
    h.eventuallyEq_nhds.mono fun y hy => christoffel_congr hy k i j
  unfold curvLocal
  simp only [h.eq_of_nhds, pd_congr (h1 _ _ _), (h1 _ _ _).eq_of_nhds]

/-- The Gram determinant of an injective linear map is positive. -/
theorem gram_pos {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {A : E 2 →L[ℝ] F}
    (hA : Function.Injective A) :
    0 < inner ℝ (A (e 0)) (A (e 0)) * inner ℝ (A (e 1)) (A (e 1)) -
      inner ℝ (A (e 0)) (A (e 1)) * inner ℝ (A (e 1)) (A (e 0)) := by
  have h0 : A (e 0) ≠ 0 := fun h => by
    have h1 := congrFun (congrArg WithLp.ofLp (hA (h.trans (map_zero A).symm))) 0
    simp [e] at h1
  have h2 : 0 < inner ℝ (A (e 0)) (A (e 0)) := real_inner_self_pos.2 h0
  set s := inner ℝ (A (e 0)) (A (e 0)) with hs
  set t := inner ℝ (A (e 0)) (A (e 1)) with ht
  have h3 : s • A (e 1) - t • A (e 0) ≠ 0 := fun h => by
    rw [← map_smul, ← map_smul, ← map_sub] at h
    have h1 := congrFun (congrArg WithLp.ofLp (hA (h.trans (map_zero A).symm))) 1
    simp [e] at h1
    exact h2.ne' h1
  have h4 := real_inner_self_pos.2 h3
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (A (e 0)) (A (e 1)), ← hs, ← ht] at h4 ⊢
  have h5 : 0 < s * (s * inner ℝ (A (e 1)) (A (e 1)) - t * t) := by linarith
  exact (mul_pos_iff_of_pos_left h2).1 h5

section Sphere

variable {G : E 2 → E 3} {U : Set (E 2)} {r : ℝ}

theorem differentiableAt_pdv (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) {x : E 2} (hx : x ∈ U)
    (i : Fin 2) : DifferentiableAt ℝ (pdv i G) x := by
  have h : ContDiffAt ℝ ∞ G x := hG.contDiffAt (hU.mem_nhds hx)
  exact ((h.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
    (differentiableAt_const _)

/-- The position is orthogonal to the first derivatives. -/
theorem inner_pdv_eq_zero (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hr : ∀ x ∈ U, inner ℝ (G x) (G x) = r) {x : E 2} (hx : x ∈ U) (i : Fin 2) :
    inner ℝ (G x) (pdv i G x) = 0 := by
  have hd : DifferentiableAt ℝ G x :=
    (hG.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have h1 : (fun y => inner ℝ (G y) (G y)) =ᶠ[𝓝 x] fun _ => r :=
    eventually_of_mem (hU.mem_nhds hx) hr
  have h2 := congrArg (fun L : E 2 →L[ℝ] ℝ => L (e i)) h1.fderiv_eq
  simp only [fderiv_inner_apply ℝ hd hd, fderiv_const_apply, zero_apply] at h2
  rw [real_inner_comm (G x)] at h2
  unfold pdv
  linarith

/-- The radial part of the second derivatives. -/
theorem inner_hess (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hr : ∀ x ∈ U, inner ℝ (G x) (G x) = r) {x : E 2} (hx : x ∈ U) (i j : Fin 2) :
    inner ℝ (G x) (fderiv ℝ (fderiv ℝ G) x (e i) (e j)) = -inner ℝ (pdv i G x) (pdv j G x) := by
  have hc : ContDiffAt ℝ ∞ G x := hG.contDiffAt (hU.mem_nhds hx)
  have hd : DifferentiableAt ℝ G x := hc.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h1 : (fun y => inner ℝ (G y) (pdv j G y)) =ᶠ[𝓝 x] fun _ => 0 :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy => inner_pdv_eq_zero hU hG hr hy j
  have h2 := congrArg (fun L : E 2 →L[ℝ] ℝ => L (e i)) h1.fderiv_eq
  have h3 : fderiv ℝ (pdv j G) x (e i) = fderiv ℝ (fderiv ℝ G) x (e i) (e j) := by
    unfold pdv
    rw [fderiv_clm_apply hd2 (differentiableAt_const _)]
    simp
  simp only [fderiv_inner_apply ℝ hd (differentiableAt_pdv hU hG hx j), h3, fderiv_const_apply,
    zero_apply] at h2
  change _ = -inner ℝ (fderiv ℝ G x (e i)) (pdv j G x)
  linarith

/-- The normal line is spanned by the position. -/
theorem normal_eq_span (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (himm : ∀ x ∈ U, Function.Injective (fderiv ℝ G x)) (hr : ∀ x ∈ U, inner ℝ (G x) (G x) = r)
    (h0 : 0 < r) {x : E 2} (hx : x ∈ U) :
    (LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ = Submodule.span ℝ {G x} := by
  have hGx : G x ≠ 0 := fun h => by
    have h1 := hr x hx
    rw [h, inner_zero_left] at h1
    exact h0.ne h1
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    have h1 : v = v 0 • e 0 + v 1 • e 1 := by
      ext k
      fin_cases k <;> simp [e]
    have h2 := fun i => inner_pdv_eq_zero hU hG hr hx i
    unfold pdv at h2
    rw [ContinuousLinearMap.coe_coe, h1, map_add, map_smul, map_smul, real_inner_comm,
      inner_add_right, inner_smul_right, inner_smul_right, h2, h2]
    simp
  · have h1 := Submodule.finrank_add_finrank_orthogonal
      (LinearMap.range (fderiv ℝ G x).toLinearMap)
    rw [LinearMap.finrank_range_of_inj (himm x hx)] at h1
    simp only [finrank_euclideanSpace, Fintype.card_fin] at h1
    rw [finrank_span_singleton hGx]
    omega

theorem normalHess_eq (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (himm : ∀ x ∈ U, Function.Injective (fderiv ℝ G x)) (hr : ∀ x ∈ U, inner ℝ (G x) (G x) = r)
    (h0 : 0 < r) {x : E 2} (hx : x ∈ U) (i j : Fin 2) :
    normalHess G i j x = (-inner ℝ (pdv i G x) (pdv j G x) / r) • G x := by
  unfold normalHess
  simp only [normal_eq_span hU hG himm hr h0 hx, Submodule.starProjection_singleton,
    inner_hess hU hG hr hx, ← real_inner_self_eq_norm_sq, hr x hx]
  rfl

/-- A surface in a sphere of `ℝ³` has positive curvature. -/
theorem curvLocal_sphere_pos (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (himm : ∀ x ∈ U, Function.Injective (fderiv ℝ G x)) (hr : ∀ x ∈ U, inner ℝ (G x) (G x) = r)
    (h0 : 0 < r) {x : E 2} (hx : x ∈ U) : 0 < curvLocal (inducedMat G) x := by
  have h1 := gauss_formula hU hG himm hx
  have h2 : 0 < (inducedMat G x).det := by
    rw [Matrix.det_fin_two]
    exact gram_pos (himm x hx)
  have h3 : curvLocal (inducedMat G) x * (inducedMat G x).det = (inducedMat G x).det / r := by
    rw [h1, ← real_inner_self_eq_norm_sq, Matrix.det_fin_two]
    simp only [normalHess_eq hU hG himm hr h0 hx, real_inner_smul_left, real_inner_smul_right,
      hr x hx, inducedMat, Matrix.of_apply, real_inner_comm (pdv 0 G x) (pdv 1 G x)]
    field_simp
  exact pos_of_mul_pos_left (h3 ▸ div_pos h2 h0) h2.le

end Sphere

end SurfaceEmbedding.ProjPlane
