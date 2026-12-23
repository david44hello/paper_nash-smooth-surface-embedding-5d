-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LoopConstruction.Plane

@[expose] public section

/-!
# Linear algebra at one point: transversality, the direction of the mean velocity and the crossing test
-/

namespace SurfaceEmbedding.LoopConstruction

open Set Topology Filter
open scoped ContDiff

section Transverse

variable {G0 G1 C m : E 4}

/-- The determinant that is, up to a positive factor, the Hessian of the coordinate `x`. -/
noncomputable def hdet (G0 G1 C : E 4) : ℝ :=
  inner ℝ G1 G1 * inner ℝ G0 C - inner ℝ G0 G1 * inner ℝ G1 C

/-- A combination of `G1` and `C` with vanishing products with `G0` and `G1` has no part in `C`. -/
theorem coeff_eq_zero (hD : hdet G0 G1 C ≠ 0) {s t : ℝ} (h0 : inner ℝ G0 (s • G1 + t • C) = 0)
    (h1 : inner ℝ G1 (s • G1 + t • C) = 0) : t = 0 := by
  simp only [inner_add_right, real_inner_smul_right] at h0 h1
  refine (mul_eq_zero.1 (?_ : t * hdet G0 G1 C = 0)).resolve_right hD
  rw [hdet]
  linear_combination inner ℝ G1 G1 * h0 - inner ℝ G0 G1 * h1

theorem gram2_of_hdet (h1 : G1 ≠ 0) (hD : hdet G0 G1 C ≠ 0) : 0 < gram2 G1 C := by
  refine gram2_pos (LinearIndependent.pair_iff.2 fun s t hst => ?_)
  have ht : t = 0 := coeff_eq_zero hD (by rw [hst, inner_zero_right]) (by rw [hst, inner_zero_right])
  rw [ht, zero_smul, add_zero] at hst
  exact ⟨(smul_eq_zero.1 hst).resolve_right h1, ht⟩

/-- The projection to the plane is injective on the normal vectors. -/
theorem eq_zero_of_perp2 (h1 : G1 ≠ 0) (hD : hdet G0 G1 C ≠ 0) (hm0 : inner ℝ G0 m = 0)
    (hm1 : inner ℝ G1 m = 0) (h : perp2 G1 C m = 0) : m = 0 := by
  have h2 := sub_perp2_mem G1 C m
  rw [h, sub_zero, Submodule.mem_span_pair] at h2
  obtain ⟨s, t, rfl⟩ := h2
  have ht : t = 0 := coeff_eq_zero hD hm0 hm1
  rw [ht, zero_smul, add_zero, real_inner_smul_right] at hm1
  rw [ht, (mul_eq_zero.1 hm1).resolve_right (real_inner_self_pos.2 h1).ne']
  simp

/-- The mean velocity does not point against the projected normal. -/
theorem coor_mem_slitPlane {ν H : E 4} {κ γ : ℝ} (h1 : G1 ≠ 0) (hD : hdet G0 G1 C ≠ 0)
    (hν : ‖ν‖ = 1) (hν0 : inner ℝ G0 ν = 0) (hν1 : inner ℝ G1 ν = 0) (hκ : 0 < κ)
    (hH : H = C + κ • G0 - γ • G1) (hH0 : inner ℝ G0 H = 0) (hH1 : inner ℝ G1 H = 0) (hne : H ≠ 0)
    (hneg : ‖H‖⁻¹ • H ≠ -ν) :
    coor (fr₁ G1 C ν) (fr₂ G1 C ν) (perp2 G1 C G0) ∈ Complex.slitPlane := by
  have hg := gram2_of_hdet h1 hD
  have hν' : ν ≠ 0 := norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero)
  have hm : perp2 G1 C ν ≠ 0 := fun h => hν' (eq_zero_of_perp2 h1 hD hν0 hν1 h)
  have hv := emb_coor (m := ν) hg hm (v := perp2 G1 C G0)
    (mem_span_pair_orthogonal.2 ⟨inner_perp2_left hg.ne', inner_perp2_right hg.ne'⟩)
  by_contra hz
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hz
  set z := coor (fr₁ G1 C ν) (fr₂ G1 C ν) (perp2 G1 C G0)
  rw [emb, hz.2, zero_smul, add_zero, fr₁, smul_smul] at hv
  set μ := (√(inner ℝ (perp2 G1 C ν) (perp2 G1 C ν)))⁻¹
  have hμ : 0 ≤ μ := inv_nonneg.2 (Real.sqrt_nonneg _)
  let t : ℝ := -(κ * (z.re * μ))
  have ht : 0 ≤ t := by
    have := mul_nonneg hκ.le (mul_nonneg (neg_nonneg.2 hz.1) hμ)
    simp only [t]
    linarith
  let P := (Submodule.span ℝ {G1, C})ᗮ.starProjection
  have hP : ∀ w, P w = perp2 G1 C w := starProjection_eq_perp2 hg.ne'
  have hP1 : P G1 = 0 := Submodule.starProjection_orthogonal_apply_eq_zero
    (Submodule.subset_span (by simp))
  have hPC : P C = 0 := Submodule.starProjection_orthogonal_apply_eq_zero
    (Submodule.subset_span (by simp))
  have h2 : H + t • ν = 0 := by
    refine eq_zero_of_perp2 h1 hD ?_ ?_ ?_
    · rw [inner_add_right, real_inner_smul_right, hH0, hν0]; simp
    · rw [inner_add_right, real_inner_smul_right, hH1, hν1]; simp
    · rw [← hP, hH, map_add, map_sub, map_add, map_smul, map_smul, map_smul, hP1, hPC, hP, hP, ← hv]
      simp only [t]
      module
  have h3 : H = -(t • ν) := eq_neg_of_add_eq_zero_left h2
  have h4 : ‖H‖ = t := by rw [h3, norm_neg, norm_smul, hν, mul_one, Real.norm_of_nonneg ht]
  have h5 : t ≠ 0 := by
    rw [← h4]
    exact norm_ne_zero_iff.2 hne
  refine hneg ?_
  rw [h4]
  conv_lhs => rw [h3]
  rw [smul_neg, smul_smul, inv_mul_cancel₀ h5, one_smul]

end Transverse

section Crossing

/-- The crossing test written with the values of the second form on a frame. -/
theorem crossing_formula {A Z B : E 4} (hA : A ≠ 0) (b c : ℝ) :
    inner ℝ A ((b * b) • B + (b * c + c * b) • Z + (c * c) • A) -
      ‖b • Z + c • A - inner ℝ (b • Z + c • A) (‖A‖⁻¹ • A) • (‖A‖⁻¹ • A)‖ ^ 2 =
      (‖A‖⁻¹ * inner ℝ Z A * b + ‖A‖ * c) ^ 2 + (inner ℝ B A - ‖Z‖ ^ 2) * b ^ 2 := by
  have hS : ‖A‖ ≠ 0 := norm_ne_zero_iff.2 hA
  have h1 : inner ℝ A A = ‖A‖ ^ 2 := real_inner_self_eq_norm_sq A
  have h2 : inner ℝ Z Z = ‖Z‖ ^ 2 := real_inner_self_eq_norm_sq Z
  rw [← real_inner_self_eq_norm_sq (b • Z + c • A - _)]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h1, h2, real_inner_comm Z A, real_inner_comm B A]
  field_simp
  ring

end Crossing

end SurfaceEmbedding.LoopConstruction
