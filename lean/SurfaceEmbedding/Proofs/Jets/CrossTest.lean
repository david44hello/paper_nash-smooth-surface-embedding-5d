-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Tensors

@[expose] public section

/-!
# The crossing test for a large multiple of one normal direction
-/

namespace SurfaceEmbedding.Jets

open Set Topology Filter
open scoped ContDiff

/-- The crossing test for three vectors. -/
noncomputable def cross3 (a b z : E 4) : ℝ :=
  inner ℝ a b - ‖z - inner ℝ z (‖a‖⁻¹ • a) • (‖a‖⁻¹ • a)‖ ^ 2

theorem crossTest_eq {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] (F : M → E 4) (p : M)
    (v w : E 2) : crossTest F p v w =
      cross3 (secondForm F p v v) (secondForm F p w w) (secondForm F p v w) := rfl

theorem tendsto_cross3 {τ : Type*} {l : Filter τ} {f g h : τ → E 4} {a b z : E 4} (ha : a ≠ 0)
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hh : Tendsto h l (𝓝 z)) :
    Tendsto (fun s => cross3 (f s) (g s) (h s)) l (𝓝 (cross3 a b z)) := by
  have h1 : Tendsto (fun s => ‖f s‖⁻¹ • f s) l (𝓝 (‖a‖⁻¹ • a)) :=
    (hf.norm.inv₀ (norm_ne_zero_iff.2 ha)).smul hf
  exact (hf.inner hg).sub (((hh.sub ((hh.inner h1).smul h1)).norm).pow 2)

theorem cross3_smul {c : ℝ} (hc : 0 < c) (a b z : E 4) :
    cross3 (c • a) (c • b) (c • z) = c ^ 2 * cross3 a b z := by
  have h1 : ‖c • a‖⁻¹ • (c • a) = ‖a‖⁻¹ • a := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv]
    congr 1
    field_simp
  rw [cross3, h1, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, mul_smul,
    ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, cross3]
  ring

theorem cross3_unit {ν : E 4} (hν : ‖ν‖ = 1) {α : ℝ} (hα : 0 < α) (b c : ℝ) :
    cross3 (α • ν) (b • ν) (c • ν) = α * b := by
  have h1 : ‖α • ν‖⁻¹ • (α • ν) = ν := by
    rw [norm_smul, Real.norm_of_nonneg hα.le, hν, mul_one, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  have h2 : inner ℝ ν ν = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  rw [cross3, h1]
  simp only [real_inner_smul_left, real_inner_smul_right, h2, mul_one, sub_self, norm_zero]
  ring

/-- With a large multiple of a unit vector the test is positive. -/
theorem eventually_cross3_pos {ν : E 4} (hν : ‖ν‖ = 1) {α b : ℝ} (hα : 0 < α) (hb : 0 < b) (g : ℝ)
    (x y z : E 4) : ∀ᶠ c : ℝ in atTop,
      0 < cross3 (x + (c * α) • ν) (y + (c * b) • ν) (z + (c * g) • ν) := by
  have h1 : ∀ (x : E 4) (s : ℝ), Tendsto (fun c : ℝ => c⁻¹ • x + s • ν) atTop (𝓝 (s • ν)) := by
    intro x s
    have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const x |>.add_const (s • ν)
    rwa [zero_smul, zero_add] at this
  have h0 : α • ν ≠ 0 := smul_ne_zero hα.ne' (norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero))
  have h2 := tendsto_cross3 h0 (h1 x α) (h1 y b) (h1 z g)
  rw [cross3_unit hν hα] at h2
  filter_upwards [h2.eventually_const_lt (mul_pos hα hb), eventually_gt_atTop 0] with c hc hc0
  have h3 : ∀ (x : E 4) (s : ℝ), x + (c * s) • ν = c • (c⁻¹ • x + s • ν) := by
    intro x s
    rw [smul_add, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul, smul_smul]
  rw [h3, h3, h3, cross3_smul hc0]
  positivity

/-- A positive multiple of a positive number dominates in the end. -/
theorem eventually_add_mul_pos (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ c : ℝ in atTop, 0 < a + c * b := by
  filter_upwards [eventually_gt_atTop (-a / b)] with c hc
  rw [div_lt_iff₀ hb] at hc
  linarith

end SurfaceEmbedding.Jets
