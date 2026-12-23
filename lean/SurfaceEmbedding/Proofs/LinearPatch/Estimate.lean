-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# The change of a map near a point of the plane

The map `f` is replaced by `f + χ (y + L x / 2 - f)`, with a cutoff `χ` and a linear isometry `L`. If `|x|`
times the derivative of `χ` is small, then the new derivative is close to a convex combination of the
derivative `B` of `f` at the centre and of `L / 2`.
-/

namespace SurfaceEmbedding.LinearPatch

open Set Topology Filter
open scoped ContDiff

/-- The changed map in the coordinates. -/
noncomputable def mix (f : E 2 → E 4) (χ : E 2 → ℝ) (y : E 4) (L : E 2 →L[ℝ] E 4) (x : E 2) : E 4 :=
  f x + χ x • (y + (1 / 2 : ℝ) • L x - f x)

variable {f : E 2 → E 4} {χ : E 2 → ℝ} {y : E 4} {L B : E 2 →L[ℝ] E 4} {x : E 2}

lemma mix_of_one (h : χ x = 1) : mix f χ y L x = y + (1 / 2 : ℝ) • L x := by
  rw [mix, h, one_smul, add_sub_cancel]

lemma mix_of_zero (h : χ x = 0) : mix f χ y L x = f x := by
  rw [mix, h, zero_smul, add_zero]

lemma contDiffOn_mix {U : Set (E 2)} (hf : ContDiffOn ℝ ∞ f U) (hχ : ContDiff ℝ ∞ χ) :
    ContDiffOn ℝ ∞ (mix f χ y L) U := by
  have h1 : ContDiffOn ℝ ∞ (fun x => (1 / 2 : ℝ) • L x) U := L.contDiff.contDiffOn.const_smul _
  have h2 : ContDiffOn ℝ ∞ (fun x => y + (1 / 2 : ℝ) • L x - f x) U :=
    (contDiffOn_const.add h1).sub hf
  exact hf.add (hχ.contDiffOn.smul h2)

lemma fderiv_mix (hf : DifferentiableAt ℝ f x) (hχ : DifferentiableAt ℝ χ x) (v : E 2) :
    fderiv ℝ (mix f χ y L) x v = fderiv ℝ f x v +
      (χ x • ((1 / 2 : ℝ) • L v - fderiv ℝ f x v) +
        fderiv ℝ χ x v • (y + (1 / 2 : ℝ) • L x - f x)) := by
  have h1 : HasFDerivAt (fun x => y + (1 / 2 : ℝ) • L x - f x) ((1 / 2 : ℝ) • L - fderiv ℝ f x) x :=
    ((L.hasFDerivAt.const_smul (1 / 2 : ℝ)).const_add y).sub hf.hasFDerivAt
  have h2 := hf.hasFDerivAt.add (hχ.hasFDerivAt.smul h1)
  have h3 : fderiv ℝ (mix f χ y L) x = _ := h2.fderiv
  rw [h3]
  rfl

/-- The distance of the old and the new map. -/
lemma norm_change_le (hL : ∀ v, ‖L v‖ = ‖v‖) (hfx : ‖f x - y‖ ≤ 2 * ‖x‖) :
    ‖y + (1 / 2 : ℝ) • L x - f x‖ ≤ 3 * ‖x‖ := by
  have h1 : y + (1 / 2 : ℝ) • L x - f x = (1 / 2 : ℝ) • L x - (f x - y) := by abel
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, hL, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_nonneg x]

lemma dist_mix_le (hL : ∀ v, ‖L v‖ = ‖v‖) (hfx : ‖f x - y‖ ≤ 2 * ‖x‖) (h0 : 0 ≤ χ x)
    (h1 : χ x ≤ 1) : dist (mix f χ y L x) (f x) ≤ 3 * ‖x‖ := by
  rw [mix, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0]
  calc χ x * ‖y + (1 / 2 : ℝ) • L x - f x‖ ≤ 1 * (3 * ‖x‖) :=
        mul_le_mul h1 (norm_change_le hL hfx) (norm_nonneg _) zero_le_one
    _ = 3 * ‖x‖ := one_mul _

/-- The new derivative is close to a convex combination. -/
lemma norm_fderiv_mix_sub_le {κ : ℝ} (hf : DifferentiableAt ℝ f x) (hχ : DifferentiableAt ℝ χ x)
    (hL : ∀ v, ‖L v‖ = ‖v‖) (hfx : ‖f x - y‖ ≤ 2 * ‖x‖) (h0 : 0 ≤ χ x) (h1 : χ x ≤ 1)
    (hB : ‖fderiv ℝ f x - B‖ ≤ κ) (hd : ∀ v, ‖x‖ * |fderiv ℝ χ x v| ≤ κ * ‖v‖) (v : E 2) :
    ‖fderiv ℝ (mix f χ y L) x v - ((1 - χ x) • B v + χ x • (1 / 2 : ℝ) • L v)‖ ≤
      4 * κ * ‖v‖ := by
  have h2 : fderiv ℝ (mix f χ y L) x v - ((1 - χ x) • B v + χ x • (1 / 2 : ℝ) • L v) =
      (1 - χ x) • (fderiv ℝ f x - B) v + fderiv ℝ χ x v • (y + (1 / 2 : ℝ) • L x - f x) := by
    rw [fderiv_mix hf hχ, sub_apply]
    module
  have h3 : ‖(fderiv ℝ f x - B) v‖ ≤ κ * ‖v‖ := (fderiv ℝ f x - B).le_of_opNorm_le hB v
  have h4 := norm_change_le hL hfx
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - χ x), Real.norm_eq_abs]
  have h5 : (1 - χ x) * ‖(fderiv ℝ f x - B) v‖ ≤ 1 * (κ * ‖v‖) :=
    mul_le_mul (by linarith) h3 (norm_nonneg _) zero_le_one
  have h6 : |fderiv ℝ χ x v| * ‖y + (1 / 2 : ℝ) • L x - f x‖ ≤ |fderiv ℝ χ x v| * (3 * ‖x‖) :=
    mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
  linarith [hd v]

/-- The new derivative is bounded as the convex combination. -/
lemma norm_fderiv_mix_le {κ b : ℝ} (hL : ∀ v, ‖L v‖ = ‖v‖) (hBb : ∀ v, ‖B v‖ ≤ b * ‖v‖)
    (hb : 1 / 2 ≤ b) (h0 : 0 ≤ χ x) (h1 : χ x ≤ 1) {v : E 2}
    (h : ‖fderiv ℝ (mix f χ y L) x v - ((1 - χ x) • B v + χ x • (1 / 2 : ℝ) • L v)‖ ≤
      4 * κ * ‖v‖) : ‖fderiv ℝ (mix f χ y L) x v‖ ≤ (b + 4 * κ) * ‖v‖ := by
  have h2 : ‖(1 - χ x) • B v + χ x • (1 / 2 : ℝ) • L v‖ ≤ b * ‖v‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - χ x),
      Real.norm_of_nonneg h0, Real.norm_of_nonneg (by norm_num), hL]
    have h3 := mul_le_mul_of_nonneg_left (hBb v) (by linarith : 0 ≤ 1 - χ x)
    have h4 : χ x * (1 / 2 * ‖v‖) ≤ χ x * (b * ‖v‖) := by gcongr
    linarith
  have h5 := norm_add_le (fderiv ℝ (mix f χ y L) x v -
    ((1 - χ x) • B v + χ x • (1 / 2 : ℝ) • L v)) ((1 - χ x) • B v + χ x • (1 / 2 : ℝ) • L v)
  rw [sub_add_cancel] at h5
  linarith

/-- The part of the new derivative along `L` is positive. -/
lemma inner_fderiv_mix_pos {κ c : ℝ} (hL : ∀ v, ‖L v‖ = ‖v‖)
    (hc : ∀ v, c * ‖v‖ ^ 2 ≤ inner ℝ (L v) (B v)) (hκc : 4 * κ < c) (hκ : 4 * κ < 1 / 2)
    (h0 : 0 ≤ χ x) (h1 : χ x ≤ 1) {v : E 2} (hv : v ≠ 0)
    (h : ‖fderiv ℝ (mix f χ y L) x v - ((1 - χ x) • B v + χ x • (1 / 2 : ℝ) • L v)‖ ≤
      4 * κ * ‖v‖) : 0 < inner ℝ (L v) (fderiv ℝ (mix f χ y L) x v) := by
  have hn := pow_pos (norm_pos_iff.2 hv) 2
  have h2 : inner ℝ (L v) ((1 - χ x) • B v + χ x • (1 / 2 : ℝ) • L v) =
      (1 - χ x) * inner ℝ (L v) (B v) + χ x * (1 / 2 * ‖v‖ ^ 2) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hL]
  have h3 := abs_real_inner_le_norm (L v) (fderiv ℝ (mix f χ y L) x v -
    ((1 - χ x) • B v + χ x • (1 / 2 : ℝ) • L v))
  rw [inner_sub_right, h2, hL] at h3
  have h4 := (abs_le.1 h3).1
  have h5 := mul_le_mul_of_nonneg_left h (norm_nonneg v)
  have h6 := mul_le_mul_of_nonneg_left (hc v) (by linarith : 0 ≤ 1 - χ x)
  have h7 : 0 < (1 - χ x) * ((c - 4 * κ) * ‖v‖ ^ 2) + χ x * ((1 / 2 - 4 * κ) * ‖v‖ ^ 2) := by
    have h8 : 0 < (c - 4 * κ) * ‖v‖ ^ 2 := mul_pos (by linarith) hn
    have h9 : 0 < (1 / 2 - 4 * κ) * ‖v‖ ^ 2 := mul_pos (by linarith) hn
    rcases eq_or_lt_of_le h0 with h10 | h10
    · rw [← h10]
      linarith
    · have h11 := mul_nonneg (by linarith : 0 ≤ 1 - χ x) h8.le
      have h12 := mul_pos h10 h9
      linarith
  nlinarith

end SurfaceEmbedding.LinearPatch
