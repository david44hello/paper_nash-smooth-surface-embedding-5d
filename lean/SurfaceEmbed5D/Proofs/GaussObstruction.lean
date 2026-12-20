-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbed5D.Defs.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Gauss Curvature Obstruction and Boundary Crossing Form

Unconditional algebraic proofs for:
1. `gauss_equation_pos_curv_mean_ne_zero`: Section 5 Gauss equation identity
   `K = |½(B₁₁ + B₂₂)|² - |½(B₁₁ - B₂₂)|² - |B₁₂|²` in an orthonormal tangent frame,
   implying `K > 0 → H ≠ 0` (Theorem 1.1 lower bound).
2. `lemma_2_5_crossing_Q_pos`: Section 2.1 / Lemma 2.5 crossing form identity
   `Q(v, w) = γ(v, v) γ(w, w) > 0` and `⟨A(v), n⟩ = γ(v, v) > 0` at a marked point where
   `B_F(v, w) = γ(v, w) n` with `|n| = 1`.
-/

namespace SurfaceEmbed5D.Core

open scoped BigOperators Matrix

/-- Section 5 (Gauss equation positive-curvature obstruction for Theorem 1.1 lower bound):
In an orthonormal tangent frame of a surface in `ℝ⁴`,
`K = |½(B₁₁ + B₂₂)|² - |½(B₁₁ - B₂₂)|² - |B₁₂|²`, so `K > 0` forces a nonzero mean curvature
normal vector `H ≠ 0`. -/
theorem gauss_equation_pos_curv_mean_ne_zero
    (B11 B12 B22 : Vec 2) :
    gaussCurvFromB B11 B12 B22 =
      vecNormSq (meanCurvFromB B11 B22) - vecNormSq (diffCurvFromB B11 B22) - vecNormSq B12 ∧
    (0 < gaussCurvFromB B11 B12 B22 → meanCurvFromB B11 B22 ≠ 0) := by
  have hid : gaussCurvFromB B11 B12 B22 =
      vecNormSq (meanCurvFromB B11 B22) - vecNormSq (diffCurvFromB B11 B22) - vecNormSq B12 := by
    simp only [gaussCurvFromB, vecNormSq, vecInner, meanCurvFromB, diffCurvFromB, Fin.sum_univ_two]
    ring
  refine ⟨hid, ?_⟩
  intro hK hzero
  have h0 : meanCurvFromB B11 B22 0 = 0 := congrFun hzero 0
  have h1 : meanCurvFromB B11 B22 1 = 0 := congrFun hzero 1
  have hmean0 : vecNormSq (meanCurvFromB B11 B22) = 0 := by
    simp only [vecNormSq, vecInner, Fin.sum_univ_two, h0, h1]
    ring
  have hdiff_nn : 0 ≤ vecNormSq (diffCurvFromB B11 B22) := by
    simp only [vecNormSq, vecInner, Fin.sum_univ_two]
    nlinarith [sq_nonneg (diffCurvFromB B11 B22 0), sq_nonneg (diffCurvFromB B11 B22 1)]
  have hb12_nn : 0 ≤ vecNormSq B12 := by
    simp only [vecNormSq, vecInner, Fin.sum_univ_two]
    nlinarith [sq_nonneg (B12 0), sq_nonneg (B12 1)]
  linarith

/-- Section 2.1 and Lemma 2.5 (prescribed jet crossing form): When `B_F(v, w) = γ(v, w) n` with
unit normal `|n| = 1`, the crossing form satisfies `Q(v, w) = γ(v, v) γ(w, w) > 0` and
`⟨A(v), n⟩ = γ(v, v) > 0`. -/
theorem lemma_2_5_crossing_Q_pos
    (n : Vec 2) (hn : vecNormSq n = 1) (gvv gww gvw : ℝ) (hv : 0 < gvv) (hw : 0 < gww) :
    let Av : Vec 2 := fun i => gvv * n i
    let Aw : Vec 2 := fun i => gww * n i
    let Z : Vec 2 := fun i => gvw * n i
    crossingQ Av Aw Z = gvv * gww ∧ 0 < crossingQ Av Aw Z ∧
    vecInner Av n = gvv ∧ 0 < vecInner Av n := by
  intro Av Aw Z
  have hnn : n 0 * n 0 + n 1 * n 1 = 1 := by
    simpa [vecNormSq, vecInner, Fin.sum_univ_two] using hn
  have hAvAw : vecInner Av Aw = gvv * gww := by
    simp only [vecInner, Av, Aw, Fin.sum_univ_two]
    linear_combination (gvv * gww) * hnn
  have hAvn : vecInner Av n = gvv := by
    simp only [vecInner, Av, Fin.sum_univ_two]
    linear_combination gvv * hnn
  have hZSq : vecNormSq Z = gvw ^ 2 := by
    simp only [vecNormSq, vecInner, Z, Fin.sum_univ_two]
    linear_combination (gvw ^ 2) * hnn
  have hAvSq : vecNormSq Av = gvv ^ 2 := by
    simp only [vecNormSq, vecInner, Av, Fin.sum_univ_two]
    linear_combination (gvv ^ 2) * hnn
  have hZAv : vecInner Z Av = gvw * gvv := by
    simp only [vecInner, Z, Av, Fin.sum_univ_two]
    linear_combination (gvw * gvv) * hnn
  have hQ : crossingQ Av Aw Z = gvv * gww := by
    unfold crossingQ
    rw [hAvAw, hZSq, hZAv, hAvSq]
    have hvne : gvv ≠ 0 := ne_of_gt hv
    field_simp [hvne]
    ring
  refine ⟨hQ, ?_, hAvn, ?_⟩
  · rw [hQ]
    exact mul_pos hv hw
  · rw [hAvn]
    exact hv

end SurfaceEmbed5D.Core
