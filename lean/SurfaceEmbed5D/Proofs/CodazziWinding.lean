-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbed5D.Defs.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local Negative-Curvature Disk: Codazzi Hyperbolicity and Winding Count

Unconditional algebraic and trigonometric proofs for Lemma 3.2 and Section 3.3:
1. `lemma_3_2_fourth_coord_curvature`: Fourth coordinate `w(x, y) = ε κ x y` gives
   `det D²w = -κ²` and residual curvature `K_b = K - det D²w = -κ² < 0`.
2. `lemma_3_2_codazzi_diagonalization`: Strict hyperbolicity, exact left eigenvectors,
   and global invertibility of the Riemann-invariant coordinate change for the `2 × 2`
   Codazzi system.
3. `lemma_3_2_local_winding_and_Q`: Exact value `B_I(T(θ), T(θ)) = -κ (cos 2θ, ε sin 2θ)`,
   constant norm `κ`, continuous angle lift `π + 2εθ` of winding number `2ε`, and
   `Q(T, T) = κ²`.
-/

namespace SurfaceEmbed5D.Core

open scoped BigOperators Matrix

/-- Lemma 3.2 (fourth coordinate curvature shift): For `K < 0`, `ε = ±1`, and `κ = √(-K/2)`,
the fourth coordinate `w(x, y) = ε κ x y` has Hessian determinant `-κ²`, yielding residual
three-dimensional metric curvature `K_b = K - det D²w = -κ² < 0`. -/
theorem lemma_3_2_fourth_coord_curvature
    (K ε : ℝ) (hK : K < 0) (hε : ε = 1 ∨ ε = -1) :
    let κ := Real.sqrt (-K / 2)
    0 < κ ∧
    (0 * 0 - (ε * κ) * (ε * κ) = -(κ ^ 2)) ∧
    (K - (0 * 0 - (ε * κ) * (ε * κ)) = -(κ ^ 2)) ∧
    -(κ ^ 2) < 0 := by
  intro κ
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by linarith)
  have hκ_sq : κ ^ 2 = -K / 2 := Real.sq_sqrt (by linarith)
  have heps_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hdet : 0 * 0 - (ε * κ) * (ε * κ) = -(κ ^ 2) := by
    linear_combination -(κ ^ 2) * heps_sq
  refine ⟨hκ_pos, hdet, ?_, ?_⟩
  · rw [hdet]
    linarith
  · linarith

/-- Lemma 3.2 (Codazzi symmetric hyperbolic diagonalization): For `L > 0` and `D > 0`, the `2 × 2`
Codazzi principal matrix has strictly distinct real characteristic speeds `(P ∓ √D) / L`, exact
left eigenvectors `(-(P ± √D)/L, 1)`, and globally invertible diagonalizing coordinates
`(L, P) ↦ ((P + √D)/L, (P - √D)/L)` onto `{r₁ > r₂}`. -/
theorem lemma_3_2_codazzi_diagonalization
    (L P D : ℝ) (hL : 0 < L) (hD : 0 < D) :
    codazziSpeedPlus L P D < codazziSpeedMinus L P D ∧
    (codazziMatrix L P D)ᵀ.mulVec (codazziLeftVecPlus L P D) =
      codazziSpeedPlus L P D • codazziLeftVecPlus L P D ∧
    (codazziMatrix L P D)ᵀ.mulVec (codazziLeftVecMinus L P D) =
      codazziSpeedMinus L P D • codazziLeftVecMinus L P D ∧
    codazziDiagInv D (codazziDiag D (L, P)) = (L, P) ∧
    (∀ r : ℝ × ℝ, r.2 < r.1 →
      codazziDiag D (codazziDiagInv D r) = r ∧ 0 < (codazziDiagInv D r).1) := by
  have hLne : L ≠ 0 := ne_of_gt hL
  have hsqpos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hsqne : Real.sqrt D ≠ 0 := ne_of_gt hsqpos
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt hD)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold codazziSpeedPlus codazziSpeedMinus
    have hgap : (P + Real.sqrt D) / L - (P - Real.sqrt D) / L = 2 * Real.sqrt D / L := by ring
    have hpos : 0 < 2 * Real.sqrt D / L := div_pos (mul_pos two_pos hsqpos) hL
    linarith
  · ext j
    fin_cases j
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, codazziMatrix, codazziLeftVecPlus,
        codazziSpeedPlus]
      field_simp [hLne]
      nlinarith [hsq]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, codazziMatrix, codazziLeftVecPlus,
        codazziSpeedPlus]
      field_simp [hLne]
      ring
  · ext j
    fin_cases j
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, codazziMatrix, codazziLeftVecMinus,
        codazziSpeedMinus]
      field_simp [hLne]
      nlinarith [hsq]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, codazziMatrix, codazziLeftVecMinus,
        codazziSpeedMinus]
      field_simp [hLne]
      ring
  · have hdiff : (P + Real.sqrt D) / L - (P - Real.sqrt D) / L = 2 * Real.sqrt D / L := by ring
    have hsum : (P + Real.sqrt D) / L + (P - Real.sqrt D) / L = 2 * P / L := by ring
    simp only [codazziDiagInv, codazziDiag, hdiff, hsum]
    ext
    · field_simp [hLne, hsqne]
    · field_simp [hLne, hsqne]
  · intro r hr
    have hrne : r.1 - r.2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr)
    refine ⟨?_, ?_⟩
    · simp only [codazziDiag, codazziDiagInv]
      ext
      · field_simp [hrne, hsqne]; ring
      · field_simp [hrne, hsqne]; ring
    · simp only [codazziDiagInv]
      exact div_pos (mul_pos two_pos hsqpos) (sub_pos.mpr hr)

/-- Lemma 3.2 and Section 3.3 (local angular normal winding `2ε` and crossing form): On concentric
circles, `B_I(T(θ), T(θ)) = -κ (cos 2θ, ε sin 2θ)` has constant positive norm `κ`, continuous
angle lift `π + 2εθ` with winding number `2ε`, and strictly positive self-crossing form
`Q(T, T) = κ² > 0`. -/
theorem lemma_3_2_local_winding_and_Q
    (κ ε : ℝ) (hκ : 0 < κ) (hε : ε = 1 ∨ ε = -1) (θ : ℝ) :
    localSecondForm κ ε (unitCircleTangent θ) =
      ![-κ * Real.cos (2 * θ), -κ * ε * Real.sin (2 * θ)] ∧
    vecNorm (localSecondForm κ ε (unitCircleTangent θ)) = κ ∧
    localSecondForm κ ε (unitCircleTangent θ) =
      ![κ * Real.cos (localNormalAngle ε θ), κ * Real.sin (localNormalAngle ε θ)] ∧
    localNormalAngle ε (θ + 2 * Real.pi) - localNormalAngle ε θ = 2 * ε * (2 * Real.pi) ∧
    crossingQ (localSecondForm κ ε (unitCircleTangent θ))
      (localSecondForm κ ε (unitCircleTangent θ))
      (localSecondForm κ ε (unitCircleTangent θ)) = κ ^ 2 := by
  have heps_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hval : localSecondForm κ ε (unitCircleTangent θ) =
      ![-κ * Real.cos (2 * θ), -κ * ε * Real.sin (2 * θ)] := by
    ext i
    fin_cases i
    · show κ * ((-Real.sin θ) ^ 2 - (Real.cos θ) ^ 2) = -κ * Real.cos (2 * θ)
      rw [Real.cos_two_mul' θ]
      ring
    · show κ * (2 * ε * (-Real.sin θ) * Real.cos θ) = -κ * ε * Real.sin (2 * θ)
      rw [Real.sin_two_mul θ]
      ring
  have hnsq : vecNormSq (localSecondForm κ ε (unitCircleTangent θ)) = κ ^ 2 := by
    rw [hval]
    simp only [vecNormSq, vecInner, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpyth := Real.cos_sq_add_sin_sq (2 * θ)
    linear_combination (κ ^ 2 * Real.sin (2 * θ) ^ 2) * heps_sq + κ ^ 2 * hpyth
  have hnorm : vecNorm (localSecondForm κ ε (unitCircleTangent θ)) = κ := by
    unfold vecNorm
    rw [hnsq, Real.sqrt_sq (le_of_lt hκ)]
  have hlift : localSecondForm κ ε (unitCircleTangent θ) =
      ![κ * Real.cos (localNormalAngle ε θ), κ * Real.sin (localNormalAngle ε θ)] := by
    rw [hval]
    ext i
    fin_cases i
    · show -κ * Real.cos (2 * θ) = κ * Real.cos (Real.pi + 2 * ε * θ)
      rw [add_comm Real.pi, Real.cos_add_pi]
      rcases hε with rfl | rfl
      · ring_nf
      · rw [show 2 * (-1 : ℝ) * θ = -(2 * θ) by ring, Real.cos_neg]
        ring
    · show -κ * ε * Real.sin (2 * θ) = κ * Real.sin (Real.pi + 2 * ε * θ)
      rw [add_comm Real.pi, Real.sin_add_pi]
      rcases hε with rfl | rfl
      · ring_nf
      · rw [show 2 * (-1 : ℝ) * θ = -(2 * θ) by ring, Real.sin_neg]
        ring
  have hwind :
      localNormalAngle ε (θ + 2 * Real.pi) - localNormalAngle ε θ = 2 * ε * (2 * Real.pi) := by
    unfold localNormalAngle
    ring
  have hQ : crossingQ (localSecondForm κ ε (unitCircleTangent θ))
      (localSecondForm κ ε (unitCircleTangent θ))
      (localSecondForm κ ε (unitCircleTangent θ)) = κ ^ 2 := by
    unfold crossingQ
    change vecNormSq (localSecondForm κ ε (unitCircleTangent θ)) -
      (vecNormSq (localSecondForm κ ε (unitCircleTangent θ)) -
        vecNormSq (localSecondForm κ ε (unitCircleTangent θ)) ^ 2 /
          vecNormSq (localSecondForm κ ε (unitCircleTangent θ))) = κ ^ 2
    rw [hnsq]
    have hκne : κ ≠ 0 := ne_of_gt hκ
    field_simp [hκne]
    ring
  exact ⟨hval, hnorm, hlift, hwind, hQ⟩

end SurfaceEmbed5D.Core
