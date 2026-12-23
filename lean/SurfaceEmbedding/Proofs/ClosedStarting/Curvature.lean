-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.ResidualCurvature

@[expose] public section

/-!
# The curvature of the residual metric after a quadratic bump

In a chart, let `H = G - JᵀJ` be the residual matrix of `u`. If the second derivatives `u₀₀` and
`u₁₁` at `x` increase by `t a` and all other derivatives up to order two stay the same, then
`K_H det H` at `x` is a quadratic polynomial in `t` with leading coefficient `-⟨Q a, a⟩ < 0`.
-/

namespace SurfaceEmbedding.ClosedStarting

open Set Topology Manifold Matrix
open scoped Manifold ContDiff

variable {k : ℕ}

/-- The Jacobian matrix of a map on `ℝ²`. -/
noncomputable def jacM (u : E 2 → E k) (x : E 2) : Matrix (Fin k) (Fin 2) ℝ :=
  .of fun α i => pdv i u x α

/-- The residual matrix `G - JᵀJ`. -/
noncomputable def residM (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (u : E 2 → E k) (x : E 2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  G x - (jacM u x)ᵀ * jacM u x

/-- A quadratic polynomial with negative leading coefficient is negative at a large `t`. -/
theorem exists_quadratic_neg (c₀ c₁ : ℝ) {c₂ : ℝ} (h : 0 < c₂) :
    ∃ t > 0, c₀ - t * c₁ - t ^ 2 * c₂ < 0 := by
  refine ⟨1 + (|c₀| + |c₁|) / c₂, by positivity, ?_⟩
  set t := 1 + (|c₀| + |c₁|) / c₂ with ht
  have h1 : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have h2 : t * c₂ = c₂ + (|c₀| + |c₁|) := by rw [ht]; field_simp
  have h3 : t ^ 2 * c₂ = t * c₂ + t * |c₀| + t * |c₁| := by
    linear_combination t * h2
  have h4 : |c₀| ≤ t * |c₀| := le_mul_of_one_le_left (abs_nonneg _) h1
  have h5 : -(t * c₁) ≤ t * |c₁| := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
  have h6 : 0 < t * c₂ := by positivity
  linarith [le_abs_self c₀]

/-- The bump makes the curvature negative. -/
theorem exists_curv_neg {W : Set (E 2)} {G : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {u : E 2 → E k}
    (hW : IsOpen W) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) W) (hGp : ∀ x ∈ W, (G x).PosDef)
    {x : E 2} (hx : x ∈ W) (hHp : (residM G u x).PosDef) {a : E k} (ha : a ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ u' : E 2 → E k, ContDiffOn ℝ ∞ u' W → (∀ i, pdv i u' x = pdv i u x) →
      (∀ i j, pdv i (pdv j u') x = pdv i (pdv j u) x + (if i = j then t else 0) • a) →
      (∀ y ∈ W, (residM G u' y).PosDef) → curvLocal (residM G u') x < 0 := by
  set Q : Matrix (Fin k) (Fin k) ℝ := (1 - jacM u x * (G x)⁻¹ * (jacM u x)ᵀ)⁻¹ with hQ
  have hQp : Q.PosDef := Residual.posDef_inv_one_sub (hGp x hx) hHp
  set U : Fin 2 → Fin 2 → Fin k → ℝ := fun i j α =>
    pdv i (pdv j u) x α - ∑ l, christoffel G l i j x * pdv l u x α with hU
  set b : Fin k → ℝ := fun α => a α with hb
  have hb0 : b ≠ 0 := fun h => ha (by ext α; exact congrFun h α)
  have hc : 0 < (Q *ᵥ b) ⬝ᵥ b := by
    have h1 := hQp.dotProduct_mulVec_pos hb0
    rwa [star_trivial, dotProduct_comm] at h1
  obtain ⟨t, ht, hneg⟩ := exists_quadratic_neg
    (curvLocal G x * (G x).det - (Q *ᵥ U 0 0) ⬝ᵥ U 1 1 + (Q *ᵥ U 0 1) ⬝ᵥ U 0 1)
    ((Q *ᵥ U 0 0) ⬝ᵥ b + (Q *ᵥ b) ⬝ᵥ U 1 1) hc
  refine ⟨t, ht, fun u' hu' h1 h2 h3 => ?_⟩
  set U' : Fin 2 → Fin 2 → Fin k → ℝ := fun i j α =>
    pdv i (pdv j u') x α - ∑ l, christoffel G l i j x * pdv l u' x α with hU'd
  have h4 : curvLocal (residM G u') x * (residM G u' x).det = curvLocal G x * (G x).det -
      ((1 - jacM u' x * (G x)⁻¹ * (jacM u' x)ᵀ)⁻¹ *ᵥ U' 0 0) ⬝ᵥ U' 1 1 +
      ((1 - jacM u' x * (G x)⁻¹ * (jacM u' x)ᵀ)⁻¹ *ᵥ U' 0 1) ⬝ᵥ U' 0 1 :=
    (lemma43 k W G u' hW hG hu' hGp h3 x hx).2
  have hJ : jacM u' x = jacM u x := by
    ext α i
    exact congrArg (fun v : E k => v α) (h1 i)
  have hU' : ∀ i j, U' i j = U i j + (if i = j then t else 0) • b := by
    intro i j
    funext α
    simp only [hU'd, h1, h2, hU, hb, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply]
    ring
  rw [hJ, hU', hU', hU', ← hQ] at h4
  simp only [ite_true, show ¬ ((0 : Fin 2) = 1) by decide, ite_false, zero_smul, add_zero,
    mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul] at h4
  have h5 : curvLocal (residM G u') x * (residM G u' x).det < 0 := by
    rw [h4]
    refine lt_of_eq_of_lt ?_ hneg
    ring
  exact neg_of_mul_neg_left h5 (h3 x hx).det_pos.le

end SurfaceEmbedding.ClosedStarting
