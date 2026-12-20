-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbed5D.Defs.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Residual Curvature Identity for Fixed Extra Coordinates

Unconditional linear-algebraic and pseudo-Riemannian proofs for Lemma 4.3 and the
Proposition 4.4 quadratic curvature-making mechanism:
1. `lemma_4_3_Q_posDef`: If `g` and `h = g - duᵀ du` are symmetric positive definite, then
   `Q⁻¹ = I_k - du g⁻¹ duᵀ` and `Q = (Q⁻¹)⁻¹` are symmetric positive definite and `Q i i > 0`.
2. `lemma_4_3_residual_curvature_identity`: In `(ℝ² × ℝᵏ, g ⊕ (-δ_k))`, the induced graph
   metric is `h`, the normals `N(a) = (g⁻¹ duᵀ a, a)` are orthogonal to tangents with
   ambient metric `-Q⁻¹`, `(0, U)` has normal projection `N(Q U)`, and the Gauss equation
   yields `K_g det g - ⟨Q U₁₁, U₂₂⟩ + ⟨Q U₁₂, U₁₂⟩`.
3. `prop_4_4_quadratic_neg_curv`: Shifting `(U₁₁, U₂₂)` by `t e_{i₀}` produces a quadratic
   in `t` with leading coefficient `-Q_{i₀ i₀} < 0`, forcing `K_h(t) det h < 0` for large `t`.
-/

namespace SurfaceEmbed5D.Core

open scoped BigOperators Matrix
open Matrix

private theorem vecInner_eq_dotProduct {m : ℕ} (x y : Vec m) :
    vecInner x y = dotProduct x y := rfl

private theorem dotProduct_mulVec_eq {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₂) ℝ)
    (a : Fin m₁ → ℝ) (v : Fin m₂ → ℝ) :
    dotProduct a (A *ᵥ v) = dotProduct (Aᵀ *ᵥ a) v := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem isHermitian_iff_transpose {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    M.IsHermitian ↔ Mᵀ = M := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

private theorem posDef_transpose {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    Mᵀ = M :=
  (isHermitian_iff_transpose M).mp hM.1

private theorem posDef_quad_pos {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    {v : Fin m → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (M *ᵥ v) := by
  have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hv
  simpa using h

private theorem posDef_quad_nonneg {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    (v : Fin m → ℝ) :
    0 ≤ dotProduct v (M *ᵥ v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact le_of_lt (posDef_quad_pos hM hv)

private theorem posDef_isUnit_det {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := posDef_quad_pos hM hv_ne
  rw [hv_zero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

private theorem posDef_mul_inv {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (posDef_isUnit_det hM)

private theorem posDef_inv {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    M⁻¹.PosDef := by
  have hsym : M⁻¹ᵀ = M⁻¹ := by
    have h1 : M⁻¹ᵀ * M = 1 := by
      calc M⁻¹ᵀ * M
          = M⁻¹ᵀ * Mᵀ := by rw [posDef_transpose hM]
        _ = (M * M⁻¹)ᵀ := (Matrix.transpose_mul M M⁻¹).symm
        _ = 1 := by rw [posDef_mul_inv hM, transpose_one]
    calc M⁻¹ᵀ
        = M⁻¹ᵀ * (M * M⁻¹) := by rw [posDef_mul_inv hM, Matrix.mul_one]
      _ = (M⁻¹ᵀ * M) * M⁻¹ := by rw [Matrix.mul_assoc]
      _ = M⁻¹ := by rw [h1, Matrix.one_mul]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_iff_transpose M⁻¹).mpr hsym, ?_⟩
  intro b hb
  let a : Fin m → ℝ := M⁻¹ *ᵥ b
  have hba : M *ᵥ a = b := by
    change M *ᵥ (M⁻¹ *ᵥ b) = b
    rw [mulVec_mulVec, posDef_mul_inv hM, one_mulVec]
  have ha : a ≠ 0 := by
    intro h0
    apply hb
    rw [h0, mulVec_zero] at hba
    exact hba.symm
  have heq : star b ⬝ᵥ M⁻¹ *ᵥ b = dotProduct a (M *ᵥ a) := by
    simp only [star_trivial]
    calc dotProduct b (M⁻¹ *ᵥ b)
        = dotProduct (M *ᵥ a) a := by rw [hba]
      _ = dotProduct a (M *ᵥ a) := dotProduct_comm _ _
  rw [heq]
  exact posDef_quad_pos hM ha

private theorem posDef_diag_pos {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    (i : Fin m) : 0 < M i i := by
  let e : Fin m → ℝ := fun j => if j = i then 1 else 0
  have he : e ≠ 0 := by
    intro h0
    have h1 : e i = 0 := congrFun h0 i
    simp [e] at h1
  have hpos := posDef_quad_pos hM he
  have hval : dotProduct e (M *ᵥ e) = M i i := by
    simp [e, dotProduct, mulVec]
  rwa [hval] at hpos

private theorem dotProduct_self_nonneg {m : ℕ} (a : Fin m → ℝ) : 0 ≤ dotProduct a a := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

private theorem dotProduct_self_eq_zero_iff {m : ℕ} (a : Fin m → ℝ) :
    dotProduct a a = 0 ↔ a = 0 := by
  constructor
  · intro h
    ext i
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ a j * a j :=
      fun j _ => mul_self_nonneg (a j)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hle).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · intro h; subst h; simp

private theorem residualQInv_quadratic_identity {k : ℕ}
    {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.PosDef) (du : Matrix (Fin k) (Fin 2) ℝ) (a : Vec k) :
    let v := g⁻¹ *ᵥ (duᵀ *ᵥ a)
    dotProduct a (residualQInv g du *ᵥ a) =
      dotProduct (a - du *ᵥ v) (a - du *ᵥ v) +
      dotProduct v (residualLocalMetric g du *ᵥ v) := by
  intro v
  have hgv : g *ᵥ v = duᵀ *ᵥ a := by
    change g *ᵥ (g⁻¹ *ᵥ (duᵀ *ᵥ a)) = duᵀ *ᵥ a
    rw [mulVec_mulVec, posDef_mul_inv hg, one_mulVec]
  have hadu : dotProduct a (du *ᵥ v) = dotProduct v (g *ᵥ v) := by
    rw [dotProduct_mulVec_eq, ← hgv, dotProduct_comm]
  have hdu2 : dotProduct (du *ᵥ v) (du *ᵥ v) = dotProduct v ((duᵀ * du) *ᵥ v) := by
    rw [dotProduct_mulVec_eq, mulVec_mulVec, dotProduct_comm]
  have h1 : dotProduct a (residualQInv g du *ᵥ a) =
      dotProduct a a - dotProduct v (g *ᵥ v) := by
    simp only [residualQInv, sub_mulVec, one_mulVec, dotProduct_sub]
    have hmv : (du * g⁻¹ * duᵀ) *ᵥ a = du *ᵥ v := by
      simp only [v, Matrix.mul_assoc, mulVec_mulVec]
    rw [hmv, hadu]
  have h2 : dotProduct (a - du *ᵥ v) (a - du *ᵥ v) =
      dotProduct a a - 2 * dotProduct v (g *ᵥ v) +
      dotProduct v ((duᵀ * du) *ᵥ v) := by
    have hexp : dotProduct (a - du *ᵥ v) (a - du *ᵥ v) =
        dotProduct a a - dotProduct a (du *ᵥ v) - dotProduct (du *ᵥ v) a +
        dotProduct (du *ᵥ v) (du *ᵥ v) := by
      simp only [sub_dotProduct, dotProduct_sub]
      ring
    rw [hexp, dotProduct_comm (du *ᵥ v) a, hadu, hdu2]
    ring
  have h3 : dotProduct v (residualLocalMetric g du *ᵥ v) =
      dotProduct v (g *ᵥ v) - dotProduct v ((duᵀ * du) *ᵥ v) := by
    simp only [residualLocalMetric, sub_mulVec, dotProduct_sub]
  linarith

/-- Lemma 4.3 (positive definiteness of `Q`): If `g` and `h = g - duᵀ du` are symmetric positive
definite `2 × 2` matrices, then `Q⁻¹ = I_k - du · g⁻¹ · duᵀ` and its inverse `Q` are symmetric
positive definite, with strictly positive diagonal entries `Q i i > 0`. -/
theorem lemma_4_3_Q_posDef
    {k : ℕ} (g : Matrix (Fin 2) (Fin 2) ℝ) (du : Matrix (Fin k) (Fin 2) ℝ)
    (hg : g.PosDef) (hh : (residualLocalMetric g du).PosDef) :
    (residualQInv g du).PosDef ∧ (residualQInv g du)⁻¹.PosDef ∧
    ∀ i : Fin k, 0 < (residualQInv g du)⁻¹ i i := by
  have hQinv_sym : (residualQInv g du)ᵀ = residualQInv g du := by
    unfold residualQInv
    rw [transpose_sub, transpose_one, Matrix.mul_assoc, transpose_mul, transpose_mul,
      transpose_transpose, posDef_transpose (posDef_inv hg), Matrix.mul_assoc]
  have hQinv : (residualQInv g du).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(isHermitian_iff_transpose _).mpr hQinv_sym, ?_⟩
    intro a ha
    simp only [star_trivial]
    have hid := residualQInv_quadratic_identity hg du a
    dsimp only at hid
    set v := g⁻¹ *ᵥ (duᵀ *ᵥ a)
    have ht1 : 0 ≤ dotProduct (a - du *ᵥ v) (a - du *ᵥ v) := dotProduct_self_nonneg _
    have ht2 : 0 ≤ dotProduct v (residualLocalMetric g du *ᵥ v) := posDef_quad_nonneg hh v
    have hge : 0 ≤ dotProduct a (residualQInv g du *ᵥ a) := by linarith
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact hlt
    · exfalso
      have h10 : dotProduct (a - du *ᵥ v) (a - du *ᵥ v) = 0 := by linarith
      have h20 : dotProduct v (residualLocalMetric g du *ᵥ v) = 0 := by linarith
      have hv0 : v = 0 := by
        by_contra hvne
        have hpos := posDef_quad_pos hh hvne
        linarith
      have ha0 : a - du *ᵥ v = 0 := (dotProduct_self_eq_zero_iff _).mp h10
      rw [hv0, mulVec_zero, sub_zero] at ha0
      exact ha ha0
  have hQ : (residualQInv g du)⁻¹.PosDef := posDef_inv hQinv
  exact ⟨hQinv, hQ, fun i => posDef_diag_pos hQ i⟩

/-- Lemma 4.3 (ambient graph normals and Gauss curvature identity): Under `g > 0` and
`h = g - duᵀ du > 0`, the graph in `(ℝ², g) × (ℝᵏ, -δ_k)` has induced metric `h`, orthogonal
normals `N(a) = (g⁻¹ duᵀ a, a)` with metric `-Q⁻¹`, normal projection `N(Q U)` for `(0, U)`,
and exact Gauss curvature shift `K_h det h = K_g det g - ⟨Q U₁₁, U₂₂⟩ + ⟨Q U₁₂, U₁₂⟩`. -/
theorem lemma_4_3_residual_curvature_identity
    {k : ℕ} (g : Matrix (Fin 2) (Fin 2) ℝ) (du : Matrix (Fin k) (Fin 2) ℝ)
    (hg : g.PosDef) (hh : (residualLocalMetric g du).PosDef) :
    let Q := (residualQInv g du)⁻¹
    (∀ v w : Vec 2,
      ambientInner g (graphTangent du v) (graphTangent du w) =
        vecInner v ((residualLocalMetric g du).mulVec w)) ∧
    (∀ (v : Vec 2) (a : Vec k),
      ambientInner g (graphTangent du v) (graphNormal g du a) = 0) ∧
    (∀ a b : Vec k,
      ambientInner g (graphNormal g du a) (graphNormal g du b) =
        -vecInner ((residualQInv g du).mulVec a) b) ∧
    (∀ U b : Vec k,
      ambientInner g (0, U) (graphNormal g du b) =
        ambientInner g (graphNormal g du (Q.mulVec U)) (graphNormal g du b)) ∧
    (∀ (KgDetg : ℝ) (U11 U12 U22 : Vec k),
      KgDetg +
        ambientInner g (graphNormal g du (Q.mulVec U11)) (graphNormal g du (Q.mulVec U22)) -
        ambientInner g (graphNormal g du (Q.mulVec U12)) (graphNormal g du (Q.mulVec U12)) =
        residualCurvDet KgDetg Q U11 U12 U22) := by
  intro Q
  obtain ⟨hQinv, hQ, _⟩ := lemma_4_3_Q_posDef g du hg hh
  have hQinv_Q : residualQInv g du * Q = 1 := posDef_mul_inv hQinv
  have hQsym : Qᵀ = Q := posDef_transpose hQ
  have hgsym : gᵀ = g := posDef_transpose hg
  have hnorm_inner : ∀ a b : Vec k,
      ambientInner g (graphNormal g du a) (graphNormal g du b) =
        -vecInner ((residualQInv g du).mulVec a) b := by
    intro a b
    simp only [ambientInner, graphNormal, vecInner_eq_dotProduct, residualQInv,
      sub_mulVec, one_mulVec, sub_dotProduct]
    have h1 : dotProduct ((g⁻¹ * duᵀ) *ᵥ a) (g *ᵥ ((g⁻¹ * duᵀ) *ᵥ b)) =
        dotProduct ((du * g⁻¹ * duᵀ) *ᵥ a) b := by
      have hgb : g *ᵥ ((g⁻¹ * duᵀ) *ᵥ b) = duᵀ *ᵥ b := by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, posDef_mul_inv hg, Matrix.one_mul]
      rw [hgb, dotProduct_mulVec_eq, transpose_transpose]
      simp only [Matrix.mul_assoc, mulVec_mulVec]
    linarith
  have hnorm_Q : ∀ U V : Vec k,
      ambientInner g (graphNormal g du (Q.mulVec U)) (graphNormal g du (Q.mulVec V)) =
        -vecInner (Q.mulVec U) V := by
    intro U V
    rw [hnorm_inner]
    simp only [vecInner_eq_dotProduct, mulVec_mulVec, hQinv_Q, one_mulVec]
    congr 1
    rw [dotProduct_mulVec_eq, hQsym]
  refine ⟨?_, ?_, hnorm_inner, ?_, ?_⟩
  · intro v w
    simp only [ambientInner, graphTangent, residualLocalMetric, vecInner_eq_dotProduct,
      sub_mulVec, dotProduct_sub]
    congr 1
    rw [dotProduct_comm, dotProduct_mulVec_eq, mulVec_mulVec, dotProduct_comm]
  · intro v a
    simp only [ambientInner, graphTangent, graphNormal, vecInner_eq_dotProduct]
    have h1 : dotProduct v (g *ᵥ ((g⁻¹ * duᵀ) *ᵥ a)) = dotProduct (du *ᵥ v) a := by
      have hga : g *ᵥ ((g⁻¹ * duᵀ) *ᵥ a) = duᵀ *ᵥ a := by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, posDef_mul_inv hg, Matrix.one_mul]
      rw [hga, dotProduct_comm, ← dotProduct_mulVec_eq, dotProduct_comm]
    linarith
  · intro U b
    rw [hnorm_inner]
    simp only [ambientInner, graphNormal, vecInner_eq_dotProduct, mulVec_mulVec, hQinv_Q,
      one_mulVec, zero_dotProduct, zero_sub]
  · intro KgDetg U11 U12 U22
    rw [hnorm_Q, hnorm_Q]
    unfold residualCurvDet
    ring

/-- Proposition 4.4 (quadratic negative-curvature mechanism): Adding `t e_{i₀}` to both `U₁₁`
and `U₂₂` makes `K_h det h` a quadratic in `t` with leading coefficient `-Q_{i₀ i₀} < 0`, so
sufficiently large `t > 0` forces `K_h det h < 0`. -/
theorem prop_4_4_quadratic_neg_curv
    {k : ℕ} (i₀ : Fin k) (Q : Matrix (Fin k) (Fin k) ℝ) (hQ : Q.PosDef)
    (KgDetg : ℝ) (U11 U12 U22 : Vec k) :
    let e : Vec k := fun i => if i = i₀ then 1 else 0
    (∀ t : ℝ,
      residualCurvDet KgDetg Q (fun i => U11 i + t * e i) U12 (fun i => U22 i + t * e i) =
        -(Q i₀ i₀) * t ^ 2 -
          (vecInner (Q.mulVec U11) e + vecInner (Q.mulVec U22) e) * t +
          residualCurvDet KgDetg Q U11 U12 U22) ∧
    (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t →
      residualCurvDet KgDetg Q (fun i => U11 i + t * e i) U12 (fun i => U22 i + t * e i) < 0) := by
  intro e
  have hQsym : Qᵀ = Q := posDef_transpose hQ
  have hsym_dot : ∀ x y : Vec k, dotProduct (Q *ᵥ x) y = dotProduct (Q *ᵥ y) x := by
    intro x y
    rw [dotProduct_comm, dotProduct_mulVec_eq, hQsym]
  have hee : dotProduct (Q *ᵥ e) e = Q i₀ i₀ := by
    rw [dotProduct_comm]
    simp [e, dotProduct, mulVec]
  have hquad : ∀ t : ℝ,
      residualCurvDet KgDetg Q (fun i => U11 i + t * e i) U12 (fun i => U22 i + t * e i) =
        -(Q i₀ i₀) * t ^ 2 -
          (vecInner (Q.mulVec U11) e + vecInner (Q.mulVec U22) e) * t +
          residualCurvDet KgDetg Q U11 U12 U22 := by
    intro t
    have hU11 : (fun i => U11 i + t * e i) = U11 + t • e := by ext i; simp
    have hU22 : (fun i => U22 i + t * e i) = U22 + t • e := by ext i; simp
    rw [hU11, hU22]
    unfold residualCurvDet
    simp only [vecInner_eq_dotProduct, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hsym_dot e U22, hee]
    ring
  refine ⟨hquad, ?_⟩
  set c0 : ℝ := residualCurvDet KgDetg Q U11 U12 U22
  set c1 : ℝ := vecInner (Q.mulVec U11) e + vecInner (Q.mulVec U22) e
  set a : ℝ := Q i₀ i₀
  have ha : 0 < a := posDef_diag_pos hQ i₀
  let T : ℝ := (|c0| + |c1| + 1) / a + 1
  have hT_pos : 0 < T := by
    have hnum : 0 < |c0| + |c1| + 1 := by positivity
    have hdiv : 0 < (|c0| + |c1| + 1) / a := div_pos hnum ha
    linarith
  refine ⟨T, hT_pos, ?_⟩
  intro t ht
  rw [hquad t]
  have hnum : 0 < |c0| + |c1| + 1 := by positivity
  have hdiv : 0 < (|c0| + |c1| + 1) / a := div_pos hnum ha
  have ht1 : 1 ≤ t := by linarith
  have ht_gt : (|c0| + |c1| + 1) / a < t := by linarith
  have hat : |c0| + |c1| + 1 < a * t := by
    have := (div_lt_iff₀ ha).mp ht_gt
    linarith
  have hc0 : c0 ≤ |c0| := le_abs_self c0
  have hc1 : -c1 ≤ |c1| := neg_le_abs c1
  have hat2 : (|c0| + |c1| + 1) * t < a * t ^ 2 := by nlinarith
  have hlin : c0 - c1 * t ≤ |c0| + |c1| * t := by nlinarith
  have hstep : |c0| + |c1| * t < (|c0| + |c1| + 1) * t := by
    nlinarith [abs_nonneg c0, abs_nonneg c1]
  linarith

end SurfaceEmbed5D.Core
