-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.GaussFormula
public import SurfaceEmbedding.Defs.Tensors

@[expose] public section

/-!
# Quadratic forms of metric matrices in normal coordinates
-/

namespace SurfaceEmbedding.Compression

open Set Topology Filter Matrix
open scoped ContDiff

/-- The quadratic form of a matrix. -/
noncomputable def qf (A : Matrix (Fin 2) (Fin 2) ℝ) (v : E 2) : ℝ :=
  ∑ i, ∑ j, A i j * (v i * v j)

lemma inner_eq (v w : E 2) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma norm_sq_eq (v : E 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring

lemma qf_one (v : E 2) : qf 1 v = ‖v‖ ^ 2 := by
  rw [norm_sq_eq]
  simp [qf, Fin.sum_univ_two]
  ring

lemma qf_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (v : E 2) : qf (c • A) v = c * qf A v := by
  simp only [qf, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  ring

lemma qf_inducedMat {n : ℕ} (Φ : E 2 → E n) (x v : E 2) :
    qf (inducedMat Φ x) v = ‖fderiv ℝ Φ x v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fderiv_eq_pdv]
  simp only [qf, Fin.sum_univ_two, inducedMat_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

lemma qf_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) {v : E 2} (hv : v ≠ 0) : 0 < qf A v := by
  have h1 : (v : Fin 2 → ℝ) ≠ 0 := fun h => hv (by ext i; exact congrFun h i)
  have h2 := hA.dotProduct_mulVec_pos h1
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two] at h2
  simp only [qf, Fin.sum_univ_two]
  linarith

lemma symm_of_posDef {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) : A 1 0 = A 0 1 := by
  simpa using hA.isHermitian.apply 0 1

/-- The difference of a metric matrix and an induced matrix is positive definite, if the map is strictly
short. -/
lemma posDef_sub {n : ℕ} {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) {Φ : E 2 → E n} {x : E 2}
    (h : ∀ v, v ≠ 0 → ‖fderiv ℝ Φ x v‖ ^ 2 < qf A v) : (A - inducedMat Φ x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j => ?_) fun c hc => ?_
  · have h1 := hA.isHermitian.apply i j
    simp only [star_trivial] at h1 ⊢
    rw [Matrix.sub_apply, Matrix.sub_apply, h1, inducedMat_apply, inducedMat_apply,
      real_inner_comm]
  · have h1 : (WithLp.toLp 2 c : E 2) ≠ 0 := fun h0 => hc (by
      ext i
      exact congrArg (fun w : E 2 => w i) h0)
    have h2 := h _ h1
    rw [← qf_inducedMat] at h2
    simp only [qf, Fin.sum_univ_two] at h2
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.sub_apply]
    linarith

/-- If `x` is an eigenvector with eigenvalue `1`, the form splits on `x` and its complement. -/
lemma qf_split {A : Matrix (Fin 2) (Fin 2) ℝ} (hs : A 1 0 = A 0 1) {x z : E 2}
    (hx : ∀ i, ∑ j, A i j * x j = x i) (hz : inner ℝ x z = 0) (a b : ℝ) :
    qf A (a • x + b • z) = a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * qf A z := by
  have h0 := hx 0
  have h1 := hx 1
  rw [inner_eq] at hz
  rw [norm_sq_eq]
  simp only [Fin.sum_univ_two, hs] at h0 h1
  simp only [qf, Fin.sum_univ_two, hs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (a ^ 2 * x 0 + 2 * a * b * z 0) * h0 + (a ^ 2 * x 1 + 2 * a * b * z 1) * h1 +
    2 * a * b * hz

/-- The comparison of two forms along the derivative of the radial contraction. -/
lemma qf_compress {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A 1 0 = A 0 1) (hB : B 1 0 = B 0 1)
    {x : E 2} (hx : x ≠ 0) (hAx : ∀ i, ∑ j, A i j * x j = x i) (hBx : ∀ i, ∑ j, B i j * x j = x i)
    {m c : ℝ} (hc : 0 ≤ c) (hcm : c ≤ m) (hm : m ≤ 1) (h : ∀ z, m ^ 2 * qf B z ≤ qf A z) (v : E 2) :
    qf B (m • v - (c * (inner ℝ x v / ‖x‖ ^ 2)) • x) ≤ qf A v := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  set a : ℝ := inner ℝ x v / ‖x‖ ^ 2 with ha
  set z : E 2 := v - a • x with hz
  have hxz : inner ℝ x z = 0 := by
    rw [hz, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ha]
    field_simp
    ring
  have h1 : v = a • x + (1 : ℝ) • z := by rw [hz]; module
  have h2 : m • v - (c * a) • x = ((m - c) * a) • x + m • z := by rw [hz]; module
  rw [h2, qf_split hB hBx hxz]
  conv_rhs => rw [h1, qf_split hA hAx hxz]
  have h3 : (m - c) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h4 : 0 ≤ a ^ 2 * ‖x‖ ^ 2 := by positivity
  nlinarith [h z, mul_le_mul_of_nonneg_right h3 h4]

lemma abs_mul_le (v : E 2) (i j : Fin 2) : |v i * v j| ≤ ‖v‖ ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le v j) (abs_nonneg _) (norm_nonneg _)

/-- The forms depend on the point in a Lipschitz way on a smaller closed ball. -/
lemma exists_form_bound {R r : ℝ} {G : E 2 → Matrix (Fin 2) (Fin 2) ℝ} (hG : IsNormalMat R G)
    (hrR : r < R) : ∃ C, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall (0 : E 2) r,
      ∀ y ∈ Metric.closedBall (0 : E 2) r, ∀ v,
        |qf (G x) v - qf (G y) v| ≤ C * ‖x - y‖ * ‖v‖ ^ 2 := by
  have h1 : ∀ i j, ∃ K, LipschitzOnWith K (fun x => G x i j) (Metric.closedBall (0 : E 2) r) :=
    fun i j => ((hG.smooth i j).mono (Metric.closedBall_subset_ball hrR)).exists_lipschitzOnWith
      (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  choose K hK using h1
  refine ⟨∑ i, ∑ j, (K i j : ℝ), by positivity, fun x hx y hy v => ?_⟩
  have h2 : qf (G x) v - qf (G y) v = ∑ i, ∑ j, (G x i j - G y i j) * (v i * v j) := by
    simp only [qf, ← Finset.sum_sub_distrib, sub_mul]
  rw [h2, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  refine mul_le_mul ?_ (abs_mul_le v i j) (abs_nonneg _) (by positivity)
  have h3 := (hK i j).dist_le_mul x hx y hy
  rwa [Real.dist_eq, dist_eq_norm] at h3

end SurfaceEmbedding.Compression
