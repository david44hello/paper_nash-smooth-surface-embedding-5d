-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Loops

@[expose] public section

/-!
# Algebra of the second form at a crossing

The part of a vector orthogonal to two independent vectors is written with their Gram matrix. A vector
valued quadratic form with coefficients `R, Z, A` is evaluated on two vectors `(b, c)` and `(b', c')` of the
plane, and the crossing test is estimated from below.
-/

namespace SurfaceEmbedding.CrossingControl

open Set Topology Filter
open scoped ContDiff

section Projection

/-- The Gram determinant of two vectors. -/
noncomputable def gramDet (X Y : E 4) : ℝ :=
  inner ℝ X X * inner ℝ Y Y - inner ℝ X Y * inner ℝ X Y

/-- The part of `w` orthogonal to `X` and `Y`. -/
noncomputable def nproj (X Y w : E 4) : E 4 :=
  w - (((inner ℝ Y Y * inner ℝ X w - inner ℝ X Y * inner ℝ Y w) / gramDet X Y) • X +
    ((inner ℝ X X * inner ℝ Y w - inner ℝ X Y * inner ℝ X w) / gramDet X Y) • Y)

variable {X Y : E 4}

theorem inner_left_nproj (h : gramDet X Y ≠ 0) (w : E 4) : inner ℝ X (nproj X Y w) = 0 := by
  simp only [nproj, inner_sub_right, inner_add_right, real_inner_smul_right]
  field_simp
  simp only [gramDet]
  ring

theorem inner_right_nproj (h : gramDet X Y ≠ 0) (w : E 4) : inner ℝ Y (nproj X Y w) = 0 := by
  simp only [nproj, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_comm X Y]
  field_simp
  simp only [gramDet]
  ring

theorem mem_span_orthogonal {w : E 4} (h1 : inner ℝ X w = 0) (h2 : inner ℝ Y w = 0) :
    w ∈ (Submodule.span ℝ {X, Y})ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2]
  simp

theorem starProjection_eq_nproj (h : gramDet X Y ≠ 0) (w : E 4) :
    (Submodule.span ℝ {X, Y})ᗮ.starProjection w = nproj X Y w := by
  refine Submodule.eq_starProjection_of_mem_orthogonal'
    (z := ((inner ℝ Y Y * inner ℝ X w - inner ℝ X Y * inner ℝ Y w) / gramDet X Y) • X +
      ((inner ℝ X X * inner ℝ Y w - inner ℝ X Y * inner ℝ X w) / gramDet X Y) • Y)
    (mem_span_orthogonal (inner_left_nproj h w) (inner_right_nproj h w)) ?_ (sub_add_cancel _ _).symm
  rw [Submodule.orthogonal_orthogonal]
  exact Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩

/-- A vector orthogonal to both vectors is its own projection. -/
theorem nproj_eq_self {w : E 4} (h1 : inner ℝ X w = 0) (h2 : inner ℝ Y w = 0) : nproj X Y w = w := by
  simp [nproj, h1, h2]

/-- Independent vectors have a nonzero Gram determinant. -/
theorem gramDet_pos (h : LinearIndependent ℝ ![X, Y]) : 0 < gramDet X Y := by
  have h1 := (Matrix.posDef_gram_of_linearIndependent h).det_pos
  rw [Matrix.det_fin_two] at h1
  simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    real_inner_comm X Y] at h1
  exact h1

variable {α : Type*} {l : Filter α}

theorem tendsto_gramDet {X' Y' : α → E 4} (hX : Tendsto X' l (𝓝 X)) (hY : Tendsto Y' l (𝓝 Y)) :
    Tendsto (fun a => gramDet (X' a) (Y' a)) l (𝓝 (gramDet X Y)) :=
  ((hX.inner hX).mul (hY.inner hY)).sub ((hX.inner hY).mul (hX.inner hY))

theorem tendsto_nproj {X' Y' W' : α → E 4} {w : E 4} (h : gramDet X Y ≠ 0) (hX : Tendsto X' l (𝓝 X))
    (hY : Tendsto Y' l (𝓝 Y)) (hW : Tendsto W' l (𝓝 w)) :
    Tendsto (fun a => nproj (X' a) (Y' a) (W' a)) l (𝓝 (nproj X Y w)) := by
  have hd := tendsto_gramDet hX hY
  refine hW.sub (Tendsto.add (Tendsto.smul (Tendsto.div ?_ hd h) hX)
    (Tendsto.smul (Tendsto.div ?_ hd h) hY))
  · exact ((hY.inner hY).mul (hX.inner hW)).sub ((hX.inner hY).mul (hY.inner hW))
  · exact ((hX.inner hX).mul (hY.inner hW)).sub ((hX.inner hY).mul (hX.inner hW))

theorem nproj_smul (t : ℝ) (w : E 4) : nproj X Y (t • w) = t • nproj X Y w := by
  simp only [nproj, real_inner_smul_right, smul_sub, smul_add, smul_smul]
  congr 3
  · ring
  · ring

theorem contDiffAt_nproj {f g k : E 2 → E 4} {x : E 2} (h : gramDet (f x) (g x) ≠ 0)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hk : ContDiffAt ℝ ∞ k x) :
    ContDiffAt ℝ ∞ (fun y => nproj (f y) (g y) (k y)) x := by
  have hd : ContDiffAt ℝ ∞ (fun y => gramDet (f y) (g y)) x :=
    ((hf.inner ℝ hf).mul (hg.inner ℝ hg)).sub ((hf.inner ℝ hg).mul (hf.inner ℝ hg))
  refine hk.sub (ContDiffAt.add (ContDiffAt.smul (ContDiffAt.div ?_ hd h) hf)
    (ContDiffAt.smul (ContDiffAt.div ?_ hd h) hg))
  · exact ((hg.inner ℝ hg).mul (hf.inner ℝ hk)).sub ((hf.inner ℝ hg).mul (hg.inner ℝ hk))
  · exact ((hf.inner ℝ hf).mul (hg.inner ℝ hk)).sub ((hf.inner ℝ hg).mul (hf.inner ℝ hk))

end Projection

section Forms

/-- The value of a symmetric form with coefficients `R, Z, A` on the vectors `(b, c)` and `(b', c')`. -/
noncomputable def form (R Z A : E 4) (b c b' c' : ℝ) : E 4 :=
  (b * b') • R + (b * c' + c * b') • Z + (c * c') • A

/-- The crossing test for the pure vectors `A`, `A'` and the mixed vector `Z`. -/
noncomputable def crossVal (A A' Z : E 4) : ℝ :=
  inner ℝ A A' - ‖Z - inner ℝ Z (‖A‖⁻¹ • A) • (‖A‖⁻¹ • A)‖ ^ 2

variable {R Z A : E 4}

theorem crossVal_eq {A A' Z : E 4} (hA : A ≠ 0) :
    crossVal A A' Z = inner ℝ A A' - ‖Z‖ ^ 2 + (inner ℝ Z A) ^ 2 / ‖A‖ ^ 2 := by
  have hn : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
  have h1 : ‖Z - inner ℝ Z (‖A‖⁻¹ • A) • (‖A‖⁻¹ • A)‖ ^ 2 =
      ‖Z‖ ^ 2 - (inner ℝ Z A) ^ 2 / ‖A‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right, norm_smul, norm_smul,
      mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, norm_inv, norm_norm]
    field_simp
    ring
  rw [crossVal, h1]
  ring

/-- The Gauss combination of two pure vectors and the mixed vector. -/
theorem form_gauss (R Z A : E 4) (b c b' c' : ℝ) :
    inner ℝ (form R Z A b c b c) (form R Z A b' c' b' c') - ‖form R Z A b c b' c'‖ ^ 2 =
      (b * c' - c * b') ^ 2 * (inner ℝ R A - ‖Z‖ ^ 2) := by
  simp only [form, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm Z R, real_inner_comm A R,
    real_inner_comm A Z]
  ring

theorem form_mixed (R Z A : E 4) (b c b' c' : ℝ) :
    b • form R Z A b c b' c' =
      b' • form R Z A b c b c + (b * c' - c * b') • (b • Z + c • A) := by
  simp only [form]
  module

theorem inner_form_pure (R Z A : E 4) (b c : ℝ) :
    inner ℝ (form R Z A b c b c) A =
      b ^ 2 * inner ℝ R A + 2 * b * c * inner ℝ Z A + c ^ 2 * ‖A‖ ^ 2 := by
  simp only [form, ← real_inner_self_eq_norm_sq, inner_add_left, real_inner_smul_left]
  ring

/-- The crossing test is positive when the pure vector is long. -/
theorem crossVal_form_pos {b c b' c' : ℝ} (hb : b ≠ 0)
    (h : |b * c' - c * b'| * (‖b • Z + c • A‖ + |b| * (1 + |inner ℝ R A - ‖Z‖ ^ 2|)) <
      |b'| * ‖form R Z A b c b c‖) :
    0 < crossVal (form R Z A b c b c) (form R Z A b' c' b' c') (form R Z A b c b' c') := by
  set k := inner ℝ R A - ‖Z‖ ^ 2 with hk
  set w := b * c' - c * b' with hw
  set Q := b • Z + c • A
  have hform := form_mixed R Z A b c b' c'
  have hgauss := form_gauss R Z A b c b' c'
  rw [← hw] at hform
  rw [← hk, ← hw] at hgauss
  set P := form R Z A b c b c
  set P' := form R Z A b' c' b' c'
  set Y := form R Z A b c b' c'
  have hb' : 0 < |b| := abs_pos.mpr hb
  have h0 : 0 ≤ |w| * (‖Q‖ + |b| * (1 + |k|)) := by positivity
  have hP : 0 < ‖P‖ := by
    by_contra hcon
    have : ‖P‖ = 0 := le_antisymm (not_lt.mp hcon) (norm_nonneg _)
    rw [this, mul_zero] at h
    exact absurd h (not_lt.mpr h0)
  rw [crossVal_eq (norm_pos_iff.mp hP), hgauss]
  have h1 : b * inner ℝ Y P = b' * ‖P‖ ^ 2 + w * inner ℝ Q P := by
    have h2 : inner ℝ (b • Y) P = inner ℝ (b' • P + w • Q) P := by rw [hform]
    rwa [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h2
  have h3 : |w * inner ℝ Q P| ≤ |w| * (‖Q‖ * ‖P‖) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  have h4 : |b'| * ‖P‖ ^ 2 ≤ |b| * |inner ℝ Y P| + |w| * (‖Q‖ * ‖P‖) := by
    calc |b'| * ‖P‖ ^ 2 = |b * inner ℝ Y P - w * inner ℝ Q P| := by
          rw [h1, add_sub_cancel_right, abs_mul, abs_of_nonneg (sq_nonneg ‖P‖)]
      _ ≤ |b * inner ℝ Y P| + |w * inner ℝ Q P| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul]; gcongr
  have h5 : |w| * (1 + |k|) * ‖P‖ < |inner ℝ Y P| := by
    have h6 := mul_lt_mul_of_pos_right h hP
    have h7 : |b| * (|w| * (1 + |k|) * ‖P‖) < |b| * |inner ℝ Y P| := by nlinarith
    exact lt_of_mul_lt_mul_left h7 hb'.le
  have h8 : (|w| * (1 + |k|)) ^ 2 < inner ℝ Y P ^ 2 / ‖P‖ ^ 2 := by
    rw [lt_div_iff₀ (by positivity), ← mul_pow, ← sq_abs (inner ℝ Y P)]
    exact pow_lt_pow_left₀ h5 (by positivity) two_ne_zero
  have h9 : -(w ^ 2 * k) ≤ (|w| * (1 + |k|)) ^ 2 := by
    rw [mul_pow, sq_abs]
    have : -k ≤ (1 + |k|) ^ 2 := by nlinarith [neg_abs_le k, abs_nonneg k]
    nlinarith [sq_nonneg w]
  linarith

end Forms

/-- The size of the cross term that makes the crossing test positive at a turn. All constants are fixed
before the loop. -/
theorem turn_inequality {c₀ K₀ m B N S D k b c b' c' : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hc₀ : 0 < c₀)
    (hK : 0 ≤ K₀) (hN : K₀ + 2 * c₀ * B ^ 3 / m ^ 3 * (1 + (2 * c₀ + 1 + K₀)) + 1 < N) (hS : 0 < S)
    (hS' : S ≤ c₀) (hD : |D| ≤ c₀) (hk : |k| ≤ K₀) (hb : m ≤ |b|) (hb' : m ≤ |b'|) (hbB : |b| ≤ B)
    (hcB : |c| ≤ B) (hbB' : |b'| ≤ B) (hcB' : |c'| ≤ B) :
    |b * c' - c * b'| * (|b| * (|D| + N) + |c| * S + |b| * (1 + |k|)) <
      |b'| * (b ^ 2 * (k + N ^ 2) / S) := by
  set q := 2 * c₀ * B ^ 3 / m ^ 3 with hq
  set r := 2 * c₀ + 1 + K₀ with hr
  have hq0 : 0 ≤ q := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hN1 : 1 ≤ N := by nlinarith [mul_nonneg hq0 (add_nonneg zero_le_one hr0)]
  have h1 : K₀ + q * (N + r) < N ^ 2 := by
    have h2 : 0 < (N - (K₀ + q * (1 + r) + 1)) * N := mul_pos (sub_pos.mpr hN) (by linarith)
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hN1), mul_nonneg (mul_nonneg hq0 hr0) (sub_nonneg.mpr hN1)]
  have h3 : |b * c' - c * b'| ≤ 2 * B ^ 2 := by
    calc |b * c' - c * b'| ≤ |b * c'| + |c * b'| := abs_sub _ _
      _ = |b| * |c'| + |c| * |b'| := by rw [abs_mul, abs_mul]
      _ ≤ B * B + B * B := by gcongr
      _ = _ := by ring
  have h4 : |b| * (|D| + N) + |c| * S + |b| * (1 + |k|) ≤ B * (N + r) := by
    calc _ ≤ B * (c₀ + N) + B * c₀ + B * (1 + K₀) := by gcongr
      _ = B * (N + r) := by rw [hr]; ring
  have h5 : N ^ 2 - K₀ ≤ k + N ^ 2 := by linarith [neg_le_of_abs_le hk]
  have h6 : 0 < N ^ 2 - K₀ := by
    have : 0 ≤ q * (N + r) := by positivity
    linarith
  have h7 : m ^ 2 ≤ b ^ 2 := by rw [← sq_abs b]; gcongr
  have h5' : 0 ≤ k + N ^ 2 := h6.le.trans h5
  have h8 : m ^ 3 * (N ^ 2 - K₀) / c₀ ≤ |b'| * (b ^ 2 * (k + N ^ 2) / S) := by
    calc m ^ 3 * (N ^ 2 - K₀) / c₀ = m * (m ^ 2 * (N ^ 2 - K₀) / c₀) := by ring
      _ ≤ |b'| * (b ^ 2 * (k + N ^ 2) / S) := by
          have h6' := mul_nonneg (sq_nonneg b) h5'
          gcongr
  have h9 : 2 * B ^ 2 * (B * (N + r)) < m ^ 3 * (N ^ 2 - K₀) / c₀ := by
    rw [lt_div_iff₀ hc₀]
    have h10 : m ^ 3 * (q * (N + r)) < m ^ 3 * (N ^ 2 - K₀) := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      linarith
    have h11 : m ^ 3 * q = 2 * c₀ * B ^ 3 := by
      rw [hq]
      field_simp
    calc 2 * B ^ 2 * (B * (N + r)) * c₀ = 2 * c₀ * B ^ 3 * (N + r) := by ring
      _ = m ^ 3 * (q * (N + r)) := by rw [← h11]; ring
      _ < _ := h10
  calc _ ≤ 2 * B ^ 2 * (B * (N + r)) := by gcongr
    _ < _ := h9
    _ ≤ _ := h8

end SurfaceEmbedding.CrossingControl
