-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# The complex structure of an oriented normal plane in `ℝ⁴`

For two independent vectors `a`, `b` of `ℝ⁴` the plane orthogonal to them carries the rotation `J` by
a right angle for which `(a, b, v, J v)` is positively oriented. So complex numbers act on this plane.
All formulas are polynomials in the coordinates, up to one square root.
-/

namespace SurfaceEmbedding.NormalFields

open scoped ContDiff ComplexConjugate

theorem inner_four (x y : E 4) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, mul_comm]

/-- The triple product: `⟨cross a b c, w⟩ = det (a, b, c, w)`. -/
noncomputable def cross (a b c : E 4) : E 4 := WithLp.toLp 2
  ![-(a 1 * b 2 - a 2 * b 1) * c 3 + (a 1 * b 3 - a 3 * b 1) * c 2 - (a 2 * b 3 - a 3 * b 2) * c 1,
    (a 0 * b 2 - a 2 * b 0) * c 3 - (a 0 * b 3 - a 3 * b 0) * c 2 + (a 2 * b 3 - a 3 * b 2) * c 0,
    -(a 0 * b 1 - a 1 * b 0) * c 3 + (a 0 * b 3 - a 3 * b 0) * c 1 - (a 1 * b 3 - a 3 * b 1) * c 0,
    (a 0 * b 1 - a 1 * b 0) * c 2 - (a 0 * b 2 - a 2 * b 0) * c 1 + (a 1 * b 2 - a 2 * b 1) * c 0]

section Cross

variable (a b c d w : E 4)

theorem cross_zero : cross a b c 0 = -(a 1 * b 2 - a 2 * b 1) * c 3 +
    (a 1 * b 3 - a 3 * b 1) * c 2 - (a 2 * b 3 - a 3 * b 2) * c 1 := rfl

theorem cross_one : cross a b c 1 = (a 0 * b 2 - a 2 * b 0) * c 3 -
    (a 0 * b 3 - a 3 * b 0) * c 2 + (a 2 * b 3 - a 3 * b 2) * c 0 := rfl

theorem cross_two : cross a b c 2 = -(a 0 * b 1 - a 1 * b 0) * c 3 +
    (a 0 * b 3 - a 3 * b 0) * c 1 - (a 1 * b 3 - a 3 * b 1) * c 0 := rfl

theorem cross_three : cross a b c 3 = (a 0 * b 1 - a 1 * b 0) * c 2 -
    (a 0 * b 2 - a 2 * b 0) * c 1 + (a 1 * b 2 - a 2 * b 1) * c 0 := rfl

/-- The determinant of four vectors of `ℝ⁴`. -/
theorem det_rows : Matrix.det (Matrix.of fun i j : Fin 4 => (![a, b, c, d] i) j) =
    inner ℝ (cross a b c) d := by
  rw [inner_four, cross_zero, cross_one, cross_two, cross_three]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem inner_cross_left : inner ℝ a (cross a b c) = 0 := by
  rw [inner_four, cross_zero, cross_one, cross_two, cross_three]
  ring

theorem inner_cross_mid : inner ℝ b (cross a b c) = 0 := by
  rw [inner_four, cross_zero, cross_one, cross_two, cross_three]
  ring

theorem inner_cross_skew : inner ℝ (cross a b c) d = -inner ℝ c (cross a b d) := by
  simp only [inner_four, cross_zero, cross_one, cross_two, cross_three]
  ring

theorem cross_add : cross a b (c + d) = cross a b c + cross a b d := by
  ext i
  fin_cases i <;> simp [cross_zero, cross_one, cross_two, cross_three] <;> ring

theorem cross_smul (t : ℝ) : cross a b (t • c) = t • cross a b c := by
  ext i
  fin_cases i <;> simp [cross_zero, cross_one, cross_two, cross_three] <;> ring

/-- The Gram determinant of two vectors. -/
noncomputable def gramDet : ℝ := inner ℝ a a * inner ℝ b b - inner ℝ a b ^ 2

theorem cross_cross : cross a b (cross a b c) = -gramDet a b • c +
    (inner ℝ b b * inner ℝ a c - inner ℝ a b * inner ℝ b c) • a +
    (inner ℝ a a * inner ℝ b c - inner ℝ a b * inner ℝ a c) • b := by
  simp only [gramDet, inner_four]
  ext i
  fin_cases i <;> simp [cross_zero, cross_one, cross_two, cross_three] <;> ring

/-- A change of the basis of the tangent plane multiplies the triple product by the determinant. -/
theorem cross_change (p q r s : ℝ) :
    cross (p • a + q • b) (r • a + s • b) c = (p * s - q * r) • cross a b c := by
  ext i
  fin_cases i <;> simp [cross_zero, cross_one, cross_two, cross_three] <;> ring

theorem gramDet_change (p q r s : ℝ) :
    gramDet (p • a + q • b) (r • a + s • b) = (p * s - q * r) ^ 2 * gramDet a b := by
  simp only [gramDet, inner_four]
  simp
  ring

/-- Product of two determinants whose first two rows agree, when the last two rows of the second are
orthogonal to the first two. -/
theorem det_mul_det {n m s₀ s₁ : E 4} (han : inner ℝ a n = 0) (hbn : inner ℝ b n = 0)
    (ham : inner ℝ a m = 0) (hbm : inner ℝ b m = 0) :
    inner ℝ (cross a b s₀) s₁ * inner ℝ (cross a b n) m =
      gramDet a b * (inner ℝ s₀ n * inner ℝ s₁ m - inner ℝ s₀ m * inner ℝ s₁ n) := by
  rw [← det_rows, ← det_rows, ← Matrix.det_transpose (Matrix.of fun i j : Fin 4 => (![a, b, n, m] i) j),
    ← Matrix.det_mul]
  have h1 : (Matrix.of fun i j : Fin 4 => (![a, b, s₀, s₁] i) j) *
      (Matrix.of fun i j : Fin 4 => (![a, b, n, m] i) j).transpose =
      Matrix.of ![![inner ℝ a a, inner ℝ a b, 0, 0], ![inner ℝ a b, inner ℝ b b, 0, 0],
        ![inner ℝ s₀ a, inner ℝ s₀ b, inner ℝ s₀ n, inner ℝ s₀ m],
        ![inner ℝ s₁ a, inner ℝ s₁ b, inner ℝ s₁ n, inner ℝ s₁ m]] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    have h2 : ∀ x y : E 4, x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 = inner ℝ x y :=
      fun x y => (inner_four x y).symm
    fin_cases i <;> fin_cases j <;>
      simp [h2, han, hbn, ham, hbm, real_inner_comm a b]
  rw [h1, gramDet]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

end Cross

/-- The rotation by a right angle in the plane orthogonal to `a` and `b`. -/
noncomputable def rot (a b v : E 4) : E 4 := (√(gramDet a b))⁻¹ • cross a b v

/-- The action of a complex number on the plane orthogonal to `a` and `b`. -/
noncomputable def act (a b : E 4) (z : ℂ) (v : E 4) : E 4 := z.re • v + z.im • rot a b v

section Act

variable {a b v n : E 4} {z w : ℂ}

theorem inner_left_rot : inner ℝ a (rot a b v) = 0 := by
  rw [rot, real_inner_smul_right, inner_cross_left, mul_zero]

theorem inner_right_rot : inner ℝ b (rot a b v) = 0 := by
  rw [rot, real_inner_smul_right, inner_cross_mid, mul_zero]

theorem inner_self_rot : inner ℝ v (rot a b v) = 0 := by
  have h1 := inner_cross_skew a b v v
  rw [real_inner_comm] at h1
  rw [rot, real_inner_smul_right, show inner ℝ v (cross a b v) = 0 by linarith, mul_zero]

theorem rot_rot (h : 0 < gramDet a b) (ha : inner ℝ a v = 0) (hb : inner ℝ b v = 0) :
    rot a b (rot a b v) = -v := by
  have h1 : √(gramDet a b) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  rw [rot, rot, cross_smul, cross_cross, ha, hb, smul_smul]
  simp only [mul_zero, sub_zero, zero_smul, add_zero, smul_smul]
  rw [show (√(gramDet a b))⁻¹ * (√(gramDet a b))⁻¹ * -gramDet a b = -1 by
    rw [← mul_inv, Real.mul_self_sqrt h.le, mul_neg, inv_mul_cancel₀ h.ne'], neg_one_smul]

theorem inner_rot_rot (h : 0 < gramDet a b) (ha : inner ℝ a v = 0) (hb : inner ℝ b v = 0) :
    inner ℝ (rot a b v) (rot a b v) = inner ℝ v v := by
  have h1 : inner ℝ (rot a b v) (rot a b v) = -inner ℝ v (rot a b (rot a b v)) := by
    simp only [rot, real_inner_smul_left, real_inner_smul_right, inner_cross_skew, cross_smul]
    ring
  rw [h1, rot_rot h ha hb, inner_neg_right, neg_neg]

theorem rot_add (a b v w : E 4) : rot a b (v + w) = rot a b v + rot a b w := by
  rw [rot, cross_add, smul_add, rot, rot]

theorem rot_smul (a b v : E 4) (t : ℝ) : rot a b (t • v) = t • rot a b v := by
  rw [rot, cross_smul, smul_comm, rot]

theorem act_zero (a b : E 4) (z : ℂ) : act a b z 0 = 0 := by
  have h1 : rot a b 0 = 0 := by simpa using rot_smul a b 0 0
  rw [act, h1, smul_zero, smul_zero, add_zero]

theorem inner_left_act (ha : inner ℝ a v = 0) : inner ℝ a (act a b z v) = 0 := by
  rw [act, inner_add_right, real_inner_smul_right, real_inner_smul_right, ha, inner_left_rot]
  simp

theorem inner_right_act (hb : inner ℝ b v = 0) : inner ℝ b (act a b z v) = 0 := by
  rw [act, inner_add_right, real_inner_smul_right, real_inner_smul_right, hb, inner_right_rot]
  simp

theorem act_one : act a b 1 v = v := by simp [act]

theorem act_mul (h : 0 < gramDet a b) (ha : inner ℝ a v = 0) (hb : inner ℝ b v = 0) :
    act a b (z * w) v = act a b z (act a b w v) := by
  simp only [act, rot_add, rot_smul, rot_rot h ha hb, Complex.mul_re, Complex.mul_im]
  module

theorem act_ne_zero (h : 0 < gramDet a b) (ha : inner ℝ a v = 0) (hb : inner ℝ b v = 0)
    (hz : z ≠ 0) (hv : v ≠ 0) : act a b z v ≠ 0 := by
  intro h0
  have h1 := act_mul (z := z⁻¹) (w := z) h ha hb
  rw [h0, inv_mul_cancel₀ hz, act_one, act_zero] at h1
  exact hv h1

/-- Reversing the orientation of the tangent plane conjugates the action. -/
theorem act_change {p q r s : ℝ} (h : p * s - q * r ≠ 0) :
    act (p • a + q • b) (r • a + s • b) z v =
      act a b (if 0 < p * s - q * r then z else conj z) v := by
  have h1 : rot (p • a + q • b) (r • a + s • b) v =
      ((|p * s - q * r|)⁻¹ * (p * s - q * r)) • rot a b v := by
    rw [rot, rot, cross_change, gramDet_change, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      mul_inv, smul_smul, smul_smul]
    congr 1
    ring
  rw [act, h1]
  split_ifs with h2
  · rw [abs_of_pos h2, inv_mul_cancel₀ h, one_smul, act]
  · have h3 : p * s - q * r < 0 := lt_of_le_of_ne (not_lt.1 h2) h
    rw [abs_of_neg h3, inv_neg, neg_mul, inv_mul_cancel₀ h, act, Complex.conj_re, Complex.conj_im]
    module

/-- The complex coordinate of `s` with respect to the vector `n`. -/
noncomputable def coor (a b n s : E 4) : ℂ :=
  ⟨inner ℝ s n / inner ℝ n n, inner ℝ s (rot a b n) / inner ℝ n n⟩

/-- Every vector orthogonal to `a` and `b` is a complex multiple of a given one. -/
theorem act_coor {s : E 4} (h : 0 < gramDet a b) (ha : inner ℝ a n = 0) (hb : inner ℝ b n = 0)
    (hn : n ≠ 0) (has : inner ℝ a s = 0) (hbs : inner ℝ b s = 0) :
    act a b (coor a b n s) n = s := by
  have hnn : inner ℝ n n ≠ 0 := fun h0 => hn (inner_self_eq_zero.1 h0)
  set m := rot a b n with hm
  have ham : inner ℝ a m = 0 := inner_left_rot
  have hbm : inner ℝ b m = 0 := inner_right_rot
  have hnm : inner ℝ n m = 0 := inner_self_rot
  have hmm : inner ℝ m m = inner ℝ n n := inner_rot_rot h ha hb
  set r := s - act a b (coor a b n s) n with hr
  have h1 : inner ℝ a r = 0 := by rw [hr, inner_sub_right, has, inner_left_act ha, sub_zero]
  have h2 : inner ℝ b r = 0 := by rw [hr, inner_sub_right, hbs, inner_right_act hb, sub_zero]
  have h3 : inner ℝ n r = 0 := by
    rw [hr, act, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      ← hm, hnm, coor, real_inner_comm]
    field_simp
    ring
  have h4 : inner ℝ m r = 0 := by
    rw [hr, act, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      ← hm, hmm, coor, real_inner_comm s m, real_inner_comm n m, hnm, ← hm]
    field_simp
    ring
  have h5 : Matrix.det (Matrix.of fun i j : Fin 4 => (![a, b, n, m] i) j) ≠ 0 := by
    rw [det_rows]
    have h6 : cross a b n = √(gramDet a b) • m := by
      rw [hm, rot, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]
    rw [h6, real_inner_smul_left, hmm]
    exact mul_ne_zero (Real.sqrt_pos.2 h).ne' hnn
  have h7 : (Matrix.of fun i j : Fin 4 => (![a, b, n, m] i) j).mulVec r = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    fin_cases i
    · simpa [inner_four] using h1
    · simpa [inner_four] using h2
    · simpa [inner_four] using h3
    · simpa [inner_four] using h4
  have h8 := Matrix.eq_zero_of_mulVec_eq_zero h5 h7
  have h9 : r = 0 := by
    ext i
    exact congrFun h8 i
  exact (sub_eq_zero.1 h9).symm

end Act

section SmoothAct

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b n s : V → E 4} {z : V → ℂ}
  {x : V}

theorem contDiffAt_coord {f : V → E 4} (hf : ContDiffAt ℝ ∞ f x) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => f y i) x := contDiffAt_euclidean.1 hf i

theorem contDiffAt_cross (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (hn : ContDiffAt ℝ ∞ n x) : ContDiffAt ℝ ∞ (fun y => cross (a y) (b y) (n y)) x := by
  have ha' := contDiffAt_coord ha
  have hb' := contDiffAt_coord hb
  have hn' := contDiffAt_coord hn
  have hm : ∀ i j, ContDiffAt ℝ ∞ (fun y => a y i * b y j - a y j * b y i) x := fun i j =>
    ((ha' i).mul (hb' j)).sub ((ha' j).mul (hb' i))
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact (((hm 1 2).neg.mul (hn' 3)).add ((hm 1 3).mul (hn' 2))).sub ((hm 2 3).mul (hn' 1))
  · exact (((hm 0 2).mul (hn' 3)).sub ((hm 0 3).mul (hn' 2))).add ((hm 2 3).mul (hn' 0))
  · exact (((hm 0 1).neg.mul (hn' 3)).add ((hm 0 3).mul (hn' 1))).sub ((hm 1 3).mul (hn' 0))
  · exact (((hm 0 1).mul (hn' 2)).sub ((hm 0 2).mul (hn' 1))).add ((hm 1 2).mul (hn' 0))

theorem contDiffAt_gramDet (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun y => gramDet (a y) (b y)) x :=
  ((ha.inner ℝ ha).mul (hb.inner ℝ hb)).sub ((ha.inner ℝ hb).pow 2)

theorem contDiffAt_rot (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (hn : ContDiffAt ℝ ∞ n x) (h : 0 < gramDet (a x) (b x)) :
    ContDiffAt ℝ ∞ (fun y => rot (a y) (b y) (n y)) x :=
  (((contDiffAt_gramDet ha hb).sqrt h.ne').inv (Real.sqrt_pos.2 h).ne').smul (contDiffAt_cross ha hb hn)

theorem contDiffAt_act (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (hz : ContDiffAt ℝ ∞ z x) (hn : ContDiffAt ℝ ∞ n x) (h : 0 < gramDet (a x) (b x)) :
    ContDiffAt ℝ ∞ (fun y => act (a y) (b y) (z y) (n y)) x :=
  ((Complex.reCLM.contDiff.contDiffAt.comp x hz).smul hn).add
    ((Complex.imCLM.contDiff.contDiffAt.comp x hz).smul (contDiffAt_rot ha hb hn h))

theorem contDiffAt_coor (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (hn : ContDiffAt ℝ ∞ n x) (hs : ContDiffAt ℝ ∞ s x) (h : 0 < gramDet (a x) (b x))
    (h0 : n x ≠ 0) : ContDiffAt ℝ ∞ (fun y => coor (a y) (b y) (n y) (s y)) x := by
  have hnn : inner ℝ (n x) (n x) ≠ 0 := fun h1 => h0 (inner_self_eq_zero.1 h1)
  have h1 := (hs.inner ℝ hn).div (hn.inner ℝ hn) hnn
  have h2 := (hs.inner ℝ (contDiffAt_rot ha hb hn h)).div (hn.inner ℝ hn) hnn
  have h3 := (Complex.ofRealCLM.contDiff.contDiffAt.comp x h1).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x h2).mul (contDiffAt_const (c := Complex.I)))
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  exact Complex.mk_eq_add_mul_I _ _

end SmoothAct

end SurfaceEmbedding.NormalFields
