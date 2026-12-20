-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbed5D.Defs.Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit Embedding of the Klein Bottle in `ℝ⁴` with Global Unit Normal

Unconditional proof of the explicit Wu--Peng (Lemma 4.2) Klein bottle embedding used in
Corollary 1.3:
1. `klein_bottle_well_defined_and_injective`: Strict radial margin `1 < 3 + kleinA u v`
   and complete characterization `kleinMap p.1 p.2 = kleinMap q.1 q.2 ↔ kleinEquiv p q`.
2. `klein_bottle_immersion_and_normal`: Everywhere nonvanishing 3D cross product
   `cross3 (kleinMap3_u u v) (kleinMap3_v u v) ≠ 0` (via the uniform bound `≥ 31 / 64`)
   and `α • kleinMap_u u v + β • kleinMap_v u v ≠ e4` (so the normal projection of `e₄`
   is nowhere zero, giving a global unit normal and vanishing normal Euler number `e = 0`).
-/

namespace SurfaceEmbed5D.Core

open scoped BigOperators Matrix

private theorem kleinA_sq_add_kleinB_sq (u v : ℝ) :
    kleinA u v ^ 2 + kleinB u v ^ 2 = Real.sin v ^ 2 + Real.sin (2 * v) ^ 2 := by
  unfold kleinA kleinB
  have h1 := Real.cos_sq_add_sin_sq (u / 2)
  nlinarith

/-- Strict radial bound `1 < 3 + kleinA u v` everywhere (since `kleinA² ≤ 2 < 4`). -/
theorem one_lt_three_add_kleinA (u v : ℝ) : 1 < 3 + kleinA u v := by
  have hsq := kleinA_sq_add_kleinB_sq u v
  have hs1 : Real.sin v ^ 2 ≤ 1 := by
    have := Real.cos_sq_add_sin_sq v
    nlinarith [sq_nonneg (Real.cos v)]
  have hs2 : Real.sin (2 * v) ^ 2 ≤ 1 := by
    have := Real.cos_sq_add_sin_sq (2 * v)
    nlinarith [sq_nonneg (Real.cos (2 * v))]
  have ha2 : kleinA u v ^ 2 ≤ 2 := by nlinarith [sq_nonneg (kleinB u v)]
  nlinarith

private theorem neg_one_zpow_even {k : ℤ} (hk : Even k) : (-1 : ℝ) ^ k = 1 := by
  rcases hk with ⟨j, rfl⟩
  rw [show j + j = 2 * j by ring, zpow_mul]
  norm_num

private theorem neg_one_zpow_odd {k : ℤ} (hk : ¬ Even k) : (-1 : ℝ) ^ k = -1 := by
  obtain ⟨j, rfl⟩ := Int.not_even_iff_odd.mp hk
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
  norm_num

private theorem neg_one_zpow_sq (k : ℤ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  by_cases hk : Even k
  · rw [neg_one_zpow_even hk]; norm_num
  · rw [neg_one_zpow_odd hk]; norm_num

private theorem cos_add_int_mul_pi (x : ℝ) (k : ℤ) :
    Real.cos (x + (k : ℝ) * Real.pi) = (-1 : ℝ) ^ k * Real.cos x := by
  by_cases hk : Even k
  · have hpow := neg_one_zpow_even hk
    rcases hk with ⟨j, hj⟩
    have h1 : (k : ℝ) * Real.pi = (j : ℝ) * (2 * Real.pi) := by
      rw [hj]; push_cast; ring
    rw [h1, Real.cos_add_int_mul_two_pi, hpow, one_mul]
  · have hpow := neg_one_zpow_odd hk
    obtain ⟨j, hj⟩ := Int.not_even_iff_odd.mp hk
    have h1 : x + (k : ℝ) * Real.pi = (x + Real.pi) + (j : ℝ) * (2 * Real.pi) := by
      rw [hj]; push_cast; ring
    rw [h1, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, hpow]
    ring

private theorem sin_add_int_mul_pi (x : ℝ) (k : ℤ) :
    Real.sin (x + (k : ℝ) * Real.pi) = (-1 : ℝ) ^ k * Real.sin x := by
  by_cases hk : Even k
  · have hpow := neg_one_zpow_even hk
    rcases hk with ⟨j, hj⟩
    have h1 : (k : ℝ) * Real.pi = (j : ℝ) * (2 * Real.pi) := by
      rw [hj]; push_cast; ring
    rw [h1, Real.sin_add_int_mul_two_pi, hpow, one_mul]
  · have hpow := neg_one_zpow_odd hk
    obtain ⟨j, hj⟩ := Int.not_even_iff_odd.mp hk
    have h1 : x + (k : ℝ) * Real.pi = (x + Real.pi) + (j : ℝ) * (2 * Real.pi) := by
      rw [hj]; push_cast; ring
    rw [h1, Real.sin_add_int_mul_two_pi, Real.sin_add_pi, hpow]
    ring

private theorem sin_neg_one_zpow_mul (k : ℤ) (v : ℝ) :
    Real.sin ((-1 : ℝ) ^ k * v) = (-1 : ℝ) ^ k * Real.sin v := by
  by_cases hk : Even k
  · rw [neg_one_zpow_even hk]; simp
  · rw [neg_one_zpow_odd hk]; simp

private theorem cos_neg_one_zpow_mul (k : ℤ) (v : ℝ) :
    Real.cos ((-1 : ℝ) ^ k * v) = Real.cos v := by
  by_cases hk : Even k
  · rw [neg_one_zpow_even hk]; simp
  · rw [neg_one_zpow_odd hk]; simp

private theorem exists_int_two_pi_of_cos_sin_eq {x y : ℝ}
    (hc : Real.cos x = Real.cos y) (hs : Real.sin x = Real.sin y) :
    ∃ k : ℤ, y = x + 2 * Real.pi * (k : ℝ) := by
  have h1 : Real.cos (y - x) = 1 := by
    rw [Real.cos_sub, hc, hs]
    have := Real.cos_sq_add_sin_sq y
    linarith
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (y - x)).mp h1
  exact ⟨k, by linarith⟩

/-- Corollary 1.3 (explicit Wu–Peng Klein bottle embedding — quotient injectivity):
The explicit map `((3 + a) cos u, (3 + a) sin u, b, cos v)` satisfies `3 + a > 1` everywhere
and descends injectively to the Klein bottle quotient `(u + 2π, v) ~ (u, -v)`, `(u, v + 2π) ~ (u, v)`. -/
theorem klein_bottle_well_defined_and_injective :
    (∀ u v : ℝ, 1 < 3 + kleinA u v) ∧
    (∀ p q : ℝ × ℝ, kleinMap p.1 p.2 = kleinMap q.1 q.2 ↔ kleinEquiv p q) := by
  refine ⟨one_lt_three_add_kleinA, fun p q => ⟨?_, ?_⟩⟩
  · intro heq
    have h0 : (3 + kleinA p.1 p.2) * Real.cos p.1 = (3 + kleinA q.1 q.2) * Real.cos q.1 := by
      simpa [kleinMap] using congrFun heq 0
    have h1 : (3 + kleinA p.1 p.2) * Real.sin p.1 = (3 + kleinA q.1 q.2) * Real.sin q.1 := by
      simpa [kleinMap] using congrFun heq 1
    have h2 : kleinB p.1 p.2 = kleinB q.1 q.2 := by
      simpa [kleinMap] using congrFun heq 2
    have h3 : Real.cos p.2 = Real.cos q.2 := by
      simpa [kleinMap] using congrFun heq 3
    have hr1 : 0 < 3 + kleinA p.1 p.2 := by linarith [one_lt_three_add_kleinA p.1 p.2]
    have hr2 : 0 < 3 + kleinA q.1 q.2 := by linarith [one_lt_three_add_kleinA q.1 q.2]
    have hr_sq : (3 + kleinA p.1 p.2) ^ 2 = (3 + kleinA q.1 q.2) ^ 2 := by
      have hc1 := Real.cos_sq_add_sin_sq p.1
      have hc2 := Real.cos_sq_add_sin_sq q.1
      linear_combination
        ((3 + kleinA p.1 p.2) * Real.cos p.1 + (3 + kleinA q.1 q.2) * Real.cos q.1) * h0 +
        ((3 + kleinA p.1 p.2) * Real.sin p.1 + (3 + kleinA q.1 q.2) * Real.sin q.1) * h1 -
        (3 + kleinA p.1 p.2) ^ 2 * hc1 +
        (3 + kleinA q.1 q.2) ^ 2 * hc2
    have ha : kleinA p.1 p.2 = kleinA q.1 q.2 := by nlinarith
    have hcos_u : Real.cos p.1 = Real.cos q.1 := by
      rw [ha] at h0
      exact mul_left_cancel₀ (ne_of_gt hr2) h0
    have hsin_u : Real.sin p.1 = Real.sin q.1 := by
      rw [ha] at h1
      exact mul_left_cancel₀ (ne_of_gt hr2) h1
    obtain ⟨k, hk⟩ := exists_int_two_pi_of_cos_sin_eq hcos_u hsin_u
    have hhalf : q.1 / 2 = p.1 / 2 + (k : ℝ) * Real.pi := by linarith
    have hcos_half : Real.cos (q.1 / 2) = (-1 : ℝ) ^ k * Real.cos (p.1 / 2) := by
      rw [hhalf, cos_add_int_mul_pi]
    have hsin_half : Real.sin (q.1 / 2) = (-1 : ℝ) ^ k * Real.sin (p.1 / 2) := by
      rw [hhalf, sin_add_int_mul_pi]
    have hrec1 : Real.cos (p.1 / 2) * kleinA p.1 p.2 + Real.sin (p.1 / 2) * kleinB p.1 p.2 =
        Real.sin p.2 := by
      unfold kleinA kleinB
      have hp := Real.cos_sq_add_sin_sq (p.1 / 2)
      linear_combination Real.sin p.2 * hp
    have hrec2 : Real.cos (q.1 / 2) * kleinA q.1 q.2 + Real.sin (q.1 / 2) * kleinB q.1 q.2 =
        Real.sin q.2 := by
      unfold kleinA kleinB
      have hp := Real.cos_sq_add_sin_sq (q.1 / 2)
      linear_combination Real.sin q.2 * hp
    have hsin_v : Real.sin ((-1 : ℝ) ^ k * p.2) = Real.sin q.2 := by
      rw [sin_neg_one_zpow_mul, ← hrec2, hcos_half, hsin_half, ← ha, ← h2]
      linear_combination -((-1 : ℝ) ^ k) * hrec1
    have hcos_v : Real.cos ((-1 : ℝ) ^ k * p.2) = Real.cos q.2 := by
      rw [cos_neg_one_zpow_mul, h3]
    obtain ⟨m, hm⟩ := exists_int_two_pi_of_cos_sin_eq hcos_v hsin_v
    exact ⟨k, m, hk, hm⟩
  · rintro ⟨k, m, hu, hv⟩
    have hs2 : ((-1 : ℝ) ^ k) ^ 2 = 1 := neg_one_zpow_sq k
    have hhalf : q.1 / 2 = p.1 / 2 + (k : ℝ) * Real.pi := by linarith
    have hcos_half : Real.cos (q.1 / 2) = (-1 : ℝ) ^ k * Real.cos (p.1 / 2) := by
      rw [hhalf, cos_add_int_mul_pi]
    have hsin_half : Real.sin (q.1 / 2) = (-1 : ℝ) ^ k * Real.sin (p.1 / 2) := by
      rw [hhalf, sin_add_int_mul_pi]
    have hu' : q.1 = p.1 + (k : ℝ) * (2 * Real.pi) := by linarith
    have hv' : q.2 = (-1 : ℝ) ^ k * p.2 + (m : ℝ) * (2 * Real.pi) := by linarith
    have hcos_u : Real.cos q.1 = Real.cos p.1 := by
      rw [hu', Real.cos_add_int_mul_two_pi]
    have hsin_u : Real.sin q.1 = Real.sin p.1 := by
      rw [hu', Real.sin_add_int_mul_two_pi]
    have hsin_v : Real.sin q.2 = (-1 : ℝ) ^ k * Real.sin p.2 := by
      rw [hv', Real.sin_add_int_mul_two_pi, sin_neg_one_zpow_mul]
    have hsin_2v : Real.sin (2 * q.2) = (-1 : ℝ) ^ k * Real.sin (2 * p.2) := by
      have h2 : 2 * q.2 = (-1 : ℝ) ^ k * (2 * p.2) + ((2 * m : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; linarith
      rw [h2, Real.sin_add_int_mul_two_pi, sin_neg_one_zpow_mul]
    have hcos_v : Real.cos q.2 = Real.cos p.2 := by
      rw [hv', Real.cos_add_int_mul_two_pi, cos_neg_one_zpow_mul]
    have ha : kleinA q.1 q.2 = kleinA p.1 p.2 := by
      unfold kleinA
      rw [hcos_half, hsin_half, hsin_v, hsin_2v]
      linear_combination (Real.cos (p.1 / 2) * Real.sin p.2 -
        Real.sin (p.1 / 2) * Real.sin (2 * p.2)) * hs2
    have hb : kleinB q.1 q.2 = kleinB p.1 p.2 := by
      unfold kleinB
      rw [hcos_half, hsin_half, hsin_v, hsin_2v]
      linear_combination (Real.sin (p.1 / 2) * Real.sin p.2 +
        Real.cos (p.1 / 2) * Real.sin (2 * p.2)) * hs2
    ext i
    fin_cases i <;> simp [kleinMap, ha, hb, hcos_u, hsin_u, hcos_v]

private theorem figure_eight_speed_sq_ge (v : ℝ) :
    (31 / 64 : ℝ) ≤ Real.cos v ^ 2 + 4 * Real.cos (2 * v) ^ 2 := by
  rw [Real.cos_two_mul v]
  nlinarith [sq_nonneg (4 * Real.cos v ^ 2 - 15 / 8)]

private theorem kleinA_v_sq_add_kleinB_v_sq (u v : ℝ) :
    kleinA_v u v ^ 2 + kleinB_v u v ^ 2 = Real.cos v ^ 2 + 4 * Real.cos (2 * v) ^ 2 := by
  unfold kleinA_v kleinB_v
  have h1 := Real.cos_sq_add_sin_sq (u / 2)
  nlinarith

/-- Uniform positive lower bound `‖∂_u K₃ × ∂_v K₃‖² ≥ 31 / 64 > 0`. -/
theorem kleinMap3_cross_normSq_ge (u v : ℝ) :
    (31 / 64 : ℝ) ≤ vecNormSq (cross3 (kleinMap3_u u v) (kleinMap3_v u v)) := by
  have hexact :
      vecNormSq (cross3 (kleinMap3_u u v) (kleinMap3_v u v)) =
        (3 + kleinA u v) ^ 2 * (kleinA_v u v ^ 2 + kleinB_v u v ^ 2) +
        (kleinB_u u v * kleinA_v u v - kleinA_u u v * kleinB_v u v) ^ 2 := by
    simp only [vecNormSq, vecInner, Fin.sum_univ_three, cross3, kleinMap3_u, kleinMap3_v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have htrig := Real.cos_sq_add_sin_sq u
    have hdiff :
        ((kleinA_u u v * Real.sin u + (3 + kleinA u v) * Real.cos u) * kleinB_v u v -
          kleinB_u u v * (kleinA_v u v * Real.sin u)) *
        ((kleinA_u u v * Real.sin u + (3 + kleinA u v) * Real.cos u) * kleinB_v u v -
          kleinB_u u v * (kleinA_v u v * Real.sin u)) +
        (kleinB_u u v * (kleinA_v u v * Real.cos u) -
          (kleinA_u u v * Real.cos u - (3 + kleinA u v) * Real.sin u) * kleinB_v u v) *
        (kleinB_u u v * (kleinA_v u v * Real.cos u) -
          (kleinA_u u v * Real.cos u - (3 + kleinA u v) * Real.sin u) * kleinB_v u v) +
        ((kleinA_u u v * Real.cos u - (3 + kleinA u v) * Real.sin u) *
            (kleinA_v u v * Real.sin u) -
          (kleinA_u u v * Real.sin u + (3 + kleinA u v) * Real.cos u) *
            (kleinA_v u v * Real.cos u)) *
        ((kleinA_u u v * Real.cos u - (3 + kleinA u v) * Real.sin u) *
            (kleinA_v u v * Real.sin u) -
          (kleinA_u u v * Real.sin u + (3 + kleinA u v) * Real.cos u) *
            (kleinA_v u v * Real.cos u)) -
        ((3 + kleinA u v) ^ 2 * (kleinA_v u v ^ 2 + kleinB_v u v ^ 2) +
          (kleinB_u u v * kleinA_v u v - kleinA_u u v * kleinB_v u v) ^ 2) =
        (Real.cos u ^ 2 + Real.sin u ^ 2 - 1) *
          (((3 + kleinA u v) * kleinB_v u v) ^ 2 +
           (kleinB_u u v * kleinA_v u v - kleinA_u u v * kleinB_v u v) ^ 2 +
           ((3 + kleinA u v) * kleinA_v u v) ^ 2 * (Real.cos u ^ 2 + Real.sin u ^ 2 + 1)) := by
      ring
    rw [htrig] at hdiff
    linarith
  rw [hexact, kleinA_v_sq_add_kleinB_v_sq]
  have hr : 1 ≤ 3 + kleinA u v := le_of_lt (one_lt_three_add_kleinA u v)
  have hsp : (31 / 64 : ℝ) ≤ Real.cos v ^ 2 + 4 * Real.cos (2 * v) ^ 2 :=
    figure_eight_speed_sq_ge v
  have hsq : 0 ≤ (kleinB_u u v * kleinA_v u v - kleinA_u u v * kleinB_v u v) ^ 2 := sq_nonneg _
  nlinarith

/-- Derivative verification: `kleinMap_u` and `kleinMap_v` are the exact partial derivatives
of `kleinMap`. -/
private theorem hasDerivAt_kleinA_u (u v : ℝ) :
    HasDerivAt (fun t => kleinA t v) (kleinA_u u v) u := by
  unfold kleinA kleinA_u
  have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2 : ℝ) u := by
    simpa using (hasDerivAt_id u).div_const 2
  have h1 : HasDerivAt (fun t => Real.cos (t / 2) * Real.sin v)
      ((-Real.sin (u / 2) * (1 / 2)) * Real.sin v) u :=
    hhalf.cos.mul_const (Real.sin v)
  have h2 : HasDerivAt (fun t => Real.sin (t / 2) * Real.sin (2 * v))
      ((Real.cos (u / 2) * (1 / 2)) * Real.sin (2 * v)) u :=
    hhalf.sin.mul_const (Real.sin (2 * v))
  convert h1.sub h2 using 1
  ring

private theorem hasDerivAt_kleinB_u (u v : ℝ) :
    HasDerivAt (fun t => kleinB t v) (kleinB_u u v) u := by
  unfold kleinB kleinB_u
  have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2 : ℝ) u := by
    simpa using (hasDerivAt_id u).div_const 2
  have h1 : HasDerivAt (fun t => Real.sin (t / 2) * Real.sin v)
      ((Real.cos (u / 2) * (1 / 2)) * Real.sin v) u :=
    hhalf.sin.mul_const (Real.sin v)
  have h2 : HasDerivAt (fun t => Real.cos (t / 2) * Real.sin (2 * v))
      ((-Real.sin (u / 2) * (1 / 2)) * Real.sin (2 * v)) u :=
    hhalf.cos.mul_const (Real.sin (2 * v))
  convert h1.add h2 using 1
  ring

private theorem hasDerivAt_kleinA_v (u v : ℝ) :
    HasDerivAt (fun s => kleinA u s) (kleinA_v u v) v := by
  unfold kleinA kleinA_v
  have h2s : HasDerivAt (fun s : ℝ => 2 * s) 2 v := by
    simpa using (hasDerivAt_id v).const_mul 2
  have h1 : HasDerivAt (fun s => Real.cos (u / 2) * Real.sin s)
      (Real.cos (u / 2) * Real.cos v) v :=
    (Real.hasDerivAt_sin v).const_mul (Real.cos (u / 2))
  have h2 : HasDerivAt (fun s => Real.sin (u / 2) * Real.sin (2 * s))
      (Real.sin (u / 2) * (Real.cos (2 * v) * 2)) v :=
    ((Real.hasDerivAt_sin (2 * v)).comp v h2s).const_mul (Real.sin (u / 2))
  convert h1.sub h2 using 1
  ring

private theorem hasDerivAt_kleinB_v (u v : ℝ) :
    HasDerivAt (fun s => kleinB u s) (kleinB_v u v) v := by
  unfold kleinB kleinB_v
  have h2s : HasDerivAt (fun s : ℝ => 2 * s) 2 v := by
    simpa using (hasDerivAt_id v).const_mul 2
  have h1 : HasDerivAt (fun s => Real.sin (u / 2) * Real.sin s)
      (Real.sin (u / 2) * Real.cos v) v :=
    (Real.hasDerivAt_sin v).const_mul (Real.sin (u / 2))
  have h2 : HasDerivAt (fun s => Real.cos (u / 2) * Real.sin (2 * s))
      (Real.cos (u / 2) * (Real.cos (2 * v) * 2)) v :=
    ((Real.hasDerivAt_sin (2 * v)).comp v h2s).const_mul (Real.cos (u / 2))
  convert h1.add h2 using 1
  ring

/-- Corollary 1.3 (explicit Wu–Peng Klein bottle embedding — 3D immersion and global normal):
The first three coordinates have everywhere nonvanishing cross product `∂_u K₃ × ∂_v K₃ ≠ 0`,
and the fourth coordinate vector `e₄` never lies in the tangent plane of `kleinMap` (so its
normal projection is nowhere zero, giving `e = 0`). -/
theorem klein_bottle_immersion_and_normal :
    (∀ u v : ℝ, cross3 (kleinMap3_u u v) (kleinMap3_v u v) ≠ 0) ∧
    (∀ u v α β : ℝ, α • kleinMap_u u v + β • kleinMap_v u v ≠ e4) := by
  have hcross_ne : ∀ u v : ℝ, cross3 (kleinMap3_u u v) (kleinMap3_v u v) ≠ 0 := by
    intro u v h0
    have hge := kleinMap3_cross_normSq_ge u v
    rw [h0] at hge
    simp [vecNormSq, vecInner] at hge
    linarith
  refine ⟨hcross_ne, ?_⟩
  intro u v α β h
  have h0 : α * kleinMap3_u u v 0 + β * kleinMap3_v u v 0 = 0 := by
    simpa [kleinMap_u, kleinMap_v, kleinMap3_u, kleinMap3_v, e4] using congrFun h 0
  have h1 : α * kleinMap3_u u v 1 + β * kleinMap3_v u v 1 = 0 := by
    simpa [kleinMap_u, kleinMap_v, kleinMap3_u, kleinMap3_v, e4] using congrFun h 1
  have h2 : α * kleinMap3_u u v 2 + β * kleinMap3_v u v 2 = 0 := by
    simpa [kleinMap_u, kleinMap_v, kleinMap3_u, kleinMap3_v, e4] using congrFun h 2
  have h3 : β * (-Real.sin v) = 1 := by
    simpa [kleinMap_u, kleinMap_v, e4] using congrFun h 3
  have hβ : β ≠ 0 := by
    intro hβ0; rw [hβ0, zero_mul] at h3; norm_num at h3
  have hcross0 : cross3 (kleinMap3_u u v) (kleinMap3_v u v) = 0 := by
    ext j
    fin_cases j
    · show kleinMap3_u u v 1 * kleinMap3_v u v 2 - kleinMap3_u u v 2 * kleinMap3_v u v 1 = 0
      apply mul_left_cancel₀ hβ
      linear_combination (kleinMap3_u u v 1) * h2 - (kleinMap3_u u v 2) * h1
    · show kleinMap3_u u v 2 * kleinMap3_v u v 0 - kleinMap3_u u v 0 * kleinMap3_v u v 2 = 0
      apply mul_left_cancel₀ hβ
      linear_combination (kleinMap3_u u v 2) * h0 - (kleinMap3_u u v 0) * h2
    · show kleinMap3_u u v 0 * kleinMap3_v u v 1 - kleinMap3_u u v 1 * kleinMap3_v u v 0 = 0
      apply mul_left_cancel₀ hβ
      linear_combination (kleinMap3_u u v 0) * h1 - (kleinMap3_u u v 1) * h0
  exact hcross_ne u v hcross0

end SurfaceEmbed5D.Core
