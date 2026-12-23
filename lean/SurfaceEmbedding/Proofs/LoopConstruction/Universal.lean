-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LoopConstruction.Phase

@[expose] public section

/-!
# An explicit family of loops on circles in the plane

For a mean value `ζ`, an amplitude `a` and an angle `h` let `R = √(|ζ|² + a²)` and
`w = R + e^{-ih} ζ + i √2 a cos t`. The loop `U = R e^{ih} w / w̄` runs on the circle of radius `R`, and
its mean with respect to the density `|w|² / (2 R Re w)` is `ζ`.
-/

namespace SurfaceEmbedding.LoopConstruction

open Set Topology Filter Complex
open scoped ContDiff Real ComplexConjugate

/-- The parameters: mean value, amplitude and angle. -/
abbrev Par := ℂ × ℝ × ℝ

/-- The radius of the circle. -/
noncomputable def rad (p : Par) : ℝ := √(p.1.re ^ 2 + p.1.im ^ 2 + p.2.1 ^ 2)

/-- The rotation by an angle. -/
noncomputable def rot (h : ℝ) : ℂ := exp (h * I)

/-- The mean value in the rotated frame. -/
noncomputable def turned (p : Par) : ℂ := rot (-p.2.2) * p.1

/-- The real part of `w`. -/
noncomputable def lift (p : Par) : ℝ := rad p + (turned p).re

/-- The parameters for which the loop is defined. -/
def dom : Set Par := {p | 0 < rad p ∧ 0 < lift p}

/-- The number `w`. -/
noncomputable def wv (p : Par) (t : ℝ) : ℂ := rad p + turned p + (√2 * p.2.1 * Real.cos t : ℝ) * I

/-- The loop before the change of the phase. -/
noncomputable def circ (p : Par) (t : ℝ) : ℂ := rad p * rot p.2.2 * wv p t * (conj (wv p t))⁻¹

/-- The change of the phase. -/
noncomputable def phase (q : Par × ℝ) : ℝ :=
  q.2 + (2 * √2 * q.1.2.1 * (turned q.1).im * Real.sin q.2 +
    q.1.2.1 ^ 2 * (Real.sin q.2 * Real.cos q.2)) * (2 * rad q.1 * lift q.1)⁻¹

/-- The density, which is the derivative of the phase. -/
noncomputable def dens (p : Par) (t : ℝ) : ℝ := normSq (wv p t) * (2 * rad p * lift p)⁻¹

section Algebra

variable {p : Par} {t : ℝ}

lemma rot_mul_neg (h : ℝ) : rot h * rot (-h) = 1 := by
  rw [rot, rot, ← exp_add]
  simp

lemma norm_rot (h : ℝ) : ‖rot h‖ = 1 := norm_exp_ofReal_mul_I h

lemma rot_ne_zero (h : ℝ) : rot h ≠ 0 := exp_ne_zero _

lemma rot_mul_turned (p : Par) : rot p.2.2 * turned p = p.1 := by
  rw [turned, ← mul_assoc, rot_mul_neg, one_mul]

lemma rad_sq (p : Par) : rad p ^ 2 = p.1.re ^ 2 + p.1.im ^ 2 + p.2.1 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma normSq_turned (p : Par) : (turned p).re ^ 2 + (turned p).im ^ 2 = p.1.re ^ 2 + p.1.im ^ 2 := by
  have h1 : normSq (turned p) = normSq p.1 := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, turned, norm_mul, norm_rot, one_mul]
  rw [normSq_apply, normSq_apply] at h1
  linarith

lemma wv_re (p : Par) (t : ℝ) : (wv p t).re = lift p := by
  simp [wv, lift]

lemma wv_im (p : Par) (t : ℝ) : (wv p t).im = (turned p).im + √2 * p.2.1 * Real.cos t := by
  simp [wv, -ofReal_cos]

lemma wv_ne_zero (hp : p ∈ dom) (t : ℝ) : wv p t ≠ 0 := fun h0 => by
  have h1 := wv_re p t
  rw [h0, zero_re] at h1
  exact hp.2.ne h1

lemma conj_wv_ne_zero (hp : p ∈ dom) (t : ℝ) : conj (wv p t) ≠ 0 :=
  (map_ne_zero _).2 (wv_ne_zero hp t)

lemma norm_circ (hp : p ∈ dom) (t : ℝ) : ‖circ p t‖ = rad p := by
  have h1 : ‖wv p t‖ ≠ 0 := norm_ne_zero_iff.2 (wv_ne_zero hp t)
  rw [circ, norm_mul, norm_mul, norm_mul, norm_inv, norm_conj, norm_rot, mul_one, mul_assoc,
    mul_inv_cancel₀ h1, mul_one, norm_real, Real.norm_of_nonneg hp.1.le]

lemma dens_pos (hp : p ∈ dom) (t : ℝ) : 0 < dens p t :=
  mul_pos (normSq_pos.2 (wv_ne_zero hp t)) (inv_pos.2 (mul_pos (mul_pos two_pos hp.1) hp.2))

lemma sqrt_two_sq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)

/-- The square of the constant part of `w`. -/
lemma const_sq (p : Par) :
    (rad p + turned p) ^ 2 - (p.2.1 : ℂ) ^ 2 = 2 * lift p * turned p := by
  have h2 := rad_sq p
  rw [← normSq_turned p] at h2
  apply Complex.ext
  · simp [lift, sq] at h2 ⊢
    linarith
  · simp [lift, sq]
    ring

lemma circ_of_zero (hp : p ∈ dom) (ha : p.2.1 = 0) (t : ℝ) : circ p t = p.1 := by
  have h1 : wv p t = rad p + turned p := by simp [wv, ha]
  have h2 : (rad p : ℂ) * (rad p + turned p) = turned p * conj (rad p + turned p : ℂ) := by
    have h3 := rad_sq p
    rw [← normSq_turned p, ha] at h3
    apply Complex.ext
    · simp [sq] at h3 ⊢
      linarith
    · simp
      ring
  have h3 : conj (rad p + turned p : ℂ) ≠ 0 := h1 ▸ conj_wv_ne_zero hp t
  rw [circ, h1, mul_right_comm (rad p : ℂ), h2, ← rot_mul_turned p]
  field_simp

/-- The density times the loop is a polynomial in `cos t`. -/
lemma dens_smul_circ (hp : p ∈ dom) (t : ℝ) :
    dens p t • circ p t = rot p.2.2 * (2 * lift p : ℂ)⁻¹ * wv p t ^ 2 := by
  have h1 : (rad p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.1.ne'
  have h2 : (lift p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.2.ne'
  have h3 := conj_wv_ne_zero hp t
  rw [real_smul, dens, circ]
  push_cast
  rw [← mul_conj]
  field_simp

/-- The loop satisfies an equation that is linear in the exponential of the angle. -/
lemma circ_relation (hp : p ∈ dom) (t : ℝ) :
    circ p t * (rad p + rot p.2.2 * conj p.1 - (√2 * p.2.1 * Real.cos t : ℝ) * I) =
      rad p * (rot p.2.2 * rad p + p.1 + rot p.2.2 * ((√2 * p.2.1 * Real.cos t : ℝ) * I)) := by
  have h1 : conj (wv p t) = rad p + rot p.2.2 * conj p.1 - (√2 * p.2.1 * Real.cos t : ℝ) * I := by
    have h2 : conj (rot (-p.2.2)) = rot p.2.2 := by
      rw [rot, rot, ← exp_conj]
      simp
    simp only [wv, turned, map_add, map_mul, conj_ofReal, conj_I, h2]
    ring
  have h3 : rot p.2.2 * wv p t =
      rot p.2.2 * rad p + p.1 + rot p.2.2 * ((√2 * p.2.1 * Real.cos t : ℝ) * I) := by
    rw [wv, mul_add, mul_add, rot_mul_turned]
  rw [← h1, ← h3, circ, inv_mul_cancel_right₀ (conj_wv_ne_zero hp t), mul_assoc]

end Algebra

section Calculus

variable {p : Par}

lemma hasDerivAt_phase (hp : p ∈ dom) (t : ℝ) : HasDerivAt (fun s => phase (p, s)) (dens p t) t := by
  have h1 : HasDerivAt (fun s => phase (p, s)) (1 + (2 * √2 * p.2.1 * (turned p).im * Real.cos t +
      p.2.1 ^ 2 * (Real.cos t * Real.cos t + Real.sin t * (-Real.sin t))) *
        (2 * rad p * lift p)⁻¹) t :=
    (hasDerivAt_id t).fun_add (((((Real.hasDerivAt_sin t).const_mul
      (2 * √2 * p.2.1 * (turned p).im)).fun_add
        (((Real.hasDerivAt_sin t).fun_mul (Real.hasDerivAt_cos t)).const_mul (p.2.1 ^ 2))).mul_const
          (2 * rad p * lift p)⁻¹))
  convert h1 using 1
  have h2 : 2 * rad p * lift p ≠ 0 := (mul_pos (mul_pos two_pos hp.1) hp.2).ne'
  have h3 := rad_sq p
  rw [← normSq_turned p] at h3
  have h4 := Real.sin_sq_add_cos_sq t
  have h5 : normSq (wv p t) = 2 * rad p * lift p +
      (2 * √2 * p.2.1 * (turned p).im * Real.cos t +
        p.2.1 ^ 2 * (Real.cos t * Real.cos t + Real.sin t * (-Real.sin t))) := by
    rw [normSq_apply, wv_re, wv_im, lift]
    linear_combination (-1) * h3 + p.2.1 ^ 2 * h4 + p.2.1 ^ 2 * Real.cos t ^ 2 * sqrt_two_sq
  rw [dens, h5, add_mul, mul_inv_cancel₀ h2]

lemma phase_add (p : Par) (t : ℝ) : phase (p, t + 2 * π) = phase (p, t) + 2 * π := by
  simp only [phase, Real.sin_add_two_pi, Real.cos_add_two_pi]
  ring

lemma circ_add (p : Par) (t : ℝ) : circ p (t + 2 * π) = circ p t := by
  simp only [circ, wv, Real.cos_add_two_pi]

/-- The mean of the loop with respect to the density. -/
lemma integral_dens_smul_circ (hp : p ∈ dom) :
    ∫ t in (0 : ℝ)..(2 * π), dens p t • circ p t = (2 * π : ℝ) • p.1 := by
  have h1 : (lift p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.2.ne'
  let c : ℂ := rad p + turned p
  let k : ℂ := rot p.2.2 * (2 * lift p : ℂ)⁻¹
  let G : ℝ → ℂ := fun t => k * (c ^ 2 * t + 2 * c * I * (√2 * p.2.1 : ℝ) * (Real.sin t : ℝ) -
    (p.2.1 : ℂ) ^ 2 * (t + (Real.sin t * Real.cos t : ℝ)))
  have h2 : ∀ t ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt G (dens p t • circ p t) t := by
    intro t _
    have d1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have d2 : HasDerivAt (fun s : ℝ => ((Real.sin s : ℝ) : ℂ)) (Real.cos t : ℝ) t :=
      (Real.hasDerivAt_sin t).ofReal_comp
    have d3 : HasDerivAt (fun s : ℝ => ((Real.sin s * Real.cos s : ℝ) : ℂ))
        (Real.cos t * Real.cos t + Real.sin t * (-Real.sin t) : ℝ) t :=
      ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).ofReal_comp
    have d4 := (((d1.const_mul (c ^ 2)).add (d2.const_mul (2 * c * I * (√2 * p.2.1 : ℝ)))).sub
      ((d1.add d3).const_mul ((p.2.1 : ℂ) ^ 2))).const_mul k
    convert d4 using 1
    rw [dens_smul_circ hp]
    have h3 : wv p t = c + (√2 * p.2.1 * Real.cos t : ℝ) * I := rfl
    have h4 : ((Real.sin t : ℝ) : ℂ) ^ 2 + ((Real.cos t : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq t
    have h5 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by exact_mod_cast sqrt_two_sq
    rw [h3]
    push_cast at h4 h5 ⊢
    linear_combination (-k) * (p.2.1 : ℂ) ^ 2 * h4 -
      k * (p.2.1 : ℂ) ^ 2 * (Complex.cos t) ^ 2 * h5 +
      k * (√2 : ℂ) ^ 2 * (p.2.1 : ℂ) ^ 2 * (Complex.cos t) ^ 2 * I_sq
  have h6 : Continuous fun t => dens p t • circ p t := by
    have h7 : (fun t => dens p t • circ p t) = fun t =>
        rot p.2.2 * (2 * lift p : ℂ)⁻¹ * wv p t ^ 2 := funext fun t => dens_smul_circ hp t
    rw [h7]
    unfold wv
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2 (h6.intervalIntegrable _ _)]
  have h8 := const_sq p
  have h9 := rot_mul_turned p
  simp only [G, k, c, Real.sin_two_pi, Real.sin_zero, zero_mul, ofReal_zero, mul_zero, add_zero,
    sub_zero, real_smul]
  field_simp
  linear_combination rot p.2.2 * h8 + (2 * lift p) * h9

end Calculus

end SurfaceEmbedding.LoopConstruction
