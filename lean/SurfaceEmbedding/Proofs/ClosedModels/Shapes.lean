-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# Plane maps for the torus and the Klein bottle

Both have the form `((3 + a) cos u, (3 + a) sin u, b, d)`. The torus has `(a, b) = (cos v, sin v)`. For
the Klein bottle `(a, b)` is the figure eight `(sin v, sin 2v)` rotated by `u / 2`, and `d = cos v`.
-/

namespace SurfaceEmbedding.ClosedModels

open Set Topology
open scoped ContDiff

section Rotation

/-- The map `((3 + a) cos u, (3 + a) sin u, b, d)` of the plane. -/
noncomputable def rot (a b d : E 2 → ℝ) (x : E 2) : E 4 :=
  WithLp.toLp 2 ![(3 + a x) * Real.cos (x 0), (3 + a x) * Real.sin (x 0), b x, d x]

theorem contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ fun x : E 2 => x i :=
  contDiff_euclidean.1 contDiff_id i

theorem proj_eq (i : Fin 2) (w : E 2) : (EuclideanSpace.proj (𝕜 := ℝ) i : E 2 →L[ℝ] ℝ) w = w i := rfl

theorem hasFDerivAt_coord (i : Fin 2) (x : E 2) :
    HasFDerivAt (fun x : E 2 => x i) (EuclideanSpace.proj (𝕜 := ℝ) i : E 2 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : E 2 →L[ℝ] ℝ).hasFDerivAt

theorem fderiv_apply_coord {F : E 2 → E 4} {x : E 2} (hF : DifferentiableAt ℝ F x) (w : E 2)
    (i : Fin 4) : fderiv ℝ F x w i = fderiv ℝ (fun y => F y i) x w := by
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i : E 4 →L[ℝ] ℝ).hasFDerivAt.comp x
    hF.hasFDerivAt).fderiv
  exact (congrArg (fun L : E 2 →L[ℝ] ℝ => L w) h1).symm

variable {a b d : E 2 → ℝ}

theorem contDiff_rot (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (rot a b d) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.add ha).mul (Real.contDiff_cos.comp (contDiff_coord 0))
  · exact (contDiff_const.add ha).mul (Real.contDiff_sin.comp (contDiff_coord 0))
  · exact hb
  · exact hd

/-- The first three coordinates immerse if the curve `(a, b)` in the half plane immerses. -/
theorem rot_immersion (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hd : ContDiff ℝ ∞ d)
    (hpos : ∀ x, 0 < 3 + a x)
    (hab : ∀ x w : E 2, w 0 = 0 → fderiv ℝ a x w = 0 → fderiv ℝ b x w = 0 → w = 0) (x w : E 2)
    (h : ∀ i : Fin 3, fderiv ℝ (rot a b d) x w i.castSucc = 0) : w = 0 := by
  have hF : DifferentiableAt ℝ (rot a b d) x := (contDiff_rot ha hb hd).differentiable (by simp) x
  have hda : HasFDerivAt (fun y => 3 + a y) (fderiv ℝ a x) x :=
    ((ha.differentiable (by simp) x).hasFDerivAt).const_add 3
  have h0 : fderiv ℝ (fun y => (3 + a y) * Real.cos (y 0)) x w = 0 :=
    (fderiv_apply_coord hF w 0).symm.trans (h 0)
  have h1 : fderiv ℝ (fun y => (3 + a y) * Real.sin (y 0)) x w = 0 :=
    (fderiv_apply_coord hF w 1).symm.trans (h 1)
  have h2 : fderiv ℝ b x w = 0 := (fderiv_apply_coord hF w 2).symm.trans (h 2)
  rw [(hda.fun_mul (hasFDerivAt_coord 0 x).cos).fderiv] at h0
  rw [(hda.fun_mul (hasFDerivAt_coord 0 x).sin).fderiv] at h1
  simp only [add_apply, smul_apply, smul_eq_mul, proj_eq] at h0 h1
  have hs := Real.cos_sq_add_sin_sq (x 0)
  have h3 : fderiv ℝ a x w = 0 := by
    linear_combination Real.cos (x 0) * h0 + Real.sin (x 0) * h1 - fderiv ℝ a x w * hs
  have h4 : (3 + a x) * w 0 = 0 := by
    linear_combination Real.cos (x 0) * h1 - Real.sin (x 0) * h0 - (3 + a x) * w 0 * hs
  exact hab x w ((mul_eq_zero.1 h4).resolve_left (hpos x).ne') h3 h2

/-- Equal values of a rotated curve. -/
theorem rot_eq_iff (hpos : ∀ x, 0 < 3 + a x) (x y : E 2) : rot a b d x = rot a b d y ↔
    (Real.cos (x 0) = Real.cos (y 0) ∧ Real.sin (x 0) = Real.sin (y 0)) ∧
      a x = a y ∧ b x = b y ∧ d x = d y := by
  constructor
  · intro h
    have h0 : (3 + a x) * Real.cos (x 0) = (3 + a y) * Real.cos (y 0) :=
      congrArg (fun v : E 4 => v 0) h
    have h1 : (3 + a x) * Real.sin (x 0) = (3 + a y) * Real.sin (y 0) :=
      congrArg (fun v : E 4 => v 1) h
    have h2 : b x = b y := congrArg (fun v : E 4 => v 2) h
    have h3 : d x = d y := congrArg (fun v : E 4 => v 3) h
    have hx := hpos x
    have hy := hpos y
    have hsq : (3 + a x) ^ 2 = (3 + a y) ^ 2 := by
      linear_combination
        ((3 + a x) * Real.cos (x 0) + (3 + a y) * Real.cos (y 0)) * h0 +
        ((3 + a x) * Real.sin (x 0) + (3 + a y) * Real.sin (y 0)) * h1 -
        (3 + a x) ^ 2 * Real.cos_sq_add_sin_sq (x 0) +
        (3 + a y) ^ 2 * Real.cos_sq_add_sin_sq (y 0)
    have h4 : 3 + a x = 3 + a y := (sq_eq_sq₀ hx.le hy.le).1 hsq
    rw [h4] at h0 h1
    exact ⟨⟨mul_left_cancel₀ hy.ne' h0, mul_left_cancel₀ hy.ne' h1⟩, by linarith, h2, h3⟩
  · rintro ⟨⟨h0, h1⟩, h2, h3, h4⟩
    simp only [rot, h0, h1, h2, h3, h4]

end Rotation

section Angles

/-- Angles with equal cosine and sine differ by a multiple of `2π`. -/
theorem cos_sin_eq_iff (s t : ℝ) : (Real.cos s = Real.cos t ∧ Real.sin s = Real.sin t) ↔
    ∃ m : ℤ, t = s + 2 * Real.pi * m := by
  constructor
  · rintro ⟨hc, hs⟩
    have h1 : Real.cos (t - s) = 1 := by
      rw [Real.cos_sub, hc, hs]
      linarith [Real.cos_sq_add_sin_sq t]
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (t - s)).1 h1
    exact ⟨m, by linarith⟩
  · rintro ⟨m, rfl⟩
    have h1 : s + 2 * Real.pi * m = s + m * (2 * Real.pi) := by ring
    rw [h1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩

theorem neg_one_zpow_cases (m : ℤ) : (-1 : ℝ) ^ m = 1 ∨ (-1 : ℝ) ^ m = -1 :=
  (Int.even_or_odd m).imp Even.neg_one_zpow Odd.neg_one_zpow

theorem sin_sign_mul (m : ℤ) (v : ℝ) : Real.sin ((-1) ^ m * v) = (-1) ^ m * Real.sin v := by
  rcases neg_one_zpow_cases m with h | h <;> simp [h]

theorem cos_sign_mul (m : ℤ) (v : ℝ) : Real.cos ((-1) ^ m * v) = Real.cos v := by
  rcases neg_one_zpow_cases m with h | h <;> simp [h]

theorem sign_sq (m : ℤ) : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
  rcases neg_one_zpow_cases m with h | h <;> simp [h]

end Angles

section Torus

/-- The torus of revolution. -/
noncomputable def torusMap : E 2 → E 4 :=
  rot (fun x => Real.cos (x 1)) (fun x => Real.sin (x 1)) fun _ => 0

theorem torus_pos (x : E 2) : 0 < 3 + Real.cos (x 1) := by linarith [Real.neg_one_le_cos (x 1)]

theorem contDiff_torusMap : ContDiff ℝ ∞ torusMap :=
  contDiff_rot (Real.contDiff_cos.comp (contDiff_coord 1))
    (Real.contDiff_sin.comp (contDiff_coord 1)) contDiff_const

theorem torus_immersion (x w : E 2) (h : ∀ i : Fin 3, fderiv ℝ torusMap x w i.castSucc = 0) :
    w = 0 := by
  refine rot_immersion (Real.contDiff_cos.comp (contDiff_coord 1))
    (Real.contDiff_sin.comp (contDiff_coord 1)) contDiff_const torus_pos
    (fun x w h0 ha hb => ?_) x w h
  have h2 : fderiv ℝ (Real.cos ∘ fun x : E 2 => x 1) x = _ := (hasFDerivAt_coord 1 x).cos.fderiv
  have h3 : fderiv ℝ (Real.sin ∘ fun x : E 2 => x 1) x = _ := (hasFDerivAt_coord 1 x).sin.fderiv
  rw [h2] at ha
  rw [h3] at hb
  simp only [smul_apply, smul_eq_mul, proj_eq] at ha hb
  have h1 : w 1 = 0 := by
    linear_combination Real.cos (x 1) * hb - Real.sin (x 1) * ha -
      w 1 * Real.cos_sq_add_sin_sq (x 1)
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem torus_eq_iff (x y : E 2) : torusMap x = torusMap y ↔
    ∃ m n : ℤ, y 0 = x 0 + 2 * Real.pi * m ∧ y 1 = x 1 + 2 * Real.pi * n := by
  rw [torusMap, rot_eq_iff torus_pos, cos_sin_eq_iff]
  constructor
  · rintro ⟨⟨m, hm⟩, h1, h2, -⟩
    obtain ⟨n, hn⟩ := (cos_sin_eq_iff _ _).1 ⟨h1, h2⟩
    exact ⟨m, n, hm, hn⟩
  · rintro ⟨m, n, hm, hn⟩
    obtain ⟨h1, h2⟩ := (cos_sin_eq_iff _ _).2 ⟨n, hn⟩
    exact ⟨⟨m, hm⟩, h1, h2, rfl⟩

end Torus

section Klein

/-- The first coordinate of the figure eight `(sin v, sin 2v)` rotated by `u / 2`. -/
noncomputable def kleinA (x : E 2) : ℝ :=
  Real.cos (2⁻¹ * x 0) * Real.sin (x 1) - Real.sin (2⁻¹ * x 0) * Real.sin (2 * x 1)

/-- The second coordinate of the figure eight `(sin v, sin 2v)` rotated by `u / 2`. -/
noncomputable def kleinB (x : E 2) : ℝ :=
  Real.sin (2⁻¹ * x 0) * Real.sin (x 1) + Real.cos (2⁻¹ * x 0) * Real.sin (2 * x 1)

/-- The Klein bottle in `ℝ⁴`. -/
noncomputable def kleinMap : E 2 → E 4 := rot kleinA kleinB fun x => Real.cos (x 1)

theorem contDiff_kleinA : ContDiff ℝ ∞ kleinA :=
  ((Real.contDiff_cos.comp (contDiff_const.mul (contDiff_coord 0))).mul
    (Real.contDiff_sin.comp (contDiff_coord 1))).sub
    ((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_coord 0))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_coord 1))))

theorem contDiff_kleinB : ContDiff ℝ ∞ kleinB :=
  ((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_coord 0))).mul
    (Real.contDiff_sin.comp (contDiff_coord 1))).add
    ((Real.contDiff_cos.comp (contDiff_const.mul (contDiff_coord 0))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_coord 1))))

theorem contDiff_kleinMap : ContDiff ℝ ∞ kleinMap :=
  contDiff_rot contDiff_kleinA contDiff_kleinB (Real.contDiff_cos.comp (contDiff_coord 1))

theorem klein_pos (x : E 2) : 0 < 3 + kleinA x := by
  have h1 : kleinA x ^ 2 + kleinB x ^ 2 = Real.sin (x 1) ^ 2 + Real.sin (2 * x 1) ^ 2 := by
    unfold kleinA kleinB
    linear_combination (Real.sin (x 1) ^ 2 + Real.sin (2 * x 1) ^ 2) *
      Real.cos_sq_add_sin_sq (2⁻¹ * x 0)
  have h2 := Real.sin_sq_le_one (x 1)
  have h3 := Real.sin_sq_le_one (2 * x 1)
  nlinarith [sq_nonneg (kleinB x), sq_nonneg (kleinA x + 1)]

theorem fderiv_kleinA (x : E 2) {w : E 2} (h0 : w 0 = 0) : fderiv ℝ kleinA x w =
    (Real.cos (2⁻¹ * x 0) * Real.cos (x 1) -
      Real.sin (2⁻¹ * x 0) * (2 * Real.cos (2 * x 1))) * w 1 := by
  have hu := (hasFDerivAt_coord 0 x).const_mul (2⁻¹ : ℝ)
  have hv := hasFDerivAt_coord 1 x
  have h2 := hv.const_mul (2 : ℝ)
  have h3 : HasFDerivAt kleinA _ x := (hu.cos.fun_mul hv.sin).fun_sub (hu.sin.fun_mul h2.sin)
  rw [h3.fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, proj_eq, h0]
  ring

theorem fderiv_kleinB (x : E 2) {w : E 2} (h0 : w 0 = 0) : fderiv ℝ kleinB x w =
    (Real.sin (2⁻¹ * x 0) * Real.cos (x 1) +
      Real.cos (2⁻¹ * x 0) * (2 * Real.cos (2 * x 1))) * w 1 := by
  have hu := (hasFDerivAt_coord 0 x).const_mul (2⁻¹ : ℝ)
  have hv := hasFDerivAt_coord 1 x
  have h2 := hv.const_mul (2 : ℝ)
  have h3 : HasFDerivAt kleinB _ x := (hu.sin.fun_mul hv.sin).fun_add (hu.cos.fun_mul h2.sin)
  rw [h3.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, proj_eq, h0]
  ring

theorem klein_immersion (x w : E 2) (h : ∀ i : Fin 3, fderiv ℝ kleinMap x w i.castSucc = 0) :
    w = 0 := by
  refine rot_immersion contDiff_kleinA contDiff_kleinB (Real.contDiff_cos.comp (contDiff_coord 1))
    klein_pos (fun x w h0 ha hb => ?_) x w h
  rw [fderiv_kleinA x h0] at ha
  rw [fderiv_kleinB x h0] at hb
  have hs := Real.cos_sq_add_sin_sq (2⁻¹ * x 0)
  have h1 : Real.cos (x 1) * w 1 = 0 := by
    linear_combination Real.cos (2⁻¹ * x 0) * ha + Real.sin (2⁻¹ * x 0) * hb -
      Real.cos (x 1) * w 1 * hs
  have h2 : Real.cos (2 * x 1) * w 1 = 0 := by
    linear_combination (1 / 2) * Real.cos (2⁻¹ * x 0) * hb -
      (1 / 2) * Real.sin (2⁻¹ * x 0) * ha - Real.cos (2 * x 1) * w 1 * hs
  rw [Real.cos_two_mul] at h2
  have h3 : w 1 = 0 := by linear_combination 2 * Real.cos (x 1) * h1 - h2
  ext i
  fin_cases i
  · exact h0
  · exact h3

theorem half_angle {s t : ℝ} {m : ℤ} (h : t = s + 2 * Real.pi * m) :
    Real.cos (2⁻¹ * t) = (-1) ^ m * Real.cos (2⁻¹ * s) ∧
      Real.sin (2⁻¹ * t) = (-1) ^ m * Real.sin (2⁻¹ * s) := by
  have h1 : 2⁻¹ * t = 2⁻¹ * s + m * Real.pi := by rw [h]; ring
  rw [h1, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  exact ⟨rfl, rfl⟩

/-- The figure eight is recovered from its rotated image. -/
theorem sin_eq_klein (x : E 2) :
    Real.sin (x 1) = Real.cos (2⁻¹ * x 0) * kleinA x + Real.sin (2⁻¹ * x 0) * kleinB x := by
  unfold kleinA kleinB
  linear_combination -Real.sin (x 1) * Real.cos_sq_add_sin_sq (2⁻¹ * x 0)

theorem klein_eq_iff (x y : E 2) : kleinMap x = kleinMap y ↔
    ∃ m n : ℤ, y 0 = x 0 + 2 * Real.pi * m ∧ y 1 = (-1) ^ m * x 1 + 2 * Real.pi * n := by
  rw [kleinMap, rot_eq_iff klein_pos, cos_sin_eq_iff]
  constructor
  · rintro ⟨⟨m, hm⟩, h1, h2, h3⟩
    obtain ⟨hc, hs⟩ := half_angle hm
    have h4 : Real.sin (y 1) = (-1) ^ m * Real.sin (x 1) := by
      rw [sin_eq_klein y, sin_eq_klein x, hc, hs, h1, h2]
      ring
    obtain ⟨n, hn⟩ := (cos_sin_eq_iff ((-1) ^ m * x 1) (y 1)).1
      ⟨(cos_sign_mul m _).trans h3, (sin_sign_mul m _).trans h4.symm⟩
    exact ⟨m, n, hm, hn⟩
  · rintro ⟨m, n, hm, hn⟩
    obtain ⟨hc, hs⟩ := half_angle hm
    obtain ⟨h1, h2⟩ := (cos_sin_eq_iff ((-1) ^ m * x 1) (y 1)).2 ⟨n, hn⟩
    rw [cos_sign_mul] at h1
    rw [sin_sign_mul] at h2
    have h3 : Real.sin (2 * y 1) = (-1) ^ m * Real.sin (2 * x 1) := by
      rw [Real.sin_two_mul, Real.sin_two_mul, ← h1, ← h2]
      ring
    have hq := sign_sq m
    refine ⟨⟨m, hm⟩, ?_, ?_, h1⟩
    · unfold kleinA
      rw [hc, hs, h3, ← h2]
      linear_combination (-(Real.cos (2⁻¹ * x 0) * Real.sin (x 1) -
        Real.sin (2⁻¹ * x 0) * Real.sin (2 * x 1))) * hq
    · unfold kleinB
      rw [hc, hs, h3, ← h2]
      linear_combination (-(Real.sin (2⁻¹ * x 0) * Real.sin (x 1) +
        Real.cos (2⁻¹ * x 0) * Real.sin (2 * x 1))) * hq

end Klein

end SurfaceEmbedding.ClosedModels
