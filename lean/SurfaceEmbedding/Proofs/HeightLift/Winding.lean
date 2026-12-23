-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# Angles of closed curves on the unit circle
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Filter
open scoped ContDiff

/-- A continuous function with integer values is constant. -/
theorem const_of_int {f : ℝ → ℝ} (hf : Continuous f) (hi : ∀ x, ∃ n : ℤ, f x = n) (x y : ℝ) :
    f x = f y := by
  have h1 : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h2 : ∀ᶠ y in 𝓝 x, dist (f y) (f x) < 1 :=
      hf.continuousAt.eventually (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [h2] with y hy
    obtain ⟨n, hn⟩ := hi x
    obtain ⟨m, hm⟩ := hi y
    rw [hn, hm, Real.dist_eq] at hy
    have h3 : |m - n| < 1 := by exact_mod_cast hy
    rw [hn, hm]
    have : m - n = 0 := Int.abs_lt_one_iff.mp h3
    have h4 : m = n := by omega
    rw [h4]
  exact h1.apply_eq_of_preconnectedSpace x y

/-- A smooth curve on the unit circle has a smooth angle. -/
theorem exists_angle {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h : ∀ x, a x ^ 2 + b x ^ 2 = 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, a x = Real.cos (g x) ∧ b x = Real.sin (g x) := by
  have da : ContDiff ℝ ∞ (deriv a) := (contDiff_infty_iff_deriv.mp ha).2
  have db : ContDiff ℝ ∞ (deriv b) := (contDiff_infty_iff_deriv.mp hb).2
  have ha' : ∀ x, HasDerivAt a (deriv a x) x := fun x => (ha.differentiable (by simp) x).hasDerivAt
  have hb' : ∀ x, HasDerivAt b (deriv b x) x := fun x => (hb.differentiable (by simp) x).hasDerivAt
  set w : ℝ → ℝ := fun x => a x * deriv b x - b x * deriv a x with hw
  have hws : ContDiff ℝ ∞ w := (ha.mul db).sub (hb.mul da)
  obtain ⟨θ, hθ1, hθ2⟩ : ∃ θ : ℝ, a 0 = Real.cos θ ∧ b 0 = Real.sin θ := by
    have h1 : ‖(⟨a 0, b 0⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      linarith [h 0]
    have h2 := Complex.norm_mul_exp_arg_mul_I (⟨a 0, b 0⟩ : ℂ)
    rw [h1, Complex.ofReal_one, one_mul] at h2
    refine ⟨Complex.arg ⟨a 0, b 0⟩, ?_, ?_⟩
    · rw [← Complex.exp_ofReal_mul_I_re, h2]
    · rw [← Complex.exp_ofReal_mul_I_im, h2]
  set g : ℝ → ℝ := fun x => θ + ∫ t in (0 : ℝ)..x, w t with hg
  have hg' : ∀ x, HasDerivAt g (w x) x := fun x =>
    (hws.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add θ
  have hgs : ContDiff ℝ ∞ g := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (hg' x).differentiableAt, ?_⟩
    rw [show deriv g = w from funext fun x => (hg' x).deriv]
    exact hws
  have h0 : ∀ x, a x * deriv a x + b x * deriv b x = 0 := by
    intro x
    have h1 : HasDerivAt (fun x => a x ^ 2 + b x ^ 2) (2 * a x * deriv a x + 2 * b x * deriv b x) x := by
      have h3 := ((ha' x).pow 2).add ((hb' x).pow 2)
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h3
      exact h3
    have h2 : HasDerivAt (fun x => a x ^ 2 + b x ^ 2) 0 x := by
      simp only [h]
      exact hasDerivAt_const x 1
    linarith [h1.unique h2]
  have hu : ∀ x, HasDerivAt (fun x => a x * Real.cos (g x) + b x * Real.sin (g x)) 0 x := by
    intro x
    have h1 := ((ha' x).mul (hg' x).cos).add ((hb' x).mul (hg' x).sin)
    convert h1 using 1
    simp only [hw]
    linear_combination (-Real.cos (g x)) * (a x * h0 x - deriv a x * h x) -
      Real.sin (g x) * (b x * h0 x - deriv b x * h x)
  have hv : ∀ x, HasDerivAt (fun x => b x * Real.cos (g x) - a x * Real.sin (g x)) 0 x := by
    intro x
    have h1 := ((hb' x).mul (hg' x).cos).sub ((ha' x).mul (hg' x).sin)
    convert h1 using 1
    simp only [hw]
    linear_combination (-Real.cos (g x)) * (b x * h0 x - deriv b x * h x) +
      Real.sin (g x) * (a x * h0 x - deriv a x * h x)
  have hg0 : g 0 = θ := by simp [hg]
  have u1 : ∀ x, a x * Real.cos (g x) + b x * Real.sin (g x) = 1 := by
    intro x
    have := is_const_of_deriv_eq_zero (fun x => (hu x).differentiableAt) (fun x => (hu x).deriv) x 0
    rw [this, hg0, hθ1, hθ2]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have v1 : ∀ x, b x * Real.cos (g x) - a x * Real.sin (g x) = 0 := by
    intro x
    have := is_const_of_deriv_eq_zero (fun x => (hv x).differentiableAt) (fun x => (hv x).deriv) x 0
    rw [this, hg0, hθ1, hθ2]
    ring
  refine ⟨g, hgs, fun x => ⟨?_, ?_⟩⟩
  · linear_combination Real.cos (g x) * u1 x - Real.sin (g x) * v1 x -
      a x * Real.sin_sq_add_cos_sq (g x)
  · linear_combination Real.sin (g x) * u1 x + Real.cos (g x) * v1 x -
      b x * Real.sin_sq_add_cos_sq (g x)

theorem exists_int_of_angle {x y : ℝ} (hc : Real.cos x = Real.cos y) (hs : Real.sin x = Real.sin y) :
    ∃ k : ℤ, y = x + k * (2 * Real.pi) := by
  have h1 : (x : Real.Angle) = y := Real.Angle.cos_sin_inj hc hs
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h1
  refine ⟨-k, ?_⟩
  push_cast
  linarith

theorem cos_sin_add_int (x : ℝ) (k : ℤ) : Real.cos (x + k * (2 * Real.pi)) = Real.cos x ∧
    Real.sin (x + k * (2 * Real.pi)) = Real.sin x :=
  ⟨Real.cos_add_int_mul_two_pi x k, Real.sin_add_int_mul_two_pi x k⟩

/-- The angle of a closed curve that runs through the circle injectively turns by `2π` in one of the
two directions. -/
theorem angle_turns {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hd : ∀ x, deriv g x ≠ 0) {T : ℝ} (hT : 0 < T)
    (hper : ∀ x, ∃ k : ℤ, g (x + T) = g x + k * (2 * Real.pi))
    (hinj : ∀ x ∈ Ioo 0 T, ∀ k : ℤ, g x ≠ g 0 + k * (2 * Real.pi)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (∀ x, 0 < s * deriv g x) ∧ ∀ x, g (x + T) = g x + s * (2 * Real.pi) := by
  have hpi := Real.pi_pos
  have hdc : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hg).2.continuous
  have hsign : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x, 0 < s * deriv g x := by
    by_cases h : 0 < deriv g 0
    · refine ⟨1, Or.inl rfl, fun x => ?_⟩
      rw [one_mul]
      by_contra hx
      obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hdc ⟨x, not_lt.mp hx⟩ ⟨0, h.le⟩
      exact hd y hy
    · refine ⟨-1, Or.inr rfl, fun x => ?_⟩
      by_contra hx
      obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hdc ⟨0, not_lt.mp h⟩
        ⟨x, by linarith [not_lt.mp hx]⟩
      exact hd y hy
  obtain ⟨s, hs, hsd⟩ := hsign
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hmono : StrictMono fun x => s * g x := by
    refine strictMono_of_deriv_pos fun x => ?_
    rw [deriv_const_mul _ (hg.differentiable (by simp) x)]
    exact hsd x
  -- the turning number is constant
  have hc : ∀ x, (g (x + T) - g x) / (2 * Real.pi) = (g (0 + T) - g 0) / (2 * Real.pi) := by
    refine fun x => const_of_int (f := fun x => (g (x + T) - g x) / (2 * Real.pi)) ?_ ?_ x 0
    · have := hg.continuous
      fun_prop
    · intro x
      obtain ⟨k, hk⟩ := hper x
      exact ⟨k, by rw [hk]; field_simp; ring⟩
  obtain ⟨k, hk⟩ := hper 0
  rw [zero_add] at hk hc
  have hk' : ∀ x, g (x + T) = g x + k * (2 * Real.pi) := by
    intro x
    have := hc x
    rw [hk] at this
    field_simp at this
    linarith
  have hsk : s * k = 1 := by
    have h1 : 0 < s * k := by
      have h2 := hmono hT
      simp only [hk] at h2
      have h3 : 0 < s * k * (2 * Real.pi) := by nlinarith
      by_contra h4
      nlinarith [not_lt.mp h4]
    by_contra hne
    obtain ⟨m, hm⟩ : ∃ m : ℤ, s * k = m := by
      rcases hs with rfl | rfl
      · exact ⟨k, by simp⟩
      · exact ⟨-k, by push_cast; ring⟩
    have h2 : (1 : ℝ) < s * k := by
      rw [hm] at h1 hne ⊢
      have h3 : 0 < m := by exact_mod_cast h1
      have h4 : m ≠ 1 := fun h => hne (by rw [h]; simp)
      exact_mod_cast (show 1 < m by omega)
    have hcont : ContinuousOn (fun x => s * g x) (Icc 0 T) :=
      (continuous_const.mul hg.continuous).continuousOn
    have hmem : s * g 0 + 2 * Real.pi ∈ Ioo (s * g 0) (s * g T) := by
      refine ⟨by linarith, ?_⟩
      rw [hk]
      nlinarith
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Ioo hT.le hcont hmem
    simp only at hxe
    have h5 : g x = g 0 + s * (2 * Real.pi) := by
      linear_combination s * hxe - (g x - g 0) * hss
    rcases hs with rfl | rfl
    · exact hinj x hx 1 (by rw [h5]; push_cast; ring)
    · exact hinj x hx (-1) (by rw [h5]; push_cast; ring)
  have hks : (k : ℝ) = s := by linear_combination s * hsk - k * hss
  exact ⟨s, hs, hsd, fun x => by rw [hk', hks]⟩

/-- A strictly monotone angle that turns by `2π` per period takes each direction once per period. -/
theorem angle_inj {G : ℝ → ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1) (hG : StrictMono fun x => s * G x) {T : ℝ}
    (hper : ∀ (k : ℤ) x, G (x + k * T) = G x + k * (s * (2 * Real.pi))) {x y : ℝ}
    (hc : Real.cos (G x) = Real.cos (G y)) (hsn : Real.sin (G x) = Real.sin (G y)) :
    ∃ k : ℤ, y = x + k * T := by
  obtain ⟨k, hk⟩ := exists_int_of_angle hc hsn
  rcases hs with rfl | rfl
  · refine ⟨k, hG.injective ?_⟩
    simp only [hper, hk]
    ring
  · refine ⟨-k, hG.injective ?_⟩
    simp only [hper, hk]
    push_cast
    ring

/-- An angle that turns by `2π` per period takes all values. -/
theorem angle_surj {G : ℝ → ℝ} (hG : Continuous G) {s : ℝ} (hs : s = 1 ∨ s = -1) {T : ℝ}
    (hper : ∀ (k : ℤ) x, G (x + k * T) = G x + k * (s * (2 * Real.pi))) (y : ℝ) : ∃ x, G x = y := by
  have hpi := Real.pi_pos
  have key : ∀ z : ℝ, ∃ x, z ≤ G x ∧ ∃ x', G x' ≤ z := by
    intro z
    obtain ⟨n, hn⟩ := exists_nat_ge (|z - G 0|)
    have h1 : |z - G 0| ≤ n * (2 * Real.pi) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [Real.pi_gt_three]
    have h2 := abs_le.mp h1
    rcases hs with rfl | rfl
    · refine ⟨0 + (n : ℤ) * T, ?_, 0 + (-n : ℤ) * T, ?_⟩
      · rw [hper]; push_cast; linarith
      · rw [hper]; push_cast; linarith
    · refine ⟨0 + (-n : ℤ) * T, ?_, 0 + (n : ℤ) * T, ?_⟩
      · rw [hper]; push_cast; linarith
      · rw [hper]; push_cast; linarith
  obtain ⟨x, hx, x', hx'⟩ := key y
  exact mem_range_of_exists_le_of_exists_ge hG ⟨x', hx'⟩ ⟨x, hx⟩

end SurfaceEmbedding.HeightLift
