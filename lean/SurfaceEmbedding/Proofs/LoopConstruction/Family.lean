-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LoopConstruction.Universal

@[expose] public section

/-!
# The family of loops with uniform phase

After the change of the phase the mean of the loop with respect to the uniform density is `ζ`. Where the
loop is stationary in the phase, it moves with the angle `h`.
-/

namespace SurfaceEmbedding.LoopConstruction

open Set Topology Filter Complex
open scoped ContDiff Real ComplexConjugate

section Smooth

lemma contDiff_rot : ContDiff ℝ ∞ rot := by
  unfold rot
  exact (((ofRealCLM.contDiff).mul contDiff_const).cexp)

lemma contDiff_turned : ContDiff ℝ ∞ turned := by
  unfold turned
  exact (contDiff_rot.comp (by fun_prop)).mul contDiff_fst

lemma continuous_rad : Continuous rad := by
  unfold rad
  fun_prop

lemma continuous_lift : Continuous lift :=
  continuous_rad.add (continuous_re.comp contDiff_turned.continuous)

lemma isOpen_dom : IsOpen dom :=
  (isOpen_lt continuous_const continuous_rad).inter (isOpen_lt continuous_const continuous_lift)

lemma contDiffAt_rad {p : Par} (hp : p ∈ dom) : ContDiffAt ℝ ∞ rad p := by
  unfold rad
  have h1 : ContDiff ℝ ∞ fun p : Par => p.1.re := reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : Par => p.1.im := imCLM.contDiff.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun p : Par => p.1.re ^ 2 + p.1.im ^ 2 + p.2.1 ^ 2 := by fun_prop
  exact h3.contDiffAt.sqrt (Real.sqrt_pos.1 hp.1).ne'

lemma contDiffAt_lift {p : Par} (hp : p ∈ dom) : ContDiffAt ℝ ∞ lift p :=
  (contDiffAt_rad hp).add (reCLM.contDiff.comp contDiff_turned).contDiffAt

lemma contDiffAt_wv {q : Par × ℝ} (hq : q.1 ∈ dom) :
    ContDiffAt ℝ ∞ (fun q : Par × ℝ => wv q.1 q.2) q := by
  unfold wv
  have h1 : ContDiffAt ℝ ∞ (fun q : Par × ℝ => (rad q.1 : ℂ)) q :=
    ofRealCLM.contDiff.contDiffAt.comp q ((contDiffAt_rad hq).comp q contDiffAt_fst)
  have h2 : ContDiff ℝ ∞ (fun q : Par × ℝ => ((√2 * q.1.2.1 * Real.cos q.2 : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp ((contDiff_const.mul (by fun_prop)).mul (Real.contDiff_cos.comp contDiff_snd))
  exact (h1.add (contDiff_turned.comp contDiff_fst).contDiffAt).add
    (h2.mul contDiff_const).contDiffAt

lemma contDiffAt_circ {q : Par × ℝ} (hq : q.1 ∈ dom) :
    ContDiffAt ℝ ∞ (fun q : Par × ℝ => circ q.1 q.2) q := by
  unfold circ
  have h1 : ContDiffAt ℝ ∞ (fun q : Par × ℝ => (rad q.1 : ℂ)) q :=
    ofRealCLM.contDiff.contDiffAt.comp q ((contDiffAt_rad hq).comp q contDiffAt_fst)
  have h2 : ContDiff ℝ ∞ (fun q : Par × ℝ => rot q.1.2.2) := contDiff_rot.comp (by fun_prop)
  have h3 : ContDiffAt ℝ ∞ (fun q : Par × ℝ => conj (wv q.1 q.2)) q :=
    conjCLE.contDiff.contDiffAt.comp q (contDiffAt_wv hq)
  exact ((h1.mul h2.contDiffAt).mul (contDiffAt_wv hq)).mul (h3.inv (conj_wv_ne_zero hq q.2))

lemma contDiffAt_phase {q : Par × ℝ} (hq : q.1 ∈ dom) : ContDiffAt ℝ ∞ phase q := by
  unfold phase
  have h1 : ContDiffAt ℝ ∞ (fun q : Par × ℝ => rad q.1) q := (contDiffAt_rad hq).comp q contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun q : Par × ℝ => lift q.1) q :=
    (contDiffAt_lift hq).comp q contDiffAt_fst
  have h3 : ContDiff ℝ ∞ (fun q : Par × ℝ => (turned q.1).im) :=
    imCLM.contDiff.comp (contDiff_turned.comp contDiff_fst)
  have h4 : ContDiff ℝ ∞ (fun q : Par × ℝ => 2 * √2 * q.1.2.1 * (turned q.1).im * Real.sin q.2 +
      q.1.2.1 ^ 2 * (Real.sin q.2 * Real.cos q.2)) := by fun_prop
  exact contDiffAt_snd.add (h4.contDiffAt.mul (((contDiffAt_const.mul h1).mul h2).inv
    (mul_pos (mul_pos two_pos hq.1) hq.2).ne'))

end Smooth

lemma turned_add (ζ : ℂ) (a h : ℝ) : turned (ζ, a, h + 2 * π) = turned (ζ, a, h) := by
  have h1 : rot (-(h + 2 * π)) = rot (-h) := by
    simp only [rot]
    rw [show ((-(h + 2 * π) : ℝ) : ℂ) * I = ((-h : ℝ) : ℂ) * I - 2 * π * I by push_cast; ring]
    exact exp_periodic.sub_eq _
  simp only [turned, h1]

lemma rot_add (h : ℝ) : rot (h + 2 * π) = rot h := by
  simp only [rot]
  rw [show ((h + 2 * π : ℝ) : ℂ) * I = (h : ℂ) * I + 2 * π * I by push_cast; ring]
  exact exp_periodic _

lemma rad_angle (ζ : ℂ) (a h h' : ℝ) : rad (ζ, a, h) = rad (ζ, a, h') := rfl

lemma lift_add (ζ : ℂ) (a h : ℝ) : lift (ζ, a, h + 2 * π) = lift (ζ, a, h) := by
  simp only [lift, turned_add]
  rfl

lemma mem_dom_add {ζ : ℂ} {a h : ℝ} (hp : (ζ, a, h) ∈ dom) : (ζ, a, h + 2 * π) ∈ dom :=
  ⟨hp.1, by rw [lift_add]; exact hp.2⟩

/-- With a positive amplitude every angle is allowed. -/
lemma mem_dom_of_pos {ζ : ℂ} {a : ℝ} (ha : a ≠ 0) (h : ℝ) : (ζ, a, h) ∈ dom := by
  have h1 := rad_sq (ζ, a, h)
  have h2 := normSq_turned (ζ, a, h)
  have h3 : 0 < a ^ 2 := by positivity
  have h4 : 0 ≤ rad (ζ, a, h) := Real.sqrt_nonneg _
  simp only at h1 h2
  have h5 : 0 < rad (ζ, a, h) := by
    refine lt_of_le_of_ne h4 fun h0 => ?_
    rw [← h0] at h1
    nlinarith [sq_nonneg ζ.re, sq_nonneg ζ.im]
  refine ⟨h5, ?_⟩
  have h6 : |(turned (ζ, a, h)).re| < rad (ζ, a, h) := by
    refine abs_lt_of_sq_lt_sq ?_ h4
    nlinarith [sq_nonneg (turned (ζ, a, h)).im]
  rw [lift]
  linarith [(abs_lt.1 h6).1]

/-- The loop is defined for the amplitude zero, the angle zero and every mean value off the negative
half-line. -/
lemma mem_dom_of_slit {ζ : ℂ} (hζ : ζ ∈ slitPlane) (a : ℝ) : (ζ, a, 0) ∈ dom := by
  rcases eq_or_ne a 0 with rfl | ha
  · have h1 : turned (ζ, 0, 0) = ζ := by simp [turned, rot]
    have h2 : rad (ζ, 0, 0) = ‖ζ‖ := by
      rw [rad, Complex.norm_def, normSq_apply]
      congr 1
      ring
    have h3 : 0 < ‖ζ‖ := norm_pos_iff.2 (slitPlane_ne_zero hζ)
    refine ⟨h2 ▸ h3, ?_⟩
    rw [lift, h1, h2]
    have h4 := abs_re_le_norm ζ
    refine lt_of_le_of_ne (by linarith [neg_abs_le ζ.re]) fun h0 => ?_
    have h5 : ζ.re = -‖ζ‖ := by linarith
    rcases hζ with h6 | h6
    · linarith
    · have h7 := normSq_eq_norm_sq ζ
      rw [normSq_apply, h5] at h7
      have h8 : ζ.im * ζ.im = 0 := by nlinarith
      exact h6 (mul_self_eq_zero.1 h8)
  · exact mem_dom_of_pos ha 0

/-- A family of loops on circles with prescribed mean. -/
structure IsLoopFamily (𝒱 : Par → ℝ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun q : Par × ℝ => 𝒱 q.1 q.2) (dom ×ˢ univ)
  periodic : ∀ p ∈ dom, Function.Periodic (𝒱 p) (2 * π)
  norm_eq : ∀ p ∈ dom, ∀ θ, ‖𝒱 p θ‖ = rad p
  average : ∀ p ∈ dom, ∫ θ in (0 : ℝ)..(2 * π), 𝒱 p θ = (2 * π : ℝ) • p.1
  of_zero : ∀ p ∈ dom, p.2.1 = 0 → ∀ θ, 𝒱 p θ = p.1
  turn : ∀ p ∈ dom, p.2.1 ≠ 0 → ∀ θ, deriv (𝒱 p) θ = 0 →
    deriv (fun s => 𝒱 (p.1, p.2.1, s) θ) p.2.2 ≠ 0
  angle : ∀ ζ a h, (ζ, a, h) ∈ dom → ∀ θ, 𝒱 (ζ, a, h + 2 * π) θ = 𝒱 (ζ, a, h) θ

/-- The equation of the loop for the derivative with respect to a variable of which both the angle and
the phase depend. -/
lemma deriv_relation {ζ U' : ℂ} {a R c' z' : ℝ} {U : ℝ → ℂ} {z T : ℝ → ℝ} {s : ℝ}
    (hU : HasDerivAt U U' s) (hz : HasDerivAt z z' s)
    (hT : HasDerivAt (fun s => √2 * a * Real.cos (T s)) c' s)
    (h : ∀ᶠ r in 𝓝 s, U r * (R + rot (z r) * conj ζ - (√2 * a * Real.cos (T r) : ℝ) * I) =
      R * (rot (z r) * R + ζ + rot (z r) * ((√2 * a * Real.cos (T r) : ℝ) * I))) :
    U' * (R + rot (z s) * conj ζ - (√2 * a * Real.cos (T s) : ℝ) * I) +
      U s * (z' * I * rot (z s) * conj ζ - c' * I) =
      R * (z' * I * rot (z s) * R + (z' * I * rot (z s) * ((√2 * a * Real.cos (T s) : ℝ) * I) +
        rot (z s) * (c' * I))) := by
  have h1 : HasDerivAt (fun r => rot (z r)) (z' * I * rot (z s)) s := by
    have h2 : HasDerivAt (fun r => rot (z r)) (rot (z s) * (z' * I)) s :=
      (hz.ofReal_comp.mul_const I).cexp
    convert h2 using 1
    ring
  have h3 := hT.ofReal_comp.mul_const I
  have h4 := hU.fun_mul (((h1.mul_const (conj ζ)).const_add (R : ℂ)).fun_sub h3)
  have h5 := ((((h1.mul_const (R : ℂ)).add_const ζ).fun_add (h1.fun_mul h3)).const_mul (R : ℂ))
  exact h4.unique (h5.congr_of_eventuallyEq h)

theorem exists_loopFamily : ∃ 𝒱 : Par → ℝ → ℂ, IsLoopFamily 𝒱 := by
  obtain ⟨τ, hτ, h1, h2, h3⟩ := exists_phase_inverse isOpen_dom
    (fun q hq => (contDiffAt_phase hq.1).contDiffWithinAt) (fun p _ t => phase_add p t)
    (fun p hp t => hasDerivAt_phase hp t) (fun p hp t => dens_pos hp t)
  have hτat : ∀ p ∈ dom, ∀ θ, ContDiffAt ℝ ∞ τ (p, θ) := fun p hp θ =>
    hτ.contDiffAt ((isOpen_dom.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  have hsm : ∀ p ∈ dom, ∀ θ, ContDiffAt ℝ ∞ (fun q : Par × ℝ => circ q.1 (τ q)) (p, θ) :=
    fun p hp θ => ContDiffAt.comp (g := fun q : Par × ℝ => circ q.1 q.2)
      (f := fun q : Par × ℝ => (q.1, τ q)) (p, θ) (contDiffAt_circ (q := (p, τ (p, θ))) hp)
      (contDiffAt_fst.prodMk (hτat p hp θ))
  refine ⟨fun p θ => circ p (τ (p, θ)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun q hq => (hsm q.1 hq.1 q.2).contDiffWithinAt
  · intro p hp θ
    change circ p (τ (p, θ + 2 * π)) = circ p (τ (p, θ))
    rw [h3 p hp, circ_add]
  · exact fun p hp θ => norm_circ hp _
  · intro p hp
    have h4 := intervalIntegral.integral_deriv_smul_comp (a := (0 : ℝ)) (b := 2 * π)
      (f := fun t => phase (p, t)) (f' := dens p) (g := fun θ => circ p (τ (p, θ)))
      (fun t _ => hasDerivAt_phase hp t) ?_ ?_
    · have h5 : phase (p, 0) = 0 := by simp [phase]
      have h6 : phase (p, 2 * π) = 2 * π := by simp [phase]
      rw [h5, h6] at h4
      rw [← h4, ← integral_dens_smul_circ hp]
      refine intervalIntegral.integral_congr fun t _ => ?_
      change dens p t • circ p (τ (p, phase (p, t))) = _
      rw [h2 p hp]
    · unfold dens wv
      fun_prop
    · refine continuous_iff_continuousAt.2 fun θ => ?_
      exact ContinuousAt.comp (g := fun q : Par × ℝ => circ q.1 (τ q)) (f := fun θ => (p, θ))
        (hsm p hp θ).continuousAt (by fun_prop)
  · exact fun p hp ha θ => circ_of_zero hp ha _
  · rintro ⟨ζ, a, h⟩ hp ha θ hθ hh
    simp only at ha hh
    set t := τ ((ζ, a, h), θ) with ht
    have hT : DifferentiableAt ℝ (fun s => τ ((ζ, a, h), s)) θ :=
      ((hτat _ hp θ).differentiableAt (by simp)).comp θ (by fun_prop)
    have hS : DifferentiableAt ℝ (fun s => τ ((ζ, a, s), θ)) h :=
      ((hτat _ hp θ).differentiableAt (by simp)).comp (f := fun s : ℝ => ((ζ, a, s), θ)) h (by fun_prop)
    have hU : DifferentiableAt ℝ (fun s => circ (ζ, a, h) (τ ((ζ, a, h), s))) θ :=
      ((hsm _ hp θ).differentiableAt (by simp)).comp (f := fun s : ℝ => ((ζ, a, h), s)) θ (by fun_prop)
    have hW : DifferentiableAt ℝ (fun s => circ (ζ, a, s) (τ ((ζ, a, s), θ))) h :=
      ((hsm _ hp θ).differentiableAt (by simp)).comp (f := fun s : ℝ => ((ζ, a, s), θ)) h (by fun_prop)
    have hT0 : deriv (fun s => τ ((ζ, a, h), s)) θ ≠ 0 := by
      intro h0
      have h4 : HasDerivAt (fun s => phase ((ζ, a, h), τ ((ζ, a, h), s)))
          (dens (ζ, a, h) t * deriv (fun s => τ ((ζ, a, h), s)) θ) θ :=
        HasDerivAt.comp (h₂ := fun r => phase ((ζ, a, h), r)) (h := fun s => τ ((ζ, a, h), s)) θ
          (hasDerivAt_phase hp t) hT.hasDerivAt
      rw [h0, mul_zero] at h4
      have h5 : (fun s => phase ((ζ, a, h), τ ((ζ, a, h), s))) = id := funext fun s => h1 _ hp s
      rw [h5] at h4
      exact zero_ne_one (h4.unique (hasDerivAt_id θ))
    have hR : (rad (ζ, a, h) : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.1.ne'
    have hrot := rot_ne_zero h
    have hw := wv_ne_zero hp t
    have hw' := conj_wv_ne_zero hp t
    -- the loop is stationary only where the sine of the inner phase vanishes
    have hsin : Real.sin t = 0 := by
      have h4 := deriv_relation (z := fun _ => h) (T := fun s => τ ((ζ, a, h), s)) hU.hasDerivAt
        (hasDerivAt_const θ h) (hT.hasDerivAt.cos.const_mul (√2 * a))
        (Eventually.of_forall fun s => circ_relation hp _)
      change deriv (fun s => circ (ζ, a, h) (τ ((ζ, a, h), s))) θ = 0 at hθ
      rw [hθ] at h4
      by_contra hs
      have h5 : (√2 * a * (-Real.sin t * deriv (fun s => τ ((ζ, a, h), s)) θ) : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by positivity) ha) (mul_ne_zero (neg_ne_zero.2 hs) hT0)
      have h6 : circ (ζ, a, h) t + rad (ζ, a, h) * rot h = 0 := by
        have h7 := ofReal_ne_zero.2 h5
        refine (mul_eq_zero.1 (?_ : (_ * I) * _ = 0)).resolve_left (mul_ne_zero h7 I_ne_zero)
        simp only [ofReal_zero, zero_mul, zero_add, zero_sub, ← ht] at h4
        linear_combination (-1 : ℂ) * h4
      have h8 : circ (ζ, a, h) t + rad (ζ, a, h) * rot h =
          rad (ζ, a, h) * rot h * (2 * lift (ζ, a, h)) * (conj (wv (ζ, a, h) t))⁻¹ := by
        have h9 : (2 * lift (ζ, a, h) : ℂ) = wv (ζ, a, h) t + conj (wv (ζ, a, h) t) := by
          rw [add_conj, wv_re]
          push_cast
          ring
        rw [h9, circ]
        field_simp
      rw [h8] at h6
      refine absurd h6 (mul_ne_zero (mul_ne_zero (mul_ne_zero hR hrot) ?_) (inv_ne_zero hw'))
      exact mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hp.2.ne')
    have hev : ∀ᶠ s in 𝓝 h, (ζ, a, s) ∈ dom :=
      (show ContinuousAt (fun s : ℝ => ((ζ, a, s) : Par)) h by fun_prop).eventually
        (isOpen_dom.mem_nhds hp)
    have h4 := deriv_relation (R := rad (ζ, a, h)) (z := fun s => s) (T := fun s => τ ((ζ, a, s), θ))
      hW.hasDerivAt (hasDerivAt_id h) (hS.hasDerivAt.cos.const_mul (√2 * a))
      (hev.mono fun s hs => circ_relation hs _)
    rw [hh, ← ht, hsin] at h4
    set b : ℝ := √2 * a * Real.cos t with hb
    have h5 : circ (ζ, a, h) t * conj ζ = rad (ζ, a, h) * (rad (ζ, a, h) + b * I) := by
      have h6 : I * rot h ≠ 0 := mul_ne_zero I_ne_zero hrot
      apply mul_left_cancel₀ h6
      simp only [zero_mul, zero_add, neg_zero, mul_zero, ofReal_zero, ofReal_one, one_mul, sub_zero,
        add_zero] at h4
      linear_combination h4
    have h6 := congrArg normSq h5
    rw [normSq_mul, normSq_mul, normSq_conj, normSq_eq_norm_sq (circ _ _), norm_circ hp,
      normSq_ofReal, normSq_apply, normSq_apply] at h6
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at h6
    have h7 := rad_sq (ζ, a, h)
    simp only at h7
    have h8 : 0 < rad (ζ, a, h) ^ 2 := by have := hp.1; positivity
    have h9 : ζ.re * ζ.re + ζ.im * ζ.im = rad (ζ, a, h) * rad (ζ, a, h) + b * b :=
      mul_left_cancel₀ h8.ne' (by linear_combination h6)
    have h10 : 0 < a ^ 2 := by positivity
    nlinarith [mul_self_nonneg b]
  · intro ζ a h hp θ
    have hp' := mem_dom_add hp
    have h4 : ∀ t, phase ((ζ, a, h + 2 * π), t) = phase ((ζ, a, h), t) := fun t => by
      simp only [phase, turned_add, lift_add]
      rfl
    have h5 : ∀ t, circ (ζ, a, h + 2 * π) t = circ (ζ, a, h) t := fun t => by
      simp only [circ, wv, turned_add, rot_add]
      rfl
    have h6 : τ ((ζ, a, h + 2 * π), θ) = τ ((ζ, a, h), θ) := by
      rw [← h2 _ hp (τ ((ζ, a, h + 2 * π), θ)), ← h4, h1 _ hp']
    change circ _ (τ _) = circ _ (τ _)
    rw [h5, h6]

end SurfaceEmbedding.LoopConstruction
