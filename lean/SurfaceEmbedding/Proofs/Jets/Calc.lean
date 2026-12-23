-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# Small functions with second derivatives of size one

The functions `r² Θ(σ(x) / r) ζ(x)` with a fixed cutoff `Θ` of the quadratic function. As `r → 0` the
values and the first derivatives tend to zero and the second derivatives stay bounded. Where `σ = 0`
the second derivative is `⟨dσ, dσ⟩ ζ`.
-/

namespace SurfaceEmbedding.Jets

open Set Topology Filter
open scoped ContDiff

section Second

variable {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {x : X}

theorem contDiffAt_fderiv' {f : X → V} (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  h.fderiv_right (by simp)

theorem differentiableAt_fderiv {f : X → V} (h : ContDiffAt ℝ ∞ f x) :
    DifferentiableAt ℝ (fderiv ℝ f) x := (contDiffAt_fderiv' h).differentiableAt (by simp)

theorem eventually_differentiableAt {f : X → V} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have h1 : ContDiffAt ℝ 1 f x := h.of_le (by simp)
  filter_upwards [h1.eventually (by simp)] with y hy using hy.differentiableAt (by simp)

/-- The second derivative as the derivative of a first derivative. -/
theorem second_apply {f : X → V} (h : ContDiffAt ℝ ∞ f x) (v w : X) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fun y => fderiv ℝ f y w) x v := by
  rw [fderiv_clm_apply (differentiableAt_fderiv h) (differentiableAt_const w)]
  simp

/-- The second derivative of a product. -/
theorem second_smul {f : X → ℝ} {g : X → V} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (v w : X) : fderiv ℝ (fderiv ℝ fun y => f y • g y) x v w =
      f x • fderiv ℝ (fderiv ℝ g) x v w + fderiv ℝ f x v • fderiv ℝ g x w +
        fderiv ℝ f x w • fderiv ℝ g x v + fderiv ℝ (fderiv ℝ f) x v w • g x := by
  have hd := hf.differentiableAt (by simp)
  have hd' := hg.differentiableAt (by simp)
  have h1 : (fun y => fderiv ℝ (fun y => f y • g y) y w) =ᶠ[𝓝 x]
      fun y => f y • fderiv ℝ g y w + fderiv ℝ f y w • g y := by
    filter_upwards [eventually_differentiableAt hf, eventually_differentiableAt hg] with y h h'
    rw [fderiv_fun_smul h h']
    simp
  have h2 : DifferentiableAt ℝ (fun y => fderiv ℝ g y w) x :=
    (differentiableAt_fderiv hg).clm_apply (differentiableAt_const w)
  have h3 : DifferentiableAt ℝ (fun y => fderiv ℝ f y w) x :=
    (differentiableAt_fderiv hf).clm_apply (differentiableAt_const w)
  have h0 : ContDiffAt ℝ ∞ (fun y => f y • g y) x := hf.smul hg
  rw [second_apply h0, h1.fderiv_eq, fderiv_fun_add (hd.fun_smul h2) (h3.fun_smul hd'),
    fderiv_fun_smul hd h2, fderiv_fun_smul h3 hd', second_apply hg, second_apply hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  abel

/-- The second derivative of a composition. -/
theorem second_comp {f : V → W} {g : X → V} (hf : ContDiffAt ℝ ∞ f (g x)) (hg : ContDiffAt ℝ ∞ g x)
    (v w : X) : fderiv ℝ (fderiv ℝ fun y => f (g y)) x v w =
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x v w) +
        fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  have hd' := hg.differentiableAt (by simp)
  have h1 : (fun y => fderiv ℝ (fun y => f (g y)) y w) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f (g y) (fderiv ℝ g y w) := by
    filter_upwards [hg.continuousAt.eventually (eventually_differentiableAt hf),
      eventually_differentiableAt hg] with y h h'
    rw [show (fun y => f (g y)) = f ∘ g from rfl, fderiv_comp y h h']
    rfl
  have h2 : DifferentiableAt ℝ (fun y => fderiv ℝ f (g y)) x :=
    (differentiableAt_fderiv hf).comp x hd'
  have h3 : DifferentiableAt ℝ (fun y => fderiv ℝ g y w) x :=
    (differentiableAt_fderiv hg).clm_apply (differentiableAt_const w)
  have h4 : fderiv ℝ (fun y => fderiv ℝ f (g y)) x =
      (fderiv ℝ (fderiv ℝ f) (g x)).comp (fderiv ℝ g x) :=
    fderiv_comp x (differentiableAt_fderiv hf) hd'
  have h0 : ContDiffAt ℝ ∞ (fun y => f (g y)) x := hf.comp x hg
  rw [second_apply h0, h1.fderiv_eq, fderiv_clm_apply h2 h3, h4, second_apply hg]
  simp

end Second

section Quad

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The bump function used in the plane and on the line. -/
noncomputable def unitBump : ContDiffBump (0 : V) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The quadratic function `|z|² / 2`, cut off at the unit ball. -/
noncomputable def quad (z : V) : ℝ := unitBump V z * (‖z‖ ^ 2 / 2)

theorem contDiff_quad : ContDiff ℝ ∞ (quad V) :=
  (unitBump V).contDiff.mul ((contDiff_norm_sq ℝ).div_const 2)

theorem quad_eq_zero {z : V} (hz : 1 ≤ ‖z‖) : quad V z = 0 := by
  rw [quad, (unitBump V).zero_of_le_dist (by simpa [unitBump] using hz), zero_mul]

theorem hasCompactSupport_quad : HasCompactSupport (quad V) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) 1) fun z hz => by
    by_contra h
    exact hz (quad_eq_zero V (by simpa using (not_le.1 fun h' => h (by simpa using h')).le))

theorem quad_eventuallyEq : quad V =ᶠ[𝓝 0] fun z => ‖z‖ ^ 2 / 2 := by
  filter_upwards [(unitBump V).eventuallyEq_one] with z hz
  rw [quad, hz]
  simp

omit [FiniteDimensional ℝ V] in
theorem fderiv_half_sq (z : V) : fderiv ℝ (fun z : V => ‖z‖ ^ 2 / 2) z = innerSL ℝ z := by
  have h1 := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.mul_const (2⁻¹ : ℝ)).fderiv
  simp only [div_eq_mul_inv]
  rw [h1]
  ext w
  simp

theorem quad_zero : quad V 0 = 0 := by simp [quad]

theorem fderiv_quad_zero : fderiv ℝ (quad V) 0 = 0 := by
  rw [(quad_eventuallyEq V).fderiv_eq, fderiv_half_sq, map_zero]

theorem second_quad_zero (v w : V) : fderiv ℝ (fderiv ℝ (quad V)) 0 v w = inner ℝ v w := by
  have h1 : fderiv ℝ (quad V) =ᶠ[𝓝 0] innerSL ℝ :=
    (quad_eventuallyEq V).fderiv.trans (Eventually.of_forall fun z => fderiv_half_sq V z)
  rw [h1.fderiv_eq, ContinuousLinearMap.fderiv]
  rfl

end Quad

theorem exists_bound_max {X : Type*} {f g h : X → ℝ} {a b c : ℝ} (hf : ∀ z, f z ≤ a)
    (hg : ∀ z, g z ≤ b) (hh : ∀ z, h z ≤ c) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ z, f z ≤ B) ∧ (∀ z, g z ≤ B) ∧ ∀ z, h z ≤ B :=
  ⟨max 0 (max a (max b c)), le_max_left _ _, fun z => (hf z).trans (by simp),
    fun z => (hg z).trans (by simp), fun z => (hh z).trans (by simp)⟩

theorem exists_fderiv_bound {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : (∃ B : ℝ, ∀ z, ‖fderiv ℝ f z‖ ≤ B) ∧ ContDiff ℝ ∞ (fderiv ℝ f) ∧
      HasCompactSupport (fderiv ℝ f) := by
  have s1 : ContDiff ℝ ∞ (fderiv ℝ f) := hs.fderiv_right (by simp)
  have c1 : HasCompactSupport (fderiv ℝ f) := hc.fderiv ℝ
  exact ⟨c1.exists_bound_of_continuous s1.continuous, s1, c1⟩

/-- A smooth function with compact support and its first two derivatives are bounded. -/
theorem exists_second_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : ∃ B : ℝ, 0 ≤ B ∧ (∀ z, ‖f z‖ ≤ B) ∧
      (∀ z, ‖fderiv ℝ f z‖ ≤ B) ∧ ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ B :=
  let ⟨_, h0⟩ := hc.exists_bound_of_continuous hs.continuous
  let ⟨⟨_, h1⟩, s1, c1⟩ := exists_fderiv_bound hs hc
  let ⟨⟨_, h2⟩, _⟩ := exists_fderiv_bound s1 c1
  exists_bound_max h0 h1 h2

section Scaled

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The function `r² Θ(σ / r) ζ`. -/
noncomputable def scaled (σ : E 2 → V) (ζ : E 2 → ℝ) (r : ℝ) (x : E 2) : ℝ :=
  (r ^ 2 * quad V (r⁻¹ • σ x)) • ζ x

variable {σ : E 2 → V} {ζ : E 2 → ℝ}

theorem contDiff_scaled (hσ : ContDiff ℝ ∞ σ) (hζ : ContDiff ℝ ∞ ζ) (r : ℝ) :
    ContDiff ℝ ∞ (scaled σ ζ r) :=
  (contDiff_const.mul ((contDiff_quad V).comp (hσ.const_smul r⁻¹))).smul hζ

theorem scaled_eq_zero {r : ℝ} (hr : 0 < r) {x : E 2} (h : r ≤ ‖σ x‖) : scaled σ ζ r x = 0 := by
  rw [scaled, quad_eq_zero, mul_zero, zero_smul]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div, one_le_div hr]
  exact h

theorem scaled_eq_zero' {r : ℝ} {x : E 2} (h : ζ x = 0) : scaled σ ζ r x = 0 := by
  rw [scaled, h, smul_zero]

/-- The inner function and its derivatives. -/
theorem inner_derivs (hσ : ContDiff ℝ ∞ σ) (r : ℝ) (x v w : E 2) :
    fderiv ℝ (fun y => r ^ 2 * quad V (r⁻¹ • σ y)) x v =
      r ^ 2 * (r⁻¹ * fderiv ℝ (quad V) (r⁻¹ • σ x) (fderiv ℝ σ x v)) ∧
    fderiv ℝ (fderiv ℝ fun y => r ^ 2 * quad V (r⁻¹ • σ y)) x v w =
      r ^ 2 * (r⁻¹ * fderiv ℝ (quad V) (r⁻¹ • σ x) (fderiv ℝ (fderiv ℝ σ) x v w) +
        r⁻¹ * (r⁻¹ * fderiv ℝ (fderiv ℝ (quad V)) (r⁻¹ • σ x) (fderiv ℝ σ x v) (fderiv ℝ σ x w))) := by
  have hq : ∀ z, ContDiffAt ℝ ∞ (quad V) z := fun z => (contDiff_quad V).contDiffAt
  have hd : ∀ y, DifferentiableAt ℝ σ y := fun y => hσ.contDiffAt.differentiableAt (by simp)
  have hg : ContDiffAt ℝ ∞ (fun y => r⁻¹ • σ y) x := (hσ.const_smul r⁻¹).contDiffAt
  have h1 : fderiv ℝ (fun y => r⁻¹ • σ y) = fun y => r⁻¹ • fderiv ℝ σ y :=
    funext fun y => fderiv_fun_const_smul (hd y) r⁻¹
  have h2 : fderiv ℝ (fderiv ℝ fun y => r⁻¹ • σ y) x = r⁻¹ • fderiv ℝ (fderiv ℝ σ) x := by
    rw [h1]
    exact fderiv_fun_const_smul (differentiableAt_fderiv hσ.contDiffAt) r⁻¹
  have h3 : ∀ y, DifferentiableAt ℝ (fun y => quad V (r⁻¹ • σ y)) y := fun y =>
    ((contDiff_quad V).comp (hσ.const_smul r⁻¹)).contDiffAt.differentiableAt (by simp)
  have h4 : ∀ y, fderiv ℝ (fun y => quad V (r⁻¹ • σ y)) y =
      (fderiv ℝ (quad V) (r⁻¹ • σ y)).comp (r⁻¹ • fderiv ℝ σ y) := fun y => by
    have := fderiv_comp y (hq (r⁻¹ • σ y) |>.differentiableAt (by simp))
      ((hσ.const_smul r⁻¹).contDiffAt.differentiableAt (x := y) (by simp))
    rw [← fderiv_fun_const_smul (hd y) r⁻¹]
    exact this
  have h5 : fderiv ℝ (fun y => r ^ 2 * quad V (r⁻¹ • σ y)) =
      fun y => r ^ 2 • fderiv ℝ (fun y => quad V (r⁻¹ • σ y)) y :=
    funext fun y => fderiv_const_mul (h3 y) (r ^ 2)
  have h6 : ContDiffAt ℝ ∞ (fun y => quad V (r⁻¹ • σ y)) x :=
    ((contDiff_quad V).comp (hσ.const_smul r⁻¹)).contDiffAt
  refine ⟨?_, ?_⟩
  · rw [h5]
    simp only [h4, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, map_smul]
  · rw [h5, fderiv_fun_const_smul (differentiableAt_fderiv h6) (r ^ 2)]
    have h7 := second_comp (f := quad V) (g := fun y => r⁻¹ • σ y) (hq _) hg v w
    rw [h2, congrFun h1 x] at h7
    simp only [smul_apply, h7]
    simp only [smul_apply, map_smul, smul_eq_mul]

theorem fderiv_scaled (hσ : ContDiff ℝ ∞ σ) (hζ : ContDiff ℝ ∞ ζ) {r : ℝ} (hr : r ≠ 0) (x v : E 2) :
    fderiv ℝ (scaled σ ζ r) x v = r ^ 2 * (quad V (r⁻¹ • σ x) * fderiv ℝ ζ x v) +
      r * (fderiv ℝ (quad V) (r⁻¹ • σ x) (fderiv ℝ σ x v) * ζ x) := by
  have h1 : DifferentiableAt ℝ (fun y => r ^ 2 * quad V (r⁻¹ • σ y)) x :=
    (contDiff_const.mul ((contDiff_quad V).comp (hσ.const_smul r⁻¹))).contDiffAt.differentiableAt
      (by simp)
  have h2 : DifferentiableAt ℝ ζ x := hζ.contDiffAt.differentiableAt (by simp)
  change fderiv ℝ (fun y => (r ^ 2 * quad V (r⁻¹ • σ y)) • ζ y) x v = _
  rw [fderiv_fun_smul h1 h2]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    (inner_derivs hσ r x v v).1]
  field_simp

theorem second_scaled (hσ : ContDiff ℝ ∞ σ) (hζ : ContDiff ℝ ∞ ζ) {r : ℝ} (hr : r ≠ 0)
    (x v w : E 2) : fderiv ℝ (fderiv ℝ (scaled σ ζ r)) x v w =
      fderiv ℝ (fderiv ℝ (quad V)) (r⁻¹ • σ x) (fderiv ℝ σ x v) (fderiv ℝ σ x w) * ζ x +
      r * (fderiv ℝ (quad V) (r⁻¹ • σ x) (fderiv ℝ (fderiv ℝ σ) x v w) * ζ x +
        fderiv ℝ (quad V) (r⁻¹ • σ x) (fderiv ℝ σ x v) * fderiv ℝ ζ x w +
        fderiv ℝ (quad V) (r⁻¹ • σ x) (fderiv ℝ σ x w) * fderiv ℝ ζ x v) +
      r ^ 2 * (quad V (r⁻¹ • σ x) * fderiv ℝ (fderiv ℝ ζ) x v w) := by
  have h1 : ContDiffAt ℝ ∞ (fun y => r ^ 2 * quad V (r⁻¹ • σ y)) x :=
    (contDiff_const.mul ((contDiff_quad V).comp (hσ.const_smul r⁻¹))).contDiffAt
  change fderiv ℝ (fderiv ℝ fun y => (r ^ 2 * quad V (r⁻¹ • σ y)) • ζ y) x v w = _
  rw [second_smul h1 hζ.contDiffAt, (inner_derivs hσ r x v w).1, (inner_derivs hσ r x w v).1,
    (inner_derivs hσ r x v w).2]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- Where `σ = 0` the function vanishes to first order, with second derivative `⟨dσ, dσ⟩ ζ`. -/
theorem scaled_at_zero (hσ : ContDiff ℝ ∞ σ) (hζ : ContDiff ℝ ∞ ζ) {r : ℝ} (hr : r ≠ 0) {x : E 2}
    (h : σ x = 0) : scaled σ ζ r x = 0 ∧ fderiv ℝ (scaled σ ζ r) x = 0 ∧ ∀ v w,
      fderiv ℝ (fderiv ℝ (scaled σ ζ r)) x v w = inner ℝ (fderiv ℝ σ x v) (fderiv ℝ σ x w) * ζ x := by
  refine ⟨?_, ?_, fun v w => ?_⟩
  · simp [scaled, h, quad_zero]
  · ext v
    rw [fderiv_scaled hσ hζ hr, h, smul_zero, quad_zero, fderiv_quad_zero]
    simp
  · rw [second_scaled hσ hζ hr, h, smul_zero, quad_zero, fderiv_quad_zero, second_quad_zero]
    simp

/-- A function that is dominated by a continuous function near a point. -/
theorem tendsto_zero_of_le {W : Type*} [NormedAddCommGroup W] {f : ℝ × E 2 → W} {b : ℝ × E 2 → ℝ}
    {x₀ : E 2} (hb : Continuous b) (h0 : b (0, x₀) = 0)
    (h : ∀ r x, 0 < r → ‖f (r, x)‖ ≤ b (r, x)) : Tendsto f (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 0) := by
  have h1 : Tendsto b (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 0) := by
    refine (hb.tendsto' (0, x₀) 0 h0).mono_left ?_
    rw [nhds_prod_eq]
    exact prod_mono_left _ nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ h1
  have h2 : ∀ᶠ z : ℝ × E 2 in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀, 0 < z.1 :=
    tendsto_fst.eventually eventually_mem_nhdsWithin
  filter_upwards [h2] with z hz using h z.1 z.2 hz

theorem isBoundedUnder_of_le {f : ℝ × E 2 → ℝ} {b : ℝ × E 2 → ℝ} {x₀ : E 2} (hb : Continuous b)
    (h : ∀ r x, 0 < r → |f (r, x)| ≤ b (r, x)) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) fun z => ‖f z‖ := by
  have h1 : Tendsto b (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 (b (0, x₀))) := by
    refine hb.continuousAt.tendsto.mono_left ?_
    rw [nhds_prod_eq]
    exact prod_mono_left _ nhdsWithin_le_nhds
  refine h1.isBoundedUnder_le.mono_le ?_
  have h2 : ∀ᶠ z : ℝ × E 2 in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀, 0 < z.1 :=
    tendsto_fst.eventually eventually_mem_nhdsWithin
  filter_upwards [h2] with z hz using h z.1 z.2 hz

/-- The values and first derivatives tend to zero, and the second derivatives stay bounded. -/
theorem scaled_small (hσ : ContDiff ℝ ∞ σ) (hζ : ContDiff ℝ ∞ ζ) (x₀ : E 2) :
    Tendsto (fun z : ℝ × E 2 => scaled σ ζ z.1 z.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 0) ∧
    Tendsto (fun z : ℝ × E 2 => fderiv ℝ (scaled σ ζ z.1) z.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 0) ∧
    ∀ v w, IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀)
      fun z : ℝ × E 2 => ‖fderiv ℝ (fderiv ℝ (scaled σ ζ z.1)) z.2 v w‖ := by
  obtain ⟨B, hB, b0, b1, b2⟩ :=
    exists_second_bound (contDiff_quad V) (hasCompactSupport_quad V)
  have cσ := hσ.continuous
  have cζ := hζ.continuous
  have dσ : Continuous (fderiv ℝ σ) := hσ.continuous_fderiv (by simp)
  have dζ : Continuous (fderiv ℝ ζ) := hζ.continuous_fderiv (by simp)
  have ddσ : Continuous (fderiv ℝ (fderiv ℝ σ)) :=
    (hσ.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  have ddζ : Continuous (fderiv ℝ (fderiv ℝ ζ)) :=
    (hζ.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  have q1 : ∀ z v, |fderiv ℝ (quad V) z v| ≤ B * ‖v‖ := fun z v => (fderiv ℝ (quad V) z).le_of_opNorm_le (b1 z) v
  have q2 : ∀ z v w, |fderiv ℝ (fderiv ℝ (quad V)) z v w| ≤ B * ‖v‖ * ‖w‖ := fun z v w =>
    ((fderiv ℝ (fderiv ℝ (quad V)) z).le_opNorm₂ v w).trans (by gcongr; exact b2 z)
  refine ⟨?_, ?_, fun v w => ?_⟩
  · refine tendsto_zero_of_le (b := fun z => z.1 ^ 2 * (B * |ζ z.2|)) (by fun_prop) (by simp) ?_
    intro r x hr
    dsimp only
    rw [scaled, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr 2),
      mul_assoc]
    gcongr
    exact b0 _
  · refine tendsto_zero_of_le (b := fun z => z.1 ^ 2 * (B * ‖fderiv ℝ ζ z.2‖) +
      |z.1| * (B * ‖fderiv ℝ σ z.2‖ * |ζ z.2|)) (by fun_prop) (by simp) ?_
    intro r x hr
    dsimp only
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [fderiv_scaled hσ hζ hr.ne', Real.norm_eq_abs, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr 2), mul_assoc, mul_assoc]
      gcongr
      · exact b0 _
      · exact (fderiv ℝ ζ x).le_opNorm v
    · rw [abs_mul, abs_mul, mul_assoc |r|]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
      calc |fderiv ℝ (quad V) (r⁻¹ • σ x) (fderiv ℝ σ x v)| * |ζ x|
          ≤ B * (‖fderiv ℝ σ x‖ * ‖v‖) * |ζ x| := by
            gcongr
            exact (q1 _ _).trans (by gcongr; exact (fderiv ℝ σ x).le_opNorm v)
        _ = B * ‖fderiv ℝ σ x‖ * |ζ x| * ‖v‖ := by ring
  · refine isBoundedUnder_of_le (b := fun z =>
      B * ‖fderiv ℝ σ z.2 v‖ * ‖fderiv ℝ σ z.2 w‖ * |ζ z.2| +
      |z.1| * (B * ‖fderiv ℝ (fderiv ℝ σ) z.2 v w‖ * |ζ z.2| +
        B * ‖fderiv ℝ σ z.2 v‖ * |fderiv ℝ ζ z.2 w| + B * ‖fderiv ℝ σ z.2 w‖ * |fderiv ℝ ζ z.2 v|) +
      z.1 ^ 2 * (B * |fderiv ℝ (fderiv ℝ ζ) z.2 v w|)) (by fun_prop) ?_
    intro r x hr
    dsimp only
    rw [second_scaled hσ hζ hr.ne']
    refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
    · rw [abs_mul]
      gcongr
      exact q2 _ _ _
    · rw [abs_mul]
      gcongr
      refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_) <;>
      · rw [abs_mul]
        gcongr
        exact q1 _ _
    · rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr 2)]
      gcongr
      exact b0 _

end Scaled

end SurfaceEmbedding.Jets
