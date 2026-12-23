-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.GaussFormula

@[expose] public section

/-!
# The order of a complex function on the plane at a point

A function `f` on a punctured neighbourhood of `y₀` in `ℝ² = ℂ` has order `k` if
`f y = (y - y₀)ᵏ exp (β y)` with a smooth `β` on a punctured neighbourhood. This replaces the winding
number: no covering space is needed, and orders add under multiplication.
-/

namespace SurfaceEmbedding.NormalFields

open Set Topology Filter
open scoped ContDiff ComplexConjugate

section Punctured

variable {X : Type*} [TopologicalSpace X] [T1Space X]

/-- A property that holds near a point, off the point, holds near every point of a punctured
neighbourhood. -/
theorem eventually_nhdsNE_nhds {P : X → Prop} {a : X} (h : ∀ᶠ x in 𝓝[≠] a, P x) :
    ∀ᶠ x in 𝓝[≠] a, x ≠ a ∧ ∀ᶠ z in 𝓝 x, P z := by
  filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with x hx hxa
  rw [isOpen_compl_singleton.nhdsWithin_eq hxa] at hx
  exact ⟨hxa, hx⟩

end Punctured

/-- The plane as the complex line. -/
noncomputable def cx : E 2 →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun x => ⟨x 0, x 1⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun c x => by apply Complex.ext <;> simp }

theorem cx_re (x : E 2) : (cx x).re = x 0 := rfl

theorem cx_im (x : E 2) : (cx x).im = x 1 := rfl

theorem norm_cx (x : E 2) : ‖cx x‖ = ‖x‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_two, cx_re, cx_im]
  simp

theorem cx_eq_zero {x : E 2} : cx x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero, norm_cx, norm_eq_zero]

/-- The complex coordinate with centre `y₀`. -/
noncomputable def U (y₀ y : E 2) : ℂ := cx (y - y₀)

theorem U_ne_zero {y₀ y : E 2} (h : y ≠ y₀) : U y₀ y ≠ 0 := fun h0 =>
  h (sub_eq_zero.1 (cx_eq_zero.1 h0))

theorem contDiff_U (y₀ : E 2) : ContDiff ℝ ∞ (U y₀) :=
  cx.contDiff.comp (contDiff_id.sub contDiff_const)

section Smooth

variable {f g : E 2 → ℂ} {y y₀ : E 2}

theorem contDiffAt_clog (hf : ContDiffAt ℝ ∞ f y) (h : f y ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun z => Complex.log (f z)) y :=
  ((Complex.contDiffAt_log h).restrict_scalars ℝ).comp y hf

theorem contDiffAt_cinv (hf : ContDiffAt ℝ ∞ f y) (h : f y ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => (f z)⁻¹) y := hf.inv h

theorem contDiffAt_cdiv (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y) (h : g y ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => f z / g z) y := by
  simp only [div_eq_mul_inv]
  exact hf.mul (contDiffAt_cinv hg h)

theorem contDiffAt_zpow (hf : ContDiffAt ℝ ∞ f y) (h : f y ≠ 0) (k : ℤ) :
    ContDiffAt ℝ ∞ (fun z => f z ^ k) y := by
  cases k with
  | ofNat n => simpa using hf.pow n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact contDiffAt_cinv (hf.pow (n + 1)) (pow_ne_zero _ h)

theorem contDiffAt_conj (hf : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => conj (f z)) y :=
  Complex.conjCLE.contDiff.contDiffAt.comp y hf

end Smooth

/-- `f` has order `k` at `y₀`. -/
def HasOrd (f : E 2 → ℂ) (y₀ : E 2) (k : ℤ) : Prop :=
  ∃ β : E 2 → ℂ, ∀ᶠ y in 𝓝[≠] y₀, ContDiffAt ℝ ∞ β y ∧ f y = U y₀ y ^ k * Complex.exp (β y)

namespace HasOrd

variable {f g : E 2 → ℂ} {y₀ : E 2} {k l : ℤ}

theorem congr (h : HasOrd f y₀ k) (hfg : ∀ᶠ y in 𝓝[≠] y₀, g y = f y) : HasOrd g y₀ k := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨β, ?_⟩
  filter_upwards [hβ, hfg] with y hy h1
  exact ⟨hy.1, h1.trans hy.2⟩

/-- Near the point, off the point, such a function is smooth and has no zeros. -/
theorem eventually (h : HasOrd f y₀ k) : ∀ᶠ y in 𝓝[≠] y₀, ContDiffAt ℝ ∞ f y ∧ f y ≠ 0 := by
  obtain ⟨β, hβ⟩ := h
  filter_upwards [eventually_nhdsNE_nhds hβ] with y ⟨hy, h1⟩
  have h2 := h1.self_of_nhds
  refine ⟨?_, ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (h1.mono fun z hz => hz.2)
    exact (contDiffAt_zpow (contDiff_U y₀).contDiffAt (U_ne_zero hy) k).mul h2.1.cexp
  · rw [h2.2]
    exact mul_ne_zero (zpow_ne_zero _ (U_ne_zero hy)) (Complex.exp_ne_zero _)

theorem mul (hf : HasOrd f y₀ k) (hg : HasOrd g y₀ l) :
    HasOrd (fun y => f y * g y) y₀ (k + l) := by
  obtain ⟨β, hβ⟩ := hf
  obtain ⟨γ, hγ⟩ := hg
  refine ⟨fun y => β y + γ y, ?_⟩
  filter_upwards [hβ, hγ, self_mem_nhdsWithin] with y h1 h2 hy
  refine ⟨h1.1.add h2.1, ?_⟩
  rw [h1.2, h2.2, zpow_add₀ (U_ne_zero hy), Complex.exp_add]
  ring

theorem zpow (hf : HasOrd f y₀ k) (m : ℤ) : HasOrd (fun y => f y ^ m) y₀ (k * m) := by
  obtain ⟨β, hβ⟩ := hf
  refine ⟨fun y => m * β y, ?_⟩
  filter_upwards [hβ] with y h1
  refine ⟨contDiffAt_const.mul h1.1, ?_⟩
  rw [h1.2, mul_zpow, zpow_mul, Complex.exp_int_mul]

/-- The conjugate has the opposite order. -/
theorem conjugate (hf : HasOrd f y₀ k) : HasOrd (fun y => conj (f y)) y₀ (-k) := by
  obtain ⟨β, hβ⟩ := hf
  refine ⟨fun y => k * (Real.log (Complex.normSq (U y₀ y)) : ℂ) + conj (β y), ?_⟩
  filter_upwards [hβ, self_mem_nhdsWithin] with y h1 hy
  have hU := U_ne_zero hy
  have hn : Complex.normSq (U y₀ y) ≠ 0 := by simpa using hU
  constructor
  · refine (contDiffAt_const.mul ?_).add (contDiffAt_conj h1.1)
    have h2 : ContDiffAt ℝ ∞ (fun z => Complex.normSq (U y₀ z)) y := by
      simp only [Complex.normSq_apply]
      have h3 := (contDiff_U y₀).contDiffAt (x := y)
      have h4 := Complex.reCLM.contDiff.contDiffAt.comp y h3
      have h5 := Complex.imCLM.contDiff.contDiffAt.comp y h3
      exact (h4.mul h4).add (h5.mul h5)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp y (h2.log hn)
  · have h3 : Complex.exp (Real.log (Complex.normSq (U y₀ y)) : ℂ) = Complex.normSq (U y₀ y) := by
      rw [← Complex.ofReal_exp, Real.exp_log (Complex.normSq_pos.2 hU)]
    rw [h1.2, map_mul, map_zpow₀, ← Complex.exp_conj, Complex.exp_add, Complex.exp_int_mul, h3,
      ← Complex.mul_conj, mul_zpow, ← mul_assoc, ← mul_assoc, zpow_neg,
      inv_mul_cancel₀ (zpow_ne_zero _ hU), one_mul]

end HasOrd

section Basic

variable {f : E 2 → ℂ} {y₀ : E 2}

/-- A function whose quotient by a constant multiple of the coordinate stays in the slit plane has
order one. -/
theorem hasOrd_one_of_slitPlane {c : ℂ} (hc : c ≠ 0)
    (h : ∀ᶠ y in 𝓝[≠] y₀, ContDiffAt ℝ ∞ f y ∧ f y / (c * U y₀ y) ∈ Complex.slitPlane) :
    HasOrd f y₀ 1 := by
  refine ⟨fun y => Complex.log c + Complex.log (f y / (c * U y₀ y)), ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with y h1 hy
  have hU := mul_ne_zero hc (U_ne_zero hy)
  refine ⟨contDiffAt_const.add (contDiffAt_clog ?_ h1.2), ?_⟩
  · exact contDiffAt_cdiv h1.1 (contDiffAt_const.mul (contDiff_U y₀).contDiffAt) hU
  · rw [Complex.exp_add, Complex.exp_log hc, Complex.exp_log (Complex.slitPlane_ne_zero h1.2),
      zpow_one]
    field_simp [U_ne_zero hy]

/-- A smooth function that does not vanish at the point has order zero. -/
theorem hasOrd_zero (hf : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ f y) (h0 : f y₀ ≠ 0) : HasOrd f y₀ 0 := by
  have h1 : ∀ᶠ y in 𝓝 y₀, f y / f y₀ ∈ Complex.slitPlane := by
    have h2 : ContinuousAt (fun y => f y / f y₀) y₀ :=
      hf.self_of_nhds.continuousAt.div_const _
    refine h2.eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_)
    simp [div_self h0]
  refine ⟨fun y => Complex.log (f y₀) + Complex.log (f y / f y₀), ?_⟩
  filter_upwards [nhdsWithin_le_nhds hf, nhdsWithin_le_nhds h1] with y h2 h3
  refine ⟨contDiffAt_const.add (contDiffAt_clog (contDiffAt_cdiv h2 contDiffAt_const h0) h3), ?_⟩
  rw [Complex.exp_add, Complex.exp_log h0, Complex.exp_log (Complex.slitPlane_ne_zero h3), zpow_zero,
    one_mul, mul_div_cancel₀ _ h0]

/-- The order of a coordinate function. -/
theorem hasOrd_U (z₀ : E 2) : HasOrd (U z₀) y₀ (if y₀ = z₀ then 1 else 0) := by
  split_ifs with h
  · subst h
    exact ⟨0, Eventually.of_forall fun y => ⟨contDiffAt_const, by simp⟩⟩
  · exact hasOrd_zero (Eventually.of_forall fun y => (contDiff_U z₀).contDiffAt) (U_ne_zero h)

/-- The Jacobian determinant of a complex function on the plane. -/
noncomputable def jdet (f : E 2 → ℂ) (y : E 2) : ℝ :=
  (fderiv ℝ f y (e 0)).re * (fderiv ℝ f y (e 1)).im -
    (fderiv ℝ f y (e 0)).im * (fderiv ℝ f y (e 1)).re

theorem fderiv_eq_e (f : E 2 → ℂ) (y v : E 2) :
    fderiv ℝ f y v = v 0 • fderiv ℝ f y (e 0) + v 1 • fderiv ℝ f y (e 1) := by
  conv_lhs => rw [eq_e_add_e v]
  simp

/-- A zero with positive Jacobian determinant has order one. -/
theorem hasOrd_of_jdet_pos (hf : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ f y) (h0 : f y₀ = 0)
    (hd : 0 < jdet f y₀) : HasOrd f y₀ 1 := by
  set a := fderiv ℝ f y₀ (e 0) with ha
  set b := fderiv ℝ f y₀ (e 1) with hb
  set α : ℂ := (a - Complex.I * b) / 2 with hα
  set γ : ℂ := (a + Complex.I * b) / 2 with hγ
  have hD : ∀ v : E 2, fderiv ℝ f y₀ v = α * cx v + γ * conj (cx v) := by
    intro v
    rw [fderiv_eq_e, ← ha, ← hb]
    apply Complex.ext <;> simp [hα, hγ, cx_re, cx_im] <;> ring
  have hαγ : Complex.normSq γ < Complex.normSq α := by
    have h1 : Complex.normSq α - Complex.normSq γ = jdet f y₀ := by
      simp only [Complex.normSq_apply, hα, hγ, jdet, ← ha, ← hb]
      simp
      ring
    linarith
  have hαγ' : ‖γ‖ < ‖α‖ := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hαγ
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hαγ
  have hα0 : α ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hαγ')
  refine hasOrd_one_of_slitPlane hα0 ?_
  have h1 := (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.isLittleO
  have h2 := h1.def (c := (‖α‖ - ‖γ‖) / 2) (by linarith)
  filter_upwards [nhdsWithin_le_nhds hf, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with y h3 h4 hy
  refine ⟨h3, ?_⟩
  have hU := U_ne_zero hy
  have hU' : 0 < ‖U y₀ y‖ := norm_pos_iff.2 hU
  rw [h0, sub_zero, hD, ← norm_cx (y - y₀)] at h4
  change ‖f y - (α * U y₀ y + γ * conj (U y₀ y))‖ ≤ (‖α‖ - ‖γ‖) / 2 * ‖U y₀ y‖ at h4
  have h5 : ‖f y - α * U y₀ y‖ < ‖α * U y₀ y‖ := by
    have h6 : f y - α * U y₀ y =
        (f y - (α * U y₀ y + γ * conj (U y₀ y))) + γ * conj (U y₀ y) := by ring
    have h7 : ‖γ * conj (U y₀ y)‖ = ‖γ‖ * ‖U y₀ y‖ := by rw [norm_mul, Complex.norm_conj]
    have h8 := norm_add_le (f y - (α * U y₀ y + γ * conj (U y₀ y))) (γ * conj (U y₀ y))
    rw [← h6, h7] at h8
    rw [norm_mul]
    nlinarith
  have hne := mul_ne_zero hα0 hU
  have h8 : f y / (α * U y₀ y) = 1 + (f y - α * U y₀ y) / (α * U y₀ y) := by
    field_simp
    try ring
  rw [h8]
  refine Complex.mem_slitPlane_of_norm_lt_one ?_
  rw [norm_div]
  exact (div_lt_one (norm_pos_iff.2 hne)).2 h5

theorem jdet_conj (hf : DifferentiableAt ℝ f y₀) : jdet (fun y => conj (f y)) y₀ = -jdet f y₀ := by
  have h1 : fderiv ℝ (fun y => conj (f y)) y₀ =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f y₀) :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y₀ hf.hasFDerivAt).fderiv
  simp only [jdet, h1]
  simp
  ring

/-- A zero with negative Jacobian determinant has order minus one. -/
theorem hasOrd_of_jdet_neg (hf : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ f y) (h0 : f y₀ = 0)
    (hd : jdet f y₀ < 0) : HasOrd f y₀ (-1) := by
  have h1 : HasOrd (fun y => conj (f y)) y₀ 1 := by
    refine hasOrd_of_jdet_pos (hf.mono fun y hy => contDiffAt_conj hy) (by simp [h0]) ?_
    rw [jdet_conj (hf.self_of_nhds.differentiableAt (by simp))]
    linarith
  simpa using h1.conjugate

end Basic

section Change

variable {f : E 2 → ℂ} {τ : E 2 → E 2} {y₀ : E 2} {k : ℤ}

theorem hasOrd_comp_aux {ε : ℤ} (hf : HasOrd f (τ y₀) k)
    (hτ : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ τ y) (h1 : HasOrd (fun y => U (τ y₀) (τ y)) y₀ ε) :
    HasOrd (fun y => f (τ y)) y₀ (ε * k) := by
  have hne : ∀ᶠ y in 𝓝[≠] y₀, τ y ≠ τ y₀ := by
    filter_upwards [h1.eventually] with y hy h2
    exact hy.2 (by simp [U, h2])
  have ht : Tendsto τ (𝓝[≠] y₀) (𝓝[≠] (τ y₀)) :=
    tendsto_nhdsWithin_iff.2
      ⟨hτ.self_of_nhds.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hne⟩
  obtain ⟨β, hβ⟩ := hf
  have h2 : HasOrd (fun y => Complex.exp (β (τ y))) y₀ 0 := by
    refine ⟨fun y => β (τ y), ?_⟩
    filter_upwards [ht.eventually hβ, nhdsWithin_le_nhds hτ] with y h3 h4
    exact ⟨h3.1.comp y h4, by simp⟩
  have h3 := (h1.zpow k).mul h2
  rw [add_zero] at h3
  refine h3.congr ?_
  filter_upwards [ht.eventually hβ] with y h4 using h4.2

theorem jdet_U_comp (τ : E 2 → E 2) (y₀ z₀ : E 2) :
    jdet (fun y => U z₀ (τ y)) y₀ = jdet (fun y => cx (τ y)) y₀ := by
  have h1 : ∀ y, U z₀ (τ y) = cx (τ y) - cx z₀ := fun y => map_sub _ _ _
  simp only [jdet, h1, fderiv_sub_const]

/-- Orders are kept by changes of coordinates that keep the orientation. -/
theorem hasOrd_comp_pos (hf : HasOrd f (τ y₀) k) (hτ : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ τ y)
    (hd : 0 < jdet (fun y => cx (τ y)) y₀) : HasOrd (fun y => f (τ y)) y₀ k := by
  have h1 : HasOrd (fun y => U (τ y₀) (τ y)) y₀ 1 := by
    refine hasOrd_of_jdet_pos (hτ.mono fun y hy => (contDiff_U _).contDiffAt.comp y hy)
      (by simp [U]) ?_
    rwa [jdet_U_comp]
  simpa using hasOrd_comp_aux hf hτ h1

/-- Orders change sign under changes of coordinates that reverse the orientation. -/
theorem hasOrd_comp_neg (hf : HasOrd f (τ y₀) k) (hτ : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ τ y)
    (hd : jdet (fun y => cx (τ y)) y₀ < 0) : HasOrd (fun y => f (τ y)) y₀ (-k) := by
  have h1 : HasOrd (fun y => U (τ y₀) (τ y)) y₀ (-1) := by
    refine hasOrd_of_jdet_neg (hτ.mono fun y hy => (contDiff_U _).contDiffAt.comp y hy)
      (by simp [U]) ?_
    rwa [jdet_U_comp]
  simpa using hasOrd_comp_aux hf hτ h1

end Change

section Shift

/-- The multiplier that moves a zero from `P` to `Q`. -/
noncomputable def shift (h : E 2 → ℂ) (P Q y : E 2) : ℂ := Complex.exp (h y) * (U Q y * (U P y)⁻¹)

/-- For two points near the centre of a disk there is a multiplier that moves a zero from one to the
other and is equal to one near the boundary. -/
theorem exists_shift {c P Q : E 2} {r : ℝ} (hr : 0 < r) (hP : P ∈ Metric.ball c r)
    (hQ : Q ∈ Metric.ball c r) : ∃ h : E 2 → ℂ, ContDiff ℝ ∞ h ∧
      ∀ y ∉ Metric.ball c (4 * r), shift h P Q y = 1 := by
  have hfar : ∀ y ∉ Metric.ball c (3 * r), y ≠ P ∧ U Q y * (U P y)⁻¹ ∈ Complex.slitPlane := by
    intro y hy
    rw [Metric.mem_ball, not_lt] at hy
    rw [Metric.mem_ball] at hP hQ
    have h1 : 2 * r < dist y P := by linarith [dist_triangle y P c]
    have h2 : dist P Q < 2 * r := by
      linarith [dist_triangle P c Q, dist_comm c Q]
    have h3 : y ≠ P := fun h => by rw [h, dist_self] at h1; linarith
    refine ⟨h3, ?_⟩
    have hU := U_ne_zero h3
    have h4 : U Q y * (U P y)⁻¹ = 1 + cx (P - Q) * (U P y)⁻¹ := by
      have h5 : U Q y = U P y + cx (P - Q) := by
        rw [U, U, ← map_add]
        congr 1
        abel
      rw [h5, add_mul, mul_inv_cancel₀ hU]
    rw [h4]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one (norm_pos_iff.2 hU), U, norm_cx, norm_cx,
      ← dist_eq_norm, ← dist_eq_norm]
    exact h2.trans h1
  let χ : ContDiffBump c := ⟨3 * r, 4 * r, by linarith, by linarith⟩
  refine ⟨fun y => -((1 - χ y : ℝ) : ℂ) * Complex.log (U Q y * (U P y)⁻¹), ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Metric.ball c (3 * r)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      have h1 : χ z = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
      simp [h1]
    · obtain ⟨h1, h2⟩ := hfar y hy
      refine ContDiffAt.mul ?_ (contDiffAt_clog ?_ h2)
      · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y
          (contDiffAt_const.sub χ.contDiffAt)).neg
      · exact (contDiff_U Q).contDiffAt.mul (contDiffAt_cinv (contDiff_U P).contDiffAt (U_ne_zero h1))
  · intro y hy
    have h1 : y ∉ Metric.ball c (3 * r) := fun h =>
      hy (Metric.ball_subset_ball (by linarith) h)
    have h2 : χ y = 0 := χ.zero_of_le_dist (by simpa using hy)
    have h3 := Complex.slitPlane_ne_zero (hfar y h1).2
    simp only [shift, h2, sub_zero, Complex.ofReal_one, neg_mul, one_mul, Complex.exp_neg,
      Complex.exp_log h3]
    exact inv_mul_cancel₀ h3

variable {h : E 2 → ℂ} {P Q : E 2}

theorem hasOrd_shift (hh : ContDiff ℝ ∞ h) (P Q y₀ : E 2) :
    HasOrd (shift h P Q) y₀ ((if y₀ = Q then 1 else 0) - if y₀ = P then 1 else 0) := by
  have h1 : HasOrd (fun y => Complex.exp (h y)) y₀ 0 :=
    hasOrd_zero (Eventually.of_forall fun y => hh.contDiffAt.cexp) (Complex.exp_ne_zero _)
  have h2 := h1.mul ((hasOrd_U (y₀ := y₀) Q).mul ((hasOrd_U (y₀ := y₀) P).zpow (-1)))
  have h3 : (0 : ℤ) + ((if y₀ = Q then 1 else 0) + (if y₀ = P then 1 else 0) * -1) =
      (if y₀ = Q then 1 else 0) - if y₀ = P then 1 else 0 := by ring
  rw [h3] at h2
  exact h2.congr (Eventually.of_forall fun y => by simp [shift])

theorem contDiffAt_shift (hh : ContDiff ℝ ∞ h) {y : E 2} (hy : y ≠ P) :
    ContDiffAt ℝ ∞ (shift h P Q) y :=
  hh.contDiffAt.cexp.mul ((contDiff_U Q).contDiffAt.mul
    (contDiffAt_cinv (contDiff_U P).contDiffAt (U_ne_zero hy)))

theorem shift_ne_zero {y : E 2} (hP : y ≠ P) (hQ : y ≠ Q) : shift h P Q y ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (U_ne_zero hQ) (inv_ne_zero (U_ne_zero hP)))

end Shift

end SurfaceEmbedding.NormalFields
