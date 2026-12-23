-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All
public import SurfaceEmbedding.Proofs.HeightLift.Parts

@[expose] public section

/-!
# Critical points of functions on surfaces

Near a saddle a function minus its critical value is a product of two coordinates. This is the Morse
lemma for saddles in the plane. It is proved with Taylor's formula and the factorization of an indefinite
quadratic form.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

section Parametric

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem hasFDerivAt_integral_param {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : P × ℝ → F} (hf : ContDiff ℝ ∞ f) (v : P) :
    HasFDerivAt (fun v => ∫ τ in (0 : ℝ)..1, f (v, τ))
      (∫ τ in (0 : ℝ)..1, (fderiv ℝ f (v, τ)).comp (ContinuousLinearMap.inl ℝ P ℝ)) v := by
  haveI : ProperSpace P := FiniteDimensional.proper ℝ P
  have hd : Continuous fun z : P × ℝ =>
      (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ P ℝ) :=
    (hf.continuous_fderiv (by simp)).clm_comp continuous_const
  have hcpt : IsCompact (Metric.closedBall v 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall v 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hd.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (F := fun w τ => f (w, τ))
    (F' := fun w τ => (fderiv ℝ f (w, τ)).comp (ContinuousLinearMap.inl ℝ P ℝ))
    (bound := fun _ => C) (Metric.closedBall_mem_nhds v one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun w => ?_
    exact (hf.continuous.comp (Continuous.prodMk_right w)).aestronglyMeasurable
  · exact (hf.continuous.comp (Continuous.prodMk_right v)).intervalIntegrable 0 1
  · exact (hd.comp (Continuous.prodMk_right v)).aestronglyMeasurable
  · refine Eventually.of_forall fun τ hτ w hw => hC (w, τ) ⟨hw, ?_⟩
    rw [uIoc_of_le zero_le_one] at hτ
    exact ⟨hτ.1.le, hτ.2⟩
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun τ _ w _ => ?_
    have h1 := ((hf.differentiable (by simp)) (w, τ)).hasFDerivAt
    exact h1.comp w (hasFDerivAt_prodMk_left w τ)

theorem contDiff_integral_nat (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : P × ℝ → F}, ContDiff ℝ ∞ f →
      ContDiff ℝ n fun v => ∫ τ in (0 : ℝ)..1, f (v, τ) := by
  induction n with
  | zero =>
    intro F _ _ _ f hf
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun v =>
      (hasFDerivAt_integral_param hf v).continuousAt)
  | succ n ih =>
    intro F _ _ _ f hf
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 by push_cast; rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun v => (hasFDerivAt_integral_param hf v).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun v => ∫ τ in (0 : ℝ)..1, f (v, τ)) = fun v =>
      ∫ τ in (0 : ℝ)..1, (fderiv ℝ f (v, τ)).comp (ContinuousLinearMap.inl ℝ P ℝ) from
      funext fun v => (hasFDerivAt_integral_param hf v).fderiv]
    exact ih (f := fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ P ℝ))
      ((hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const)

theorem contDiff_integral_param {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : P × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun v => ∫ τ in (0 : ℝ)..1, f (v, τ) :=
  contDiff_infty.mpr fun n => contDiff_integral_nat n hf

/-- Hadamard's lemma: a smooth function that vanishes at `0` is `A v v` with `A` smooth. -/
theorem hadamard {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : P → F}
    (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) :
    ∃ A : P → P →L[ℝ] F, ContDiff ℝ ∞ A ∧ (∀ v, f v = A v v) ∧ A 0 = fderiv ℝ f 0 ∧
      HasFDerivAt A ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) 0) 0 := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  have hg : ContDiff ℝ ∞ fun z : P × ℝ => fderiv ℝ f (z.2 • z.1) :=
    hdf.comp (contDiff_snd.smul contDiff_fst)
  refine ⟨fun v => ∫ τ in (0 : ℝ)..1, fderiv ℝ f (τ • v), contDiff_integral_param hg, ?_, by simp, ?_⟩
  · intro v
    have hc : Continuous fun τ : ℝ => fderiv ℝ f (τ • v) :=
      hdf.continuous.comp (continuous_id.smul continuous_const)
    have h1 : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => f (τ • v)) (fderiv ℝ f (τ • v) v) τ := by
      intro τ _
      have h2 : HasDerivAt (fun τ : ℝ => τ • v) v τ := by
        simpa using (hasDerivAt_id τ).smul_const v
      exact ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt τ h2
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      ((hc.clm_apply continuous_const).intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, h0, sub_zero] at h3
    rw [← h3]
    exact (ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 1) v).symm
  · have h1 := hasFDerivAt_integral_param hg 0
    convert h1 using 1
    have h2 : ∀ τ : ℝ, (fderiv ℝ (fun z : P × ℝ => fderiv ℝ f (z.2 • z.1)) (0, τ)).comp
        (ContinuousLinearMap.inl ℝ P ℝ) = τ • fderiv ℝ (fderiv ℝ f) 0 := by
      intro τ
      have h3 : HasFDerivAt (fun v : P => fderiv ℝ f (τ • v))
          ((fderiv ℝ (fun z : P × ℝ => fderiv ℝ f (z.2 • z.1)) (0, τ)).comp
            (ContinuousLinearMap.inl ℝ P ℝ)) 0 :=
        HasFDerivAt.comp (g := fun z : P × ℝ => fderiv ℝ f (z.2 • z.1)) (f := fun v : P => (v, τ)) (0 : P)
          ((hg.differentiable (by simp) ((0 : P), τ)).hasFDerivAt) (hasFDerivAt_prodMk_left (0 : P) τ)
      have h4 : HasFDerivAt (fun v : P => fderiv ℝ f (τ • v))
          ((fderiv ℝ (fderiv ℝ f) 0).comp (τ • ContinuousLinearMap.id ℝ P)) 0 := by
        have h5 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) (τ • (0 : P)) := by
          rw [smul_zero]
          exact (hdf.differentiable (by simp) 0).hasFDerivAt
        exact h5.comp (0 : P) ((hasFDerivAt_id (0 : P)).const_smul τ)
      rw [h3.unique h4]
      ext v
      simp
    simp only [h2]
    rw [intervalIntegral.integral_smul_const, integral_id]
    norm_num

end Parametric

/-- A smooth function near a point of the plane agrees near it with a smooth function on the plane. -/
theorem exists_global_germ {H : E 2 → ℝ} {x₀ : E 2} (hH : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ H x) :
    ∃ H' : E 2 → ℝ, ContDiff ℝ ∞ H' ∧ H' =ᶠ[𝓝 x₀] H := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.mp hH
  let f : ContDiffBump x₀ := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  refine ⟨fun x => f x * H x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.ball x₀ ε
    · exact f.contDiff.contDiffAt.mul (h x hx)
    · have h1 : x ∉ tsupport f := by
        rw [f.tsupport_eq]
        intro h2
        apply hx
        rw [Metric.mem_closedBall] at h2
        rw [Metric.mem_ball]
        exact h2.trans_lt (by change ε / 2 < ε; linarith)
      have h2 : (fun x => f x * H x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h1] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq h2
  · filter_upwards [f.eventuallyEq_one] with x hx
    simp [hx]

/-- The second derivative as a quadratic form: Taylor's formula with smooth coefficients. -/
theorem exists_quadratic {H : E 2 → ℝ} {x₀ : E 2} (hH : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ H x)
    (hd : fderiv ℝ H x₀ = 0) : ∃ A B C : E 2 → ℝ, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ C ∧
      (∀ᶠ v in 𝓝 0, H (x₀ + v) - H x₀ = A v * v 0 ^ 2 + 2 * B v * (v 0 * v 1) + C v * v 1 ^ 2) ∧
      2 * A 0 = fderiv ℝ (fderiv ℝ H) x₀ (e 0) (e 0) ∧
      2 * B 0 = fderiv ℝ (fderiv ℝ H) x₀ (e 0) (e 1) ∧
      2 * B 0 = fderiv ℝ (fderiv ℝ H) x₀ (e 1) (e 0) ∧
      2 * C 0 = fderiv ℝ (fderiv ℝ H) x₀ (e 1) (e 1) := by
  obtain ⟨H', hH', hHH⟩ := exists_global_germ hH
  set f : E 2 → ℝ := fun v => H' (x₀ + v) - H' x₀ with hf
  have hfs : ContDiff ℝ ∞ f := (hH'.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  have hf0 : f 0 = 0 := by simp [hf]
  have hdf : fderiv ℝ f = fun v => fderiv ℝ H' (x₀ + v) := by
    funext v
    simp only [hf]
    rw [fderiv_sub_const, fderiv_comp_add_left]
  have hdH : fderiv ℝ H' =ᶠ[𝓝 x₀] fderiv ℝ H := hHH.fderiv
  have h1 : fderiv ℝ f 0 = 0 := by rw [hdf]; simp [hdH.eq_of_nhds, hd]
  have h2 : fderiv ℝ (fderiv ℝ f) 0 = fderiv ℝ (fderiv ℝ H) x₀ := by
    rw [hdf, fderiv_comp_add_left, add_zero, hdH.fderiv_eq]
  obtain ⟨L, hL, hfL, hL0, hLd⟩ := hadamard hfs hf0
  rw [h1] at hL0
  obtain ⟨Q, hQ, hLQ, hQ0, -⟩ := hadamard hL hL0
  rw [hLd.fderiv, h2] at hQ0
  have hsymm : fderiv ℝ (fderiv ℝ H) x₀ (e 0) (e 1) = fderiv ℝ (fderiv ℝ H) x₀ (e 1) (e 0) := by
    have := hH.self_of_nhds.isSymmSndFDerivAt (by simp)
    exact this (e 0) (e 1)
  have hbas : ∀ v : E 2, v = v 0 • e 0 + v 1 • e 1 := by
    intro v
    ext i; fin_cases i <;> simp [e]
  have hQs : ∀ i j, ContDiff ℝ ∞ fun v => Q v (e i) (e j) := fun i j =>
    (hQ.clm_apply contDiff_const).clm_apply contDiff_const
  refine ⟨fun v => Q v (e 0) (e 0), fun v => (1 / 2) * (Q v (e 0) (e 1) + Q v (e 1) (e 0)),
    fun v => Q v (e 1) (e 1), hQs 0 0, contDiff_const.mul ((hQs 0 1).add (hQs 1 0)), hQs 1 1, ?_, ?_,
    ?_, ?_, ?_⟩
  · have h3 : Tendsto (fun v : E 2 => x₀ + v) (𝓝 0) (𝓝 x₀) := by
      have : ContinuousAt (fun v : E 2 => x₀ + v) 0 := by fun_prop
      simpa [ContinuousAt] using this
    filter_upwards [h3.eventually hHH] with v hv
    have h4 : H (x₀ + v) - H x₀ = Q v v v := by
      rw [← hv, ← hHH.eq_of_nhds, ← hLQ, ← hfL]
    rw [h4]
    have h5 : Q v v v = Q v (v 0 • e 0 + v 1 • e 1) (v 0 • e 0 + v 1 • e 1) := by rw [← hbas v]
    rw [h5]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    ring
  · simp only [hQ0, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  · simp only [hQ0, ContinuousLinearMap.smul_apply, smul_eq_mul, ← hsymm]; ring
  · simp only [hQ0, ContinuousLinearMap.smul_apply, smul_eq_mul, hsymm]; ring
  · simp only [hQ0, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

/-- Either the second derivative is definite, or the function is a product of two coordinates. -/
theorem definite_or_saddle {H : E 2 → ℝ} {x₀ : E 2} (hH : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ H x)
    (hd : fderiv ℝ H x₀ = 0) (hi : Function.Injective (fderiv ℝ (fderiv ℝ H) x₀)) :
    (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ v, v ≠ 0 → 0 < s * fderiv ℝ (fderiv ℝ H) x₀ v v) ∨
    ∃ p : E 2 → ℝ × ℝ, (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ p x) ∧ p x₀ = 0 ∧
      (∀ᶠ x in 𝓝 x₀, H x - H x₀ = (p x).1 * (p x).2) ∧
      ∃ L : E 2 ≃L[ℝ] ℝ × ℝ, HasFDerivAt p (L : E 2 →L[ℝ] ℝ × ℝ) x₀ := by
  obtain ⟨A, B, C, hA, hB, hC, hHq, a0, b0, b1, c0⟩ := exists_quadratic hH hd
  set D := fderiv ℝ (fderiv ℝ H) x₀ with hD
  have hbas : ∀ v : E 2, v = v 0 • e 0 + v 1 • e 1 := by
    intro v
    ext i; fin_cases i <;> simp [e]
  have hDv : ∀ v w : E 2, D v w = 2 * A 0 * (v 0 * w 0) + 2 * B 0 * (v 0 * w 1 + v 1 * w 0) +
      2 * C 0 * (v 1 * w 1) := by
    intro v w
    conv_lhs => rw [hbas v, hbas w]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, ← a0, ← b0, ← b1, ← c0]
    ring
  have hdet : B 0 ^ 2 - A 0 * C 0 ≠ 0 := by
    intro h0
    have key : ∀ x y : ℝ, A 0 * x + B 0 * y = 0 → B 0 * x + C 0 * y = 0 → x = 0 ∧ y = 0 := by
      intro x y h1 h2
      have h3 : D (!₂[x, y]) = 0 := by
        ext w
        rw [hDv]
        simp only [ContinuousLinearMap.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        linear_combination (2 * w 0) * h1 + (2 * w 1) * h2
      have h4 : (!₂[x, y] : E 2) = 0 := hi (by rw [h3, map_zero])
      exact ⟨by simpa using congrArg (fun v : E 2 => v 0) h4,
        by simpa using congrArg (fun v : E 2 => v 1) h4⟩
    have h1 := key (B 0) (-A 0) (by ring) (by linear_combination h0)
    have h2 := key (C 0) (-B 0) (by linear_combination -h0) (by ring)
    have h3 := key 1 0 (by rw [neg_eq_zero.mp h1.2]; ring) (by rw [h1.1]; ring)
    exact one_ne_zero h3.1
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · left
    have hA0 : A 0 ≠ 0 := by
      intro h; rw [h] at hneg; nlinarith [sq_nonneg (B 0)]
    have hpd : ∀ v : E 2, v ≠ 0 → 0 < A 0 * D v v := by
      intro v hv
      have h1 : A 0 * D v v = 2 * ((A 0 * v 0 + B 0 * v 1) ^ 2 + (A 0 * C 0 - B 0 ^ 2) * v 1 ^ 2) := by
        rw [hDv]; ring
      rw [h1]
      have h2 : 0 < A 0 * C 0 - B 0 ^ 2 := by linarith
      by_cases h3 : v 1 = 0
      · have h4 : v 0 ≠ 0 := by
          intro h4
          exact hv (by ext i; fin_cases i <;> simp [h3, h4])
        have h5 : 0 < (A 0 * v 0) ^ 2 := by positivity
        rw [h3]; nlinarith
      · have h4 : 0 < v 1 ^ 2 := by positivity
        have := mul_pos h2 h4
        nlinarith [sq_nonneg (A 0 * v 0 + B 0 * v 1)]
    rcases lt_or_gt_of_ne hA0 with h | h
    · refine ⟨-1, Or.inr rfl, fun v hv => ?_⟩
      have := hpd v hv
      by_contra h1
      nlinarith [not_lt.mp h1]
    · refine ⟨1, Or.inl rfl, fun v hv => ?_⟩
      have := hpd v hv
      by_contra h1
      nlinarith [not_lt.mp h1]
  · right
    obtain ⟨σ, hσ, hσb⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ 0 ≤ σ * B 0 := by
      rcases le_total 0 (B 0) with h | h
      · exact ⟨1, by norm_num, by linarith⟩
      · exact ⟨-1, by norm_num, by linarith⟩
    set Δ : E 2 → ℝ := fun v => B v ^ 2 - A v * C v with hΔ
    set r : E 2 → ℝ := fun v => B v + σ * √(Δ v) with hr
    have hΔs : ContDiff ℝ ∞ Δ := by fun_prop
    have hΔ0 : ∀ᶠ v in 𝓝 0, 0 < Δ v := hΔs.continuous.continuousAt.eventually_mem (Ioi_mem_nhds hpos)
    have hrs : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ r v := by
      filter_upwards [hΔ0] with v hv
      exact hB.contDiffAt.add (contDiffAt_const.mul (hΔs.contDiffAt.sqrt hv.ne'))
    have hsq : 0 < √(Δ 0) := Real.sqrt_pos.mpr hpos
    have hrsq : ∀ v, 0 < Δ v → r v ^ 2 = 2 * B v * r v - A v * C v := by
      intro v hv
      have h1 := Real.sq_sqrt hv.le
      simp only [hr]
      simp only [hΔ] at h1 ⊢
      linear_combination √(B v ^ 2 - A v * C v) ^ 2 * hσ + h1
    have hσr : 0 < σ * r 0 := by
      simp only [hr]
      nlinarith
    have hr0 : r 0 ≠ 0 := by
      intro h; rw [h, mul_zero] at hσr; exact lt_irrefl _ hσr
    have hrne : ∀ᶠ v in 𝓝 0, r v ≠ 0 := hrs.self_of_nhds.continuousAt.eventually_ne hr0
    set p₀ : E 2 → ℝ × ℝ := fun v => (v 0 + C v / r v * v 1, A v * v 0 + r v * v 1) with hp₀
    have hp₀s : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ p₀ v := by
      filter_upwards [hrs, hrne] with v h1 h2
      have c0 : ContDiffAt ℝ ∞ (fun v : E 2 => v 0) v := by fun_prop
      have c1 : ContDiffAt ℝ ∞ (fun v : E 2 => v 1) v := by fun_prop
      exact (c0.add ((hC.contDiffAt.div h1 h2).mul c1)).prodMk
        ((hA.contDiffAt.mul c0).add (h1.mul c1))
    have hsub : Tendsto (fun x => x - x₀) (𝓝 x₀) (𝓝 0) := by
      have : ContinuousAt (fun x : E 2 => x - x₀) x₀ := by fun_prop
      simpa [ContinuousAt] using this
    refine ⟨fun x => p₀ (x - x₀), ?_, by simp [hp₀], ?_, ?_⟩
    · filter_upwards [hsub.eventually hp₀s] with x hx
      exact hx.comp x (contDiffAt_id.sub contDiffAt_const)
    · filter_upwards [hsub.eventually hHq, hsub.eventually hΔ0, hsub.eventually hrne] with x h1 h2 h3
      rw [add_sub_cancel] at h1
      rw [h1]
      have h4 := hrsq _ h2
      simp only [hp₀]
      field_simp
      linear_combination (-(x - x₀) 0 * (x - x₀) 1) * h4
    · -- the derivative at the point
      set l : E 2 →L[ℝ] ℝ × ℝ :=
        ((EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ) + (C 0 / r 0) • EuclideanSpace.proj 1).prod
          (A 0 • (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ) + r 0 • EuclideanSpace.proj 1) with hl
      have hlin : Function.Injective l.toLinearMap := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro v hv
        have h1 : v 0 + C 0 / r 0 * v 1 = 0 := by simpa [hl] using congrArg Prod.fst hv
        have h2 : A 0 * v 0 + r 0 * v 1 = 0 := by simpa [hl] using congrArg Prod.snd hv
        have h3 := hrsq 0 hpos
        have h4 : (r 0 ^ 2 - A 0 * C 0) * v 1 = 0 := by
          field_simp at h1
          linear_combination r 0 * h2 - A 0 * h1
        have h5 : 0 < r 0 ^ 2 - A 0 * C 0 := by
          have h6 := Real.sq_sqrt hpos.le
          have h7 : r 0 ^ 2 - A 0 * C 0 = 2 * √(Δ 0) * (σ * r 0) := by
            simp only [hr]
            simp only [hΔ] at h6 ⊢
            linear_combination (-√(B 0 ^ 2 - A 0 * C 0) ^ 2) * hσ - h6
          rw [h7]; positivity
        have h6 : v 1 = 0 := (mul_eq_zero.mp h4).resolve_left h5.ne'
        have h7 : v 0 = 0 := by rw [h6] at h1; linarith
        ext i; fin_cases i <;> simp [h6, h7]
      set L : E 2 ≃L[ℝ] ℝ × ℝ :=
        (LinearEquiv.ofInjectiveOfFinrankEq l.toLinearMap hlin (by simp)).toContinuousLinearEquiv with hL
      refine ⟨L, ?_⟩
      have hLl : (L : E 2 →L[ℝ] ℝ × ℝ) = l := by ext1 v; rfl
      rw [hLl]
      have g0 : HasFDerivAt (fun v : E 2 => v 0) (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have g1 : HasFDerivAt (fun v : E 2 => v 1) (EuclideanSpace.proj 1 : E 2 →L[ℝ] ℝ) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      have k1 := (((hC.contDiffAt (x := 0)).div hrs.self_of_nhds hr0).differentiableAt
        (by simp)).hasFDerivAt
      have k2 := ((hA.contDiffAt (x := 0)).differentiableAt (by simp)).hasFDerivAt
      have k3 := (hrs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      have h1 := (g0.add (k1.mul g1)).prodMk ((k2.mul g0).add (k3.mul g1))
      have h2 : HasFDerivAt p₀ l 0 := by
        convert h1 using 1
        ext1 v
        simp [hl]
      have h3 : HasFDerivAt (fun x : E 2 => x - x₀) (ContinuousLinearMap.id ℝ (E 2)) x₀ :=
        (hasFDerivAt_id x₀).sub_const x₀
      have h4 : HasFDerivAt p₀ l (x₀ - x₀) := by rw [sub_self]; exact h2
      exact HasFDerivAt.comp (g := p₀) (f := fun x : E 2 => x - x₀) x₀ h4 h3

end SurfaceEmbedding.HeightLift
