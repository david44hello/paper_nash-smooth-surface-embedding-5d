-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# Integrals that depend smoothly on a parameter

The integral over a compact interval of a smooth function `f(p, t)` is a smooth function of the parameter `p`,
on an open set of parameters in a finite dimensional space. The same holds for the primitive in `t`.
-/

namespace SurfaceEmbedding.Expansion

open Set Topology Filter MeasureTheory
open scoped ContDiff

section Param

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {O : Set P}

/-- A continuous function of a parameter and a real variable is bounded near a parameter, uniformly over a
compact interval. -/
theorem exists_local_bound {Y : Type*} [NormedAddCommGroup Y] {g : P × ℝ → Y} (hO : IsOpen O)
    (hg : ContinuousOn g (O ×ˢ univ)) {p : P} (hp : p ∈ O) (a b : ℝ) :
    ∃ ε > 0, ∃ C : ℝ, Metric.ball p ε ⊆ O ∧ ∀ q ∈ Metric.ball p ε, ∀ t ∈ uIcc a b, ‖g (q, t)‖ ≤ C := by
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  obtain ⟨ε, hε, hεO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hp)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p ε).prod (isCompact_uIcc (a := a) (b := b)))
    |>.exists_bound_of_continuousOn (hg.mono fun w hw => ⟨hεO hw.1, mem_univ _⟩)
  exact ⟨ε, hε, C, Metric.ball_subset_closedBall.trans hεO, fun q hq t ht =>
    hC (q, t) ⟨Metric.ball_subset_closedBall hq, ht⟩⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
theorem continuous_slice {Y : Type*} [TopologicalSpace Y] {g : P × ℝ → Y}
    (hg : ContinuousOn g (O ×ˢ univ)) {p : P} (hp : p ∈ O) : Continuous fun t => g (p, t) :=
  continuousOn_univ.1 (hg.comp (by fun_prop) fun _ _ => ⟨hp, mem_univ _⟩)

theorem continuousOn_integral {f : P × ℝ → X} (hO : IsOpen O) (hf : ContinuousOn f (O ×ˢ univ))
    (a b : ℝ) : ContinuousOn (fun q => ∫ t in a..b, f (q, t)) O := by
  intro p hp
  obtain ⟨ε, hε, C, hεO, hC⟩ := exists_local_bound hO hf hp a b
  have hn : Metric.ball p ε ∈ 𝓝 p := Metric.ball_mem_nhds p hε
  refine ContinuousAt.continuousWithinAt ?_
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => C) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hn] with q hq using (continuous_slice hf (hεO hq)).aestronglyMeasurable
  · filter_upwards [hn] with q hq
    exact .of_forall fun t ht => hC q hq t (uIoc_subset_uIcc ht)
  · refine .of_forall fun t _ => ?_
    exact ContinuousAt.comp (f := fun q => (q, t)) (g := f)
      (hf.continuousAt ((hO.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)) (by fun_prop)

/-- Differentiation under the integral. -/
theorem hasFDerivAt_integral {f : P × ℝ → X} (hO : IsOpen O) (hf : ContDiffOn ℝ 1 f (O ×ˢ univ))
    {p : P} (hp : p ∈ O) (a b : ℝ) :
    HasFDerivAt (fun q => ∫ t in a..b, f (q, t))
      (∫ t in a..b, (fderiv ℝ f (p, t)).comp (ContinuousLinearMap.inl ℝ P ℝ)) p := by
  have hO' : IsOpen (O ×ˢ (univ : Set ℝ)) := hO.prod isOpen_univ
  have hd : ContinuousOn (fun w => (fderiv ℝ f w).comp (ContinuousLinearMap.inl ℝ P ℝ)) (O ×ˢ univ) :=
    (hf.continuousOn_fderiv_of_isOpen hO' le_rfl).clm_comp continuousOn_const
  obtain ⟨ε, hε, C, hεO, hC⟩ := exists_local_bound hO hd hp a b
  have hn : Metric.ball p ε ∈ 𝓝 p := Metric.ball_mem_nhds p hε
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun q t => f (q, t))
    (F' := fun q t => (fderiv ℝ f (q, t)).comp (ContinuousLinearMap.inl ℝ P ℝ))
    (bound := fun _ => C) hn ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hn] with q hq
    exact (continuous_slice hf.continuousOn (hεO hq)).aestronglyMeasurable
  · exact (continuous_slice hf.continuousOn hp).intervalIntegrable _ _
  · exact (continuous_slice hd hp).aestronglyMeasurable
  · exact .of_forall fun t ht q hq => hC q hq t (uIoc_subset_uIcc ht)
  · refine .of_forall fun t _ q hq => ?_
    have h1 : HasFDerivAt f (fderiv ℝ f (q, t)) (q, t) :=
      ((hf.contDiffAt (hO'.mem_nhds ⟨hεO hq, mem_univ t⟩)).differentiableAt (by simp)).hasFDerivAt
    exact h1.comp q (hasFDerivAt_prodMk_left q t)

theorem contDiffOn_integral_nat (hO : IsOpen O) (n : ℕ) : ∀ {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : P × ℝ → X}, ContDiffOn ℝ n f (O ×ˢ univ) → ∀ a b : ℝ,
      ContDiffOn ℝ n (fun q => ∫ t in a..b, f (q, t)) O := by
  have hO' : IsOpen (O ×ˢ (univ : Set ℝ)) := hO.prod isOpen_univ
  induction n with
  | zero =>
    intro X _ _ f hf a b
    exact contDiffOn_zero.2 (continuousOn_integral hO (contDiffOn_zero.1 hf) a b)
  | succ n ih =>
    intro X _ _ f hf a b
    have h1 : ContDiffOn ℝ 1 f (O ×ˢ univ) := hf.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    have h2 := fun p hp => hasFDerivAt_integral hO h1 (p := p) hp a b
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hO]
    refine ⟨fun p hp => (h2 p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have h3 : ContDiffOn ℝ n (fun w => (fderiv ℝ f w).comp (ContinuousLinearMap.inl ℝ P ℝ))
        (O ×ˢ univ) :=
      (hf.fderiv_of_isOpen hO' (by exact_mod_cast le_rfl)).clm_comp contDiffOn_const
    exact (ih h3 a b).congr fun p hp => (h2 p hp).fderiv

/-- The integral of a smooth function over a compact interval is smooth in the parameter. -/
theorem contDiffOn_integral {f : P × ℝ → X} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f (O ×ˢ univ))
    (a b : ℝ) : ContDiffOn ℝ ∞ (fun q => ∫ t in a..b, f (q, t)) O :=
  contDiffOn_infty.2 fun n => contDiffOn_integral_nat hO n (contDiffOn_infty.1 hf n) a b

/-- The primitive of a smooth function is smooth in the parameter and the variable. -/
theorem contDiffOn_primitive {f : P × ℝ → X} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f (O ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun w : P × ℝ => ∫ t in (0 : ℝ)..w.2, f (w.1, t)) (O ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun w : (P × ℝ) × ℝ => f (w.1.1, w.1.2 * w.2)) ((O ×ˢ univ) ×ˢ univ) :=
    hf.comp (by fun_prop) fun w hw => ⟨hw.1.1, mem_univ _⟩
  refine (contDiffOn_snd.smul (contDiffOn_integral (hO.prod isOpen_univ) h1 0 1)).congr ?_
  intro w _
  have h2 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun t => f (w.1, t)) w.2
  rw [mul_zero, mul_one] at h2
  exact h2.symm

end Param

end SurfaceEmbedding.Expansion
