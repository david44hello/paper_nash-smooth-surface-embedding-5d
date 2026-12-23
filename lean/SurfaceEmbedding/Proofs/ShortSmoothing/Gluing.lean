-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.TensorBasics

@[expose] public section

/-!
# Gluing of maps with a partition of unity

The derivative of a sum `∑ χᵢ hᵢ`, where the smooth functions `χᵢ` have the sum 1, is bounded by the
derivatives of the maps `hᵢ` and by their distances to a fixed map.
-/

namespace SurfaceEmbedding.ShortSmoothing

open Set Metric Filter Topology Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {m : ℕ}

theorem dmap_eq_mvfderiv (f : M → E m) (q : M) (v : TangentSpace (𝓡 2) q) :
    dmap f q v = mvfderiv (𝓡 2) f q v := rfl

/-- The derivative of a function vanishes off its support. -/
theorem mvfderiv_eq_zero {χ : M → ℝ} {q : M} (hq : q ∉ tsupport χ) (v : TangentSpace (𝓡 2) q) :
    mvfderiv (𝓡 2) χ q v = 0 := by
  have h0 : χ =ᶠ[𝓝 q] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hq
  have h5 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) χ q = 0 := by
    rw [h0.mfderiv_eq, mfderiv_const]
    exact ContinuousLinearMap.comp_zero _
  exact congrArg (fun L => L v) h5

/-- One term of the sum, with a constant subtracted. It is differentiable also where the map is not,
off the support of the cutoff. -/
theorem hasDeriv_term {χ : M → ℝ} (hχ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ χ) {h : M → E m} {q : M}
    (hh : q ∈ tsupport χ → MDifferentiableAt (𝓡 2) (𝓡 m) h q) (c : E m) :
    MDifferentiableAt (𝓡 2) (𝓡 m) (fun p => χ p • (h p - c)) q ∧
      ∀ v : TangentSpace (𝓡 2) q, mvfderiv (𝓡 2) (fun p => χ p • (h p - c)) q v =
        χ q • mvfderiv (𝓡 2) h q v + mvfderiv (𝓡 2) χ q v • (h q - c) := by
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) χ q := (hχ q).mdifferentiableAt (by simp)
  by_cases hq : q ∈ tsupport χ
  · have hc : MDifferentiableAt (𝓡 2) (𝓡 m) (fun _ : M => c) q := mdifferentiableAt_const
    have h2 : MDifferentiableAt (𝓡 2) (𝓡 m) (fun p => h p - c) q := (hh hq).sub hc
    refine ⟨h1.smul h2, fun v => ?_⟩
    rw [mvfderiv_fun_smul h1 h2, mvfderiv_fun_sub (hh hq) hc, mvfderiv_const]
    simp
  · have h0 : χ =ᶠ[𝓝 q] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hq
    have h3 : (fun p => χ p • (h p - c)) =ᶠ[𝓝 q] fun _ => (0 : E m) := by
      filter_upwards [h0] with p hp
      rw [hp, zero_smul]
    refine ⟨mdifferentiableAt_const.congr_of_eventuallyEq h3, fun v => ?_⟩
    have h4 : mvfderiv (𝓡 2) χ q v = 0 := mvfderiv_eq_zero hq v
    have h6 : mvfderiv (𝓡 2) (fun p => χ p • (h p - c)) q v = 0 := by
      have h7 : mfderiv (𝓡 2) (𝓡 m) (fun p => χ p • (h p - c)) q = 0 := by
        rw [h3.mfderiv_eq, mfderiv_const]
        exact ContinuousLinearMap.comp_zero _
      exact congrArg (fun L => L v) h7
    rw [h6, h4, h0.eq_of_nhds]
    simp

/-- The derivative of a finite sum. -/
theorem mvfderiv_finset_sum {ι : Type*} (s : Finset ι) {F : ι → M → E m} {q : M}
    (hF : ∀ i ∈ s, MDifferentiableAt (𝓡 2) (𝓡 m) (F i) q) (v : TangentSpace (𝓡 2) q) :
    MDifferentiableAt (𝓡 2) (𝓡 m) (fun p => ∑ i ∈ s, F i p) q ∧
      mvfderiv (𝓡 2) (fun p => ∑ i ∈ s, F i p) q v = ∑ i ∈ s, mvfderiv (𝓡 2) (F i) q v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨mdifferentiableAt_const, ?_⟩
    rw [mvfderiv_const]
    rfl
  | insert i s hi ih =>
    have h1 := hF i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    refine ⟨h1.add h2.1, ?_⟩
    rw [mvfderiv_fun_add h1 h2.1, add_apply, h2.2]

/-- The derivative of the glued map. The constant `c` drops out since the `χᵢ` have the sum 1. -/
theorem dmap_glue {ι : Type*} [Fintype ι] {χ : ι → M → ℝ} {h : ι → M → E m} {q : M}
    (hχ : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (χ i)) (h1 : ∀ p, ∑ i, χ i p = 1)
    (hh : ∀ i, q ∈ tsupport (χ i) → MDifferentiableAt (𝓡 2) (𝓡 m) (h i) q) (c : E m)
    (v : TangentSpace (𝓡 2) q) :
    dmap (fun p => ∑ i, χ i p • h i p) q v =
      ∑ i, (χ i q • dmap (h i) q v + mvfderiv (𝓡 2) (χ i) q v • (h i q - c)) := by
  have hsum := mvfderiv_finset_sum Finset.univ
    (fun i _ => (hasDeriv_term (hχ i) (hh i) c).1) v
  have h2 : (fun p => ∑ i, χ i p • h i p) = fun p => (∑ i, χ i p • (h i p - c)) + c := by
    funext p
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1 p, one_smul,
      sub_add_cancel]
  have hc : MDifferentiableAt (𝓡 2) (𝓡 m) (fun _ : M => c) q := mdifferentiableAt_const
  rw [dmap_eq_mvfderiv, h2, mvfderiv_fun_add hsum.1 hc, mvfderiv_const, add_zero, hsum.2]
  exact Finset.sum_congr rfl fun i _ => (hasDeriv_term (hχ i) (hh i) c).2 v

variable [IsManifold (𝓡 2) ∞ M]

/-- On a closed surface the derivative of a smooth function is bounded in the metric. -/
theorem exists_bound_deriv [CompactSpace M] (g : Met M) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ χ) :
    ∃ C, 0 ≤ C ∧ ∀ (q : M) (v : TangentSpace (𝓡 2) q),
      |mvfderiv (𝓡 2) χ q v| ≤ C * √(g.inner q v v) := by
  let w : E 1 := EuclideanSpace.single 0 1
  have hw : ‖w‖ = 1 := by simp [w]
  have hF : Smooth fun p => χ p • w := hχ.smul contMDiff_const
  obtain ⟨C, hC, hb⟩ := exists_bound_of_compact g (isSmoothSym_gam hF)
  refine ⟨√C, Real.sqrt_nonneg C, fun q v => ?_⟩
  have h1 : dmap (fun p => χ p • w) q v = mvfderiv (𝓡 2) χ q v • w := by
    have h2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) χ q := (hχ q).mdifferentiableAt (by simp)
    rw [dmap_eq_mvfderiv, mvfderiv_fun_smul h2 mdifferentiableAt_const, mvfderiv_const]
    simp
  have h3 : gam (fun p => χ p • w) q v v = mvfderiv (𝓡 2) χ q v ^ 2 := by
    change inner ℝ (dmap (fun p => χ p • w) q v) (dmap (fun p => χ p • w) q v) = _
    rw [h1, real_inner_self_eq_norm_sq, norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs]
  have h4 := (le_abs_self _).trans (hb q v)
  rw [h3] at h4
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hC.le]
  exact Real.sqrt_le_sqrt h4

/-- A finite family of functions has a common bound. -/
theorem exists_bound_deriv_family [CompactSpace M] (g : Met M) {ι : Type*} [Fintype ι]
    {χ : ι → M → ℝ} (hχ : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (χ i)) :
    ∃ C, 0 ≤ C ∧ ∀ (i : ι) (q : M) (v : TangentSpace (𝓡 2) q),
      |mvfderiv (𝓡 2) (χ i) q v| ≤ C * √(g.inner q v v) := by
  choose C hC hb using fun i => exists_bound_deriv g (hχ i)
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, fun i q v => (hb i q v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)) (Real.sqrt_nonneg _)

/-- A finite partition of unity subordinate to a family of open neighbourhoods. -/
theorem exists_finite_partition [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {U : M → Set M} (hU : ∀ p, IsOpen (U p)) (hp : ∀ p, p ∈ U p) :
    ∃ (t : Finset M) (χ : t → M → ℝ), (∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (χ i)) ∧
      (∀ i p, 0 ≤ χ i p) ∧ (∀ p, ∑ i, χ i p = 1) ∧ ∀ i, tsupport (χ i) ⊆ U i := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    fun p _ => mem_iUnion.mpr ⟨p, hp p⟩
  have ht' : (univ : Set M) ⊆ ⋃ i : t, U i := fun p hpu => by
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp (ht hpu)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hpi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2) isClosed_univ
    (fun i : t => U i) (fun i => hU i) ht'
  refine ⟨t, fun i => ρ i, fun i => (ρ i).contMDiff, fun i p => ρ.nonneg i p, fun p => ?_, hρ⟩
  rw [← finsum_eq_sum_of_fintype]
  exact ρ.sum_eq_one (mem_univ p)

end SurfaceEmbedding.ShortSmoothing
