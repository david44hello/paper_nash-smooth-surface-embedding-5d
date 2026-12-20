-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbed5D.Defs.Geometry
import SurfaceEmbed5D.Proofs.VecMetricHelpers
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

namespace SurfaceEmbed5D.Core

/-! ### Section 4.1: Properness stability and one-point compactification extension (Proposition 4.2) -/

/-- Part (a): On any topological space `M`, a continuous map `f : M → ℝ^m` within uniform
distance `< 1` of a proper map `f₀ : M → ℝ^m` is proper. -/
lemma proper_of_uniform_close_concrete
    {M : Type*} [TopologicalSpace M] {m : ℕ} (f₀ f : M → Vec m)
    (hprop : IsProperMap f₀) (hcont : Continuous f) (hclose : UniformClose f f₀ 1) :
    IsProperMap f := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨hcont, fun u y hy => ?_⟩
  let e := vecHomeomorphEuc m
  -- Since `f_* u → y`, the open ball `{z | vecDist z y < 1}` lies in `f_* u`.
  have hball_mem : {z : Vec m | vecDist z y < 1} ∈ Filter.map f (u : Filter M) :=
    hy ((isOpen_vecDist_ball y 1).mem_nhds (by simp [vecDist_self]))
  -- On `f⁻¹(B(y, 1))`, we have `vecDist (f₀ p) y ≤ 2`, i.e., `e (f₀ p) ∈ closedBall (e y) 2`.
  have hsub : f ⁻¹' {z : Vec m | vecDist z y < 1} ⊆
      f₀ ⁻¹' (e ⁻¹' Metric.closedBall (e y) 2) := by
    intro p hp
    simp only [Set.mem_preimage, Metric.mem_closedBall]
    have hdist : dist (e (f₀ p)) (e y) = vecDist (f₀ p) y := (vecDist_eq_eucDist (f₀ p) y).symm
    rw [hdist]
    have h1 : vecDist (f₀ p) (f p) < 1 := by
      rw [vecDist_comm]
      exact hclose p
    have h2 : vecDist (f p) y < 1 := hp
    linarith [vecDist_triangle (f₀ p) (f p) y]
  have hclosed_mem : Metric.closedBall (e y) 2 ∈ Filter.map (e ∘ f₀) (u : Filter M) := by
    have h1 : f₀ ⁻¹' (e ⁻¹' Metric.closedBall (e y) 2) ∈ (u : Filter M) :=
      Filter.mem_of_superset (Filter.mem_map.mp hball_mem) hsub
    simpa [Filter.mem_map, Set.preimage_comp] using h1
  have hcomp : IsCompact (Metric.closedBall (e y) 2) := isCompact_closedBall (e y) 2
  -- By compactness, the ultrafilter `u.map (e ∘ f₀)` converges to some `z₀` in the closed ball.
  obtain ⟨z₀, -, hz₀⟩ :=
    hcomp.ultrafilter_le_nhds (u.map (e ∘ f₀)) (Filter.le_principal_iff.mpr hclosed_mem)
  -- Pull back via `e.symm` to get convergence of `u.map f₀` to `e.symm z₀`.
  have hy₀ : ↑(u.map f₀) ≤ nhds (e.symm z₀) := by
    have h : Filter.Tendsto (e.symm ∘ (e ∘ f₀)) (u : Filter M) (nhds (e.symm z₀)) :=
      (e.symm.continuous.tendsto z₀).comp hz₀
    have h' : Filter.Tendsto f₀ (u : Filter M) (nhds (e.symm z₀)) := by
      simpa [Function.comp_def] using h
    exact h'
  -- By properness of `f₀`, `u` converges to some `x ∈ M`.
  obtain ⟨x, _, hx⟩ := (isProperMap_iff_ultrafilter.mp hprop).2 hy₀
  -- By continuity of `f` and Hausdorffness of `Vec m`, `f x = y`.
  have hfx_tendsto : Filter.Tendsto f (u : Filter M) (nhds (f x)) :=
    (hcont.tendsto x).mono_left hx
  have hfx : f x = y := tendsto_nhds_unique hfx_tendsto hy
  exact ⟨x, hfx, hx⟩

/-- Part (b): A continuous injective map `f : M → ℝ⁴` avoiding `0` and tending to `0` along
`Filter.cocompact M` extends to a topological embedding `OnePoint M → ℝ⁴` sending `∞ ↦ 0`.
Hausdorffness of `M` is deduced automatically from the continuous injection `f` into `ℝ⁴`. -/
lemma onepoint_extension_of_cocompact
    {M : Type*} [TopologicalSpace M] (f : M → Vec 4)
    (hcont : Continuous f) (hinj : Function.Injective f)
    (hne0 : ∀ p : M, f p ≠ 0)
    (htend : Filter.Tendsto f (Filter.cocompact M) (nhds 0)) :
    ExtendsToOnePointEmbedding f := by
  have : T2Space M := T2Space.of_injective_continuous hinj hcont
  let F : OnePoint M → Vec 4 := fun x => OnePoint.elim x (0 : Vec 4) f
  have hFcont : Continuous F := by
    rw [OnePoint.continuous_iff]
    refine ⟨?_, hcont⟩
    rw [Filter.coclosedCompact_eq_cocompact]
    exact htend
  have hFinj : Function.Injective F := by
    intro a b hab
    cases a with
    | infty =>
        cases b with
        | infty => rfl
        | coe q =>
            exact absurd hab.symm (hne0 q)
    | coe p =>
        cases b with
        | infty =>
            exact absurd hab (hne0 p)
        | coe q =>
            exact congrArg OnePoint.some (hinj hab)
  have hFemb : Topology.IsEmbedding F :=
    (hFcont.isClosedEmbedding hFinj).isEmbedding
  exact ⟨F, hFemb, fun _ => rfl⟩

/-- Any map `f : M → ℝ⁴` extending continuously to `OnePoint M` (which is compact) is bounded. -/
lemma isBoundedMap_of_extendsToOnePointEmbedding
    {M : Type*} [TopologicalSpace M] {f : M → Vec 4}
    (hext : ExtendsToOnePointEmbedding f) :
    IsBoundedMap f := by
  obtain ⟨F, hFemb, hFeq⟩ := hext
  let e := vecHomeomorphEuc 4
  have hcontN : Continuous (fun x : OnePoint M => vecNorm (F x)) := by
    have hnorm : (fun x : OnePoint M => vecNorm (F x)) = fun x => ‖e (F x)‖ := by
      funext x
      exact vecNorm_eq_eucNorm (F x)
    rw [hnorm]
    exact (e.continuous.comp hFemb.continuous).norm
  obtain ⟨x₀, -, hmax⟩ :=
    isCompact_univ.exists_isMaxOn ⟨OnePoint.infty, Set.mem_univ _⟩ hcontN.continuousOn
  refine ⟨vecNorm (F x₀), fun p => ?_⟩
  rw [← hFeq p]
  exact hmax (Set.mem_univ (OnePoint.some p))

/-- Part (c): If `h : M → ℝ` is proper with `h ≥ 1`, `b > 0` tends to `0` at `+∞`, `aX → 0`
along `cocompact M`, and `|f(p) - (b(h(p)), aX(p))| < b(h(p))/2`, then `f` avoids `0` and tends
to `0` along `cocompact M`, hence extends to a topological embedding of `OnePoint M`. -/
theorem short_start_proper_and_onepoint :
    (∀ {M : Type*} [TopologicalSpace M] {m : ℕ} (f₀ f : M → Vec m),
      IsProperMap f₀ → Continuous f → UniformClose f f₀ 1 → IsProperMap f) ∧
    (∀ {M : Type*} [TopologicalSpace M] (f : M → Vec 4),
      Continuous f → Function.Injective f → (∀ p : M, f p ≠ 0) →
      Filter.Tendsto f (Filter.cocompact M) (nhds 0) →
      ExtendsToOnePointEmbedding f) ∧
    (∀ {M : Type*} [TopologicalSpace M]
      (h : M → ℝ) (b : ℝ → ℝ) (aX : M → Vec 3) (f : M → Vec 4),
      IsProperMap h → (∀ p : M, 1 ≤ h p) →
      (∀ t : ℝ, 0 < b t) → Filter.Tendsto b Filter.atTop (nhds 0) →
      Filter.Tendsto aX (Filter.cocompact M) (nhds 0) →
      Continuous f → Function.Injective f →
      (∀ p : M, vecDist (f p) (Fin.cons (b (h p)) (aX p)) < b (h p) / 2) →
      ExtendsToOnePointEmbedding f) := by
  refine ⟨fun f₀ f hp hc hu => proper_of_uniform_close_concrete f₀ f hp hc hu,
          fun f hc hi hn ht => onepoint_extension_of_cocompact f hc hi hn ht, ?_⟩
  intro M _ h b aX f hprop hge1 hbpos hbtend haXtend hfcont hfinj hclose
  -- Step 1: `f p ≠ 0` everywhere, because `|f p 0 - b (h p)| ≤ vecDist (f p) (b(h p), aX p) < b(h p)/2`.
  have hne0 : ∀ p : M, f p ≠ 0 := by
    intro p hfp0
    have hlt := hclose p
    have hcoord : |f p 0 - b (h p)| ≤ vecDist (f p) (Fin.cons (b (h p)) (aX p)) := by
      have hsq : (f p 0 - b (h p)) ^ 2 ≤
          vecNormSq (fun i => f p i - Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p) i) := by
        unfold vecNormSq vecInner
        have hle := Finset.single_le_sum
          (f := fun i : Fin 4 =>
            (f p i - Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p) i) *
            (f p i - Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p) i))
          (fun i _ => mul_self_nonneg _) (Finset.mem_univ (0 : Fin 4))
        simpa [sq] using hle
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs] at this
    have h0val : f p 0 = 0 := congrFun hfp0 0
    rw [h0val, zero_sub, abs_neg, abs_of_pos (hbpos (h p))] at hcoord
    linarith [hbpos (h p)]
  -- Step 2: `h p → +∞` along `cocompact M` since `h` is proper and `h ≥ 1`.
  have hh_atTop : Filter.Tendsto h (Filter.cocompact M) Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    have hcomp : IsCompact (h ⁻¹' Set.Icc (1 : ℝ) (max 1 R)) :=
      hprop.isCompact_preimage isCompact_Icc
    have hmem : (h ⁻¹' Set.Icc (1 : ℝ) (max 1 R))ᶜ ∈ Filter.cocompact M :=
      Filter.mem_cocompact.mpr ⟨h ⁻¹' Set.Icc (1 : ℝ) (max 1 R), hcomp, Set.Subset.rfl⟩
    refine Filter.mem_of_superset hmem (fun p hp => ?_)
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Icc, not_and_or, not_le] at hp
    rcases hp with hlt1 | hgt
    · exact absurd (hge1 p) (not_le.mpr hlt1)
    · exact le_trans (le_max_right 1 R) hgt.le
  -- Step 3: `b ∘ h → 0` along `cocompact M`.
  have hbh_zero : Filter.Tendsto (fun p => b (h p)) (Filter.cocompact M) (nhds 0) :=
    hbtend.comp hh_atTop
  -- Step 4: `(b ∘ h, aX) → 0` along `cocompact M`, and `vecDist (f p) (b(h p), aX p) < b(h p)/2 → 0`,
  -- hence `f → 0` along `cocompact M`.
  have hftend : Filter.Tendsto f (Filter.cocompact M) (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hbh_ev : ∀ᶠ p in Filter.cocompact M, |b (h p)| < ε / 2 := by
      have := (Metric.tendsto_nhds.mp hbh_zero) (ε / 2) (half_pos hε)
      filter_upwards [this] with p hp
      simpa [Real.dist_eq] using hp
    have hbase_ev : ∀ᶠ p in Filter.cocompact M,
        |Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p) i| < ε / 2 := by
      refine Fin.cases ?_ ?_ i
      · simpa using hbh_ev
      · intro j
        have hj := (tendsto_pi_nhds.mp haXtend) j
        have := (Metric.tendsto_nhds.mp hj) (ε / 2) (half_pos hε)
        filter_upwards [this] with p hp
        simpa [Real.dist_eq] using hp
    filter_upwards [hbh_ev, hbase_ev] with p hbp hbi
    have hcoord : |f p i - Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p) i| ≤
        vecDist (f p) (Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p)) := by
      have hsq : (f p i - Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p) i) ^ 2 ≤
          vecNormSq (fun j => f p j - Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p) j) := by
        unfold vecNormSq vecInner
        have hle := Finset.single_le_sum
          (f := fun j : Fin 4 =>
            (f p j - Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p) j) *
            (f p j - Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p) j))
          (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
        simpa [sq] using hle
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs] at this
    have hdiff : |f p i - Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p) i| < ε / 2 := by
      have hb_abs : b (h p) < ε / 2 := by rwa [abs_of_pos (hbpos (h p))] at hbp
      linarith [hclose p, hbpos (h p)]
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    have htri : |f p i| ≤
        |f p i - Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p) i| +
        |Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p) i| := by
      have := abs_add_le (f p i - Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p) i)
        (Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p) i)
      simpa using this
    linarith
  exact onepoint_extension_of_cocompact f hfcont hfinj hne0 hftend

end SurfaceEmbed5D.Core
