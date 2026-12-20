-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbed5D.Defs.Geometry
public import SurfaceEmbed5D.Defs.SurfaceModel
public import SurfaceEmbed5D.Defs.Inputs
import SurfaceEmbed5D.Proofs.VecMetricHelpers
import SurfaceEmbed5D.Proofs.ShortStartAnalysis
import Mathlib.Topology.Order.Compact

@[expose] public section

namespace SurfaceEmbed5D.Proofs

open scoped BigOperators
open SurfaceEmbed5D.Core

/-! ### Proofs of all paper deductions (Lemmas, Propositions, Corollaries, and Main Theorems) -/

/-- Lemma 2.3 (prepared finite sequence on a closed surface): proved by induction on the number
of remaining disks `n`, splitting the tolerance evenly across steps and concatenating fixed-`u`
lift isotopies. -/
theorem lemma_2_3_prepared
    (T : SurfaceTheory) (A : AssemblyInputs T)
    {S : T.Surface} {k : ℕ} (g : T.Metric S)
    (F : T.Carrier S → Vec 4) (u : T.Carrier S → Vec k) (n : ℕ)
    (hclosed : T.isClosed S) (hprep : A.PreparedState g F u n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : T.Carrier S → Vec 4,
      T.IsImmersion f ∧ T.pullbackMetric f = g ∧
      UniformClose f F ε ∧ T.IsEmbeddedLift f u ∧ T.LiftIsotopicFixedU F f u := by
  induction n generalizing F ε with
  | zero =>
      obtain ⟨himm, hmet, hlift⟩ := A.prepared_zero hprep
      refine ⟨F, himm, hmet, ?_, hlift, T.liftIsotopic_refl F u⟩
      intro p
      simpa [vecDist_self] using hε
  | succ m ih =>
      have hhalf : 0 < ε / 2 := half_pos hε
      obtain ⟨F₁, hprep₁, hclose₁, hiso₁⟩ := A.primitive_step hclosed hprep (ε / 2) hhalf
      obtain ⟨f, himm, hmet, hclose₂, hlift, hiso₂⟩ := ih F₁ hprep₁ (ε / 2) hhalf
      refine ⟨f, himm, hmet, ?_, hlift, T.liftIsotopic_trans hiso₁ hiso₂⟩
      have hsum := uniformClose_trans hclose₁ hclose₂
      simpa [add_halves] using hsum

/-- Proposition 2.1 (closed surface assembly with fixed extra coordinates `u`). -/
theorem prop_2_1_assembly_closed
    (T : SurfaceTheory) (A : AssemblyInputs T)
    {S : T.Surface} {k : ℕ} (g : T.Metric S)
    (F : T.Carrier S → Vec 4) (u : T.Carrier S → Vec k) (η : T.Carrier S → ℝ)
    (hclosed : T.isClosed S) (himm : T.IsImmersion F)
    (hshort : T.metricLt (T.pullbackMetric F) g) (hlift : T.IsEmbeddedLift F u)
    (hnorm : T.HasSmoothUnitNormal F) (hη : T.IsPositiveTolerance η) :
    ∃ f : T.Carrier S → Vec 4,
      T.IsImmersion f ∧ T.pullbackMetric f = g ∧
      FineClose f F η ∧ T.IsEmbeddedLift f u ∧ T.LiftIsotopicFixedU F f u := by
  let : TopologicalSpace (T.Carrier S) := T.topSpace S
  have : CompactSpace (T.Carrier S) := T.closed_compact S hclosed
  obtain ⟨ε, hεpos, hεle⟩ := exists_pos_lower_bound_of_compact η hη.1 hη.2
  have hhalf : 0 < ε / 2 := half_pos hεpos
  obtain ⟨F₀, n, hprep, hclose₀, hiso₀⟩ :=
    A.closed_prepare hclosed himm hshort hlift hnorm (ε / 2) hhalf
  obtain ⟨f, himm', hmet', hclose₁, hlift', hiso₁⟩ :=
    lemma_2_3_prepared T A g F₀ u n hclosed hprep (ε / 2) hhalf
  refine ⟨f, himm', hmet', ?_, hlift', T.liftIsotopic_trans hiso₀ hiso₁⟩
  have hunif : UniformClose f F ε := by
    have hsum := uniformClose_trans hclose₀ hclose₁
    simpa [add_halves] using hsum
  exact fineClose_of_uniformClose_le hunif hεle

/-- Dyadic sum bound `∑_{j=0}^{m-1} (1/2)^(j + 3) ≤ 1 / 4`. -/
private lemma dyadic_sum_le_quarter (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 3) ≤ 1 / 4 := by
  have hexact : ∀ s : ℕ,
      ∑ j ∈ Finset.range s, (1 / 2 : ℝ) ^ (j + 3) =
        (1 / 4 : ℝ) - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
        rw [Finset.sum_range_succ, ih]
        have hpow1 : (1 / 2 : ℝ) ^ (s + 3) = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ s := by
          rw [pow_add]
          norm_num
          ring
        have hpow2 : (1 / 2 : ℝ) ^ (s + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ s := by
          rw [pow_succ]
          ring
        rw [hpow1, hpow2]
        ring
  rw [hexact m]
  have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by positivity
  linarith

/-- Proposition 2.1 (open surface assembly with fixed extra coordinates `u`):
constructs the iterative exhaustion sequence `F_j` from `open_prepare` and `open_step`,
passes to the smooth limit `f` via `open_limit`, and proves the dyadic fine `C⁰` tolerance
bound `|f(p) - F(p)| ≤ |f(p) - F₀(p)| + |F₀(p) - F(p)| ≤ η(p)/4 + η(p)/2 < η(p)`. -/
theorem prop_2_1_assembly_open
    (T : SurfaceTheory) (A : AssemblyInputs T)
    {S : T.Surface} {k : ℕ} (g : T.Metric S)
    (F : T.Carrier S → Vec 4) (u : T.Carrier S → Vec k) (η : T.Carrier S → ℝ)
    (hopen : T.isOpen S) (himm : T.IsImmersion F)
    (hshort : T.metricLt (T.pullbackMetric F) g) (hlift : T.IsEmbeddedLift F u)
    (hnorm : T.HasSmoothUnitNormal F) (hη : T.IsPositiveTolerance η) :
    ∃ f : T.Carrier S → Vec 4,
      T.IsImmersion f ∧ T.pullbackMetric f = g ∧
      FineClose f F η ∧ T.IsEmbeddedLift f u := by
  obtain ⟨F₀, hstate₀, hclose₀⟩ :=
    A.open_prepare hopen himm hshort hlift hnorm hη
  -- Build the sequence `seq : ℕ → { G : T.Carrier S → Vec 4 // A.OpenStepState g G u j }` recursively.
  let stepFn : ∀ (j : ℕ) (prev : { G : T.Carrier S → Vec 4 // A.OpenStepState g G u j }),
      { G' : T.Carrier S → Vec 4 // A.OpenStepState g G' u (j + 1) ∧
        A.OpenStepRel g prev.1 G' u j ∧
        FineClose G' prev.1 (fun p => (1 / 2 : ℝ) ^ (j + 3) * η p) } :=
    fun j ⟨G, hG⟩ =>
      let hex := A.open_step j hopen hG hη
      ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let seq : ∀ (j : ℕ), { G : T.Carrier S → Vec 4 // A.OpenStepState g G u j } :=
    Nat.rec ⟨F₀, hstate₀⟩ (fun j prev =>
      let nxt := stepFn j prev
      ⟨nxt.1, nxt.2.1⟩)
  let Fseq : ℕ → T.Carrier S → Vec 4 := fun j => (seq j).1
  have hstates : ∀ j : ℕ, A.OpenStepState g (Fseq j) u j := fun j => (seq j).2
  have hrels : ∀ j : ℕ, A.OpenStepRel g (Fseq j) (Fseq (j + 1)) u j :=
    fun j => (stepFn j (seq j)).2.2.1
  have hsteps : ∀ j : ℕ,
      FineClose (Fseq (j + 1)) (Fseq j) (fun p => (1 / 2 : ℝ) ^ (j + 3) * η p) :=
    fun j => (stepFn j (seq j)).2.2.2
  obtain ⟨f, himm', hmet', hlift', htend⟩ :=
    A.open_limit Fseq hopen hη hstates hrels hsteps
  -- Prove `vecDist (Fseq j p) (F₀ p) ≤ (1 / 4) * η p` for every `j` and `p`.
  have hbound_seq : ∀ (j : ℕ) (p : T.Carrier S),
      vecDist (Fseq j p) (F₀ p) ≤ (∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ (i + 3)) * η p := by
    intro j p
    induction j with
    | zero =>
        change vecDist (F₀ p) (F₀ p) ≤ (∑ i ∈ Finset.range 0, (1 / 2 : ℝ) ^ (i + 3)) * η p
        simp [vecDist_self]
    | succ j ih =>
        have htri := vecDist_triangle (Fseq (j + 1) p) (Fseq j p) (F₀ p)
        have hst := (hsteps j p).le
        rw [Finset.sum_range_succ, add_mul]
        linarith
  have hfine : FineClose f F η := by
    intro p
    let e := vecHomeomorphEuc 4
    have hdist_lim : Filter.Tendsto (fun j => dist (e (Fseq j p)) (e (F₀ p)))
        Filter.atTop (nhds (dist (e (f p)) (e (F₀ p)))) :=
      ((e.continuous.tendsto (f p)).comp (htend p)).dist tendsto_const_nhds
    have hlim_le : vecDist (f p) (F₀ p) ≤ (1 / 4 : ℝ) * η p := by
      rw [vecDist_eq_eucDist]
      refine le_of_tendsto hdist_lim (Filter.Eventually.of_forall (fun j => ?_))
      have hdist_eq : dist (e (Fseq j p)) (e (F₀ p)) = vecDist (Fseq j p) (F₀ p) :=
        (vecDist_eq_eucDist (Fseq j p) (F₀ p)).symm
      rw [hdist_eq]
      have h1 := hbound_seq j p
      have h2 := mul_le_mul_of_nonneg_right (dyadic_sum_le_quarter j) (hη.2 p).le
      linarith
    have htri := vecDist_triangle (f p) (F₀ p) (F p)
    have h0 := hclose₀ p
    linarith [hη.2 p]
  exact ⟨f, himm', hmet', hfine, hlift'⟩

/-- Proposition 3.1 (placing the normal Euler class in negative curvature):
splits on `e(F) = 0` (via Euler-zero normal section + Proposition 2.1) versus `e(F) ≠ 0`
(via negative-curvature local core preparation + Lemma 2.3). -/
theorem prop_3_1_negative
    (T : SurfaceTheory) (A : AssemblyInputs T) (N : NegativeCurvInputs T A)
    {S : T.Surface} {k : ℕ} (g : T.Metric S)
    (F : T.Carrier S → Vec 4) (u : T.Carrier S → Vec k)
    (hclosed : T.isClosed S) (hconn : T.isConnected S) (himm : T.IsImmersion F)
    (hshort : T.metricLt (T.pullbackMetric F) g) (hlift : T.IsEmbeddedLift F u)
    (hneg : T.HasNegCurvSomewhere g) (ε : ℝ) (hε : 0 < ε) :
    ∃ F' : T.Carrier S → Vec 4,
      T.IsImmersion F' ∧ T.pullbackMetric F' = g ∧
      UniformClose F' F ε ∧ T.IsEmbeddedLift F' u ∧ T.LiftIsotopicFixedU F F' u := by
  by_cases he : T.normalEuler F = 0
  · have hnorm := N.euler_zero_has_normal hclosed hconn himm he
    let : TopologicalSpace (T.Carrier S) := T.topSpace S
    have hη : T.IsPositiveTolerance (fun _ : T.Carrier S => ε) :=
      ⟨continuous_const, fun _ => hε⟩
    obtain ⟨F', himm', hmet', hfine', hlift', hiso'⟩ :=
      prop_2_1_assembly_closed T A g F u (fun _ => ε) hclosed himm hshort hlift hnorm hη
    exact ⟨F', himm', hmet', hfine', hlift', hiso'⟩
  · have hhalf : 0 < ε / 2 := half_pos hε
    obtain ⟨F₀, n, hprep, hclose₀, hiso₀⟩ :=
      N.negative_core_prepare hclosed hconn himm hshort hlift hneg he (ε / 2) hhalf
    obtain ⟨F', himm', hmet', hclose₁, hlift', hiso₁⟩ :=
      lemma_2_3_prepared T A g F₀ u n hclosed hprep (ε / 2) hhalf
    refine ⟨F', himm', hmet', ?_, hlift', T.liftIsotopic_trans hiso₀ hiso₁⟩
    have hsum := uniformClose_trans hclose₀ hclose₁
    simpa [add_halves] using hsum

/-- Theorem 1.2(1): four-dimensional fine `C⁰` approximation on connected open surfaces. -/
theorem theorem_1_2_part1_open
    (T : SurfaceTheory) (I : PaperInputs T)
    {S : T.Surface} (g : T.Metric S) (f₀ : T.Carrier S → Vec 4) (η : T.Carrier S → ℝ)
    (_hconn : T.isConnected S) (hopen : T.isOpen S)
    (hemb : T.IsSmoothEmbedding f₀) (hshort : T.IsStrictlyShort g f₀)
    (hη : T.IsPositiveTolerance η) :
    ∃ f : T.Carrier S → Vec 4,
      T.IsIsometricEmbedding g f ∧ FineClose f f₀ η := by
  have himm : T.IsImmersion f₀ := hemb.1
  have hlt : T.metricLt (T.pullbackMetric f₀) g :=
    (T.strictlyShort_iff_metricLt_immersion himm).mp hshort
  have hlift : T.IsEmbeddedLift f₀ (zeroExtra : T.Carrier S → Vec 0) := by
    unfold SurfaceTheory.IsEmbeddedLift
    rw [T.liftMap_zeroExtra_eq]
    exact hemb
  have hnorm : T.HasSmoothUnitNormal f₀ := I.openNormal.open_has_unit_normal hopen himm
  obtain ⟨f, _himm', hmet', hfine', hlift'⟩ :=
    prop_2_1_assembly_open T I.assembly g f₀ zeroExtra η hopen himm hlt hlift hnorm hη
  have hemb' : T.IsSmoothEmbedding f := by
    unfold SurfaceTheory.IsEmbeddedLift at hlift'
    rwa [T.liftMap_zeroExtra_eq] at hlift'
  exact ⟨f, ⟨hemb', hmet'⟩, hfine'⟩

/-- Theorem 1.2(2): four-dimensional fine `C⁰` approximation and smooth isotopy on closed
connected surfaces when `e(f₀) = 0`. -/
theorem theorem_1_2_part2_euler_zero
    (T : SurfaceTheory) (I : PaperInputs T)
    {S : T.Surface} (g : T.Metric S) (f₀ : T.Carrier S → Vec 4) (η : T.Carrier S → ℝ)
    (hconn : T.isConnected S) (hclosed : T.isClosed S)
    (hemb : T.IsSmoothEmbedding f₀) (hshort : T.IsStrictlyShort g f₀)
    (heuler : T.normalEuler f₀ = 0) (hη : T.IsPositiveTolerance η) :
    ∃ f : T.Carrier S → Vec 4,
      T.IsIsometricEmbedding g f ∧ FineClose f f₀ η ∧ T.SmoothIsotopic f₀ f := by
  have himm : T.IsImmersion f₀ := hemb.1
  have hlt : T.metricLt (T.pullbackMetric f₀) g :=
    (T.strictlyShort_iff_metricLt_immersion himm).mp hshort
  have hlift : T.IsEmbeddedLift f₀ (zeroExtra : T.Carrier S → Vec 0) := by
    unfold SurfaceTheory.IsEmbeddedLift
    rw [T.liftMap_zeroExtra_eq]
    exact hemb
  have hnorm : T.HasSmoothUnitNormal f₀ :=
    I.negCurv.euler_zero_has_normal hclosed hconn himm heuler
  obtain ⟨f, _himm', hmet', hfine', hlift', hiso'⟩ :=
    prop_2_1_assembly_closed T I.assembly g f₀ zeroExtra η hclosed himm hlt hlift hnorm hη
  have hemb' : T.IsSmoothEmbedding f := by
    unfold SurfaceTheory.IsEmbeddedLift at hlift'
    rwa [T.liftMap_zeroExtra_eq] at hlift'
  have hiso : T.SmoothIsotopic f₀ f := by
    have h := T.liftIsotopic_to_smoothIsotopic hiso'
    rwa [T.liftMap_zeroExtra_eq, T.liftMap_zeroExtra_eq] at h
  exact ⟨f, ⟨hemb', hmet'⟩, hfine', hiso⟩

/-- Theorem 1.2(3): four-dimensional fine `C⁰` approximation (with smooth isotopy when closed)
on any connected surface with `K_g(p) < 0` somewhere. -/
theorem theorem_1_2_part3_neg_curv
    (T : SurfaceTheory) (I : PaperInputs T)
    {S : T.Surface} (g : T.Metric S) (f₀ : T.Carrier S → Vec 4) (η : T.Carrier S → ℝ)
    (hconn : T.isConnected S)
    (hemb : T.IsSmoothEmbedding f₀) (hshort : T.IsStrictlyShort g f₀)
    (hneg : T.HasNegCurvSomewhere g) (hη : T.IsPositiveTolerance η) :
    ∃ f : T.Carrier S → Vec 4,
      T.IsIsometricEmbedding g f ∧ FineClose f f₀ η ∧
      (T.isClosed S → T.SmoothIsotopic f₀ f) := by
  rcases T.connected_closed_or_open S hconn with hclosed | hopen
  · let : TopologicalSpace (T.Carrier S) := T.topSpace S
    have : CompactSpace (T.Carrier S) := T.closed_compact S hclosed
    obtain ⟨ε, hεpos, hεle⟩ := exists_pos_lower_bound_of_compact η hη.1 hη.2
    have himm : T.IsImmersion f₀ := hemb.1
    have hlt : T.metricLt (T.pullbackMetric f₀) g :=
      (T.strictlyShort_iff_metricLt_immersion himm).mp hshort
    have hlift : T.IsEmbeddedLift f₀ (zeroExtra : T.Carrier S → Vec 0) := by
      unfold SurfaceTheory.IsEmbeddedLift
      rw [T.liftMap_zeroExtra_eq]
      exact hemb
    obtain ⟨f, _himm', hmet', hunif', hlift', hiso'⟩ :=
      prop_3_1_negative T I.assembly I.negCurv g f₀ zeroExtra hclosed hconn himm hlt hlift
        hneg ε hεpos
    have hemb' : T.IsSmoothEmbedding f := by
      unfold SurfaceTheory.IsEmbeddedLift at hlift'
      rwa [T.liftMap_zeroExtra_eq] at hlift'
    have hiso : T.SmoothIsotopic f₀ f := by
      have h := T.liftIsotopic_to_smoothIsotopic hiso'
      rwa [T.liftMap_zeroExtra_eq, T.liftMap_zeroExtra_eq] at h
    exact ⟨f, ⟨hemb', hmet'⟩, fineClose_of_uniformClose_le hunif' hεle, fun _ => hiso⟩
  · by_cases hclosed : T.isClosed S
    · let : TopologicalSpace (T.Carrier S) := T.topSpace S
      have : CompactSpace (T.Carrier S) := T.closed_compact S hclosed
      obtain ⟨ε, hεpos, hεle⟩ := exists_pos_lower_bound_of_compact η hη.1 hη.2
      have himm : T.IsImmersion f₀ := hemb.1
      have hlt : T.metricLt (T.pullbackMetric f₀) g :=
        (T.strictlyShort_iff_metricLt_immersion himm).mp hshort
      have hlift : T.IsEmbeddedLift f₀ (zeroExtra : T.Carrier S → Vec 0) := by
        unfold SurfaceTheory.IsEmbeddedLift
        rw [T.liftMap_zeroExtra_eq]
        exact hemb
      obtain ⟨f, _himm', hmet', hunif', hlift', hiso'⟩ :=
        prop_3_1_negative T I.assembly I.negCurv g f₀ zeroExtra hclosed hconn himm hlt hlift
          hneg ε hεpos
      have hemb' : T.IsSmoothEmbedding f := by
        unfold SurfaceTheory.IsEmbeddedLift at hlift'
        rwa [T.liftMap_zeroExtra_eq] at hlift'
      have hiso : T.SmoothIsotopic f₀ f := by
        have h := T.liftIsotopic_to_smoothIsotopic hiso'
        rwa [T.liftMap_zeroExtra_eq, T.liftMap_zeroExtra_eq] at h
      exact ⟨f, ⟨hemb', hmet'⟩, fineClose_of_uniformClose_le hunif' hεle, fun _ => hiso⟩
    · obtain ⟨f, hisoEmb, hfine⟩ :=
        theorem_1_2_part1_open T I g f₀ η hconn hopen hemb hshort hη
      exact ⟨f, hisoEmb, hfine, fun hc => absurd hc hclosed⟩

/-- Proposition 4.2 (short starting embeddings on connected open surfaces):
deduces boundedness and one-point compactification extension of `f₀ = (b ∘ h, aX)` directly
from the unconditional topological theorem `short_start_proper_and_onepoint` and compactness
of `OnePoint M`. -/
theorem prop_4_2_shortstart
    (T : SurfaceTheory) (H : ShortStartInputs T)
    (S : T.Surface) (g : T.Metric S)
    (hconn : T.isConnected S) (hopen : T.isOpen S) :
    (∃ f₀ : T.Carrier S → Vec 4,
      T.IsSmoothEmbedding f₀ ∧ T.IsStrictlyShort g f₀ ∧
      IsBoundedMap f₀ ∧ @ExtendsToOnePointEmbedding (T.Carrier S) (T.topSpace S) f₀) ∧
    (T.isComplete g →
      ∃ f₁ : T.Carrier S → Vec 4,
        T.IsSmoothEmbedding f₁ ∧ T.IsStrictlyShort g f₁ ∧ T.IsProperVecMap f₁) := by
  constructor
  · let : TopologicalSpace (T.Carrier S) := T.topSpace S
    obtain ⟨h, b, aX, hprop, hge1, _hbcont, hbpos, hbtend, haXtend, hemb, hshort⟩ :=
      H.bounded_short_start S g hconn hopen
    let f₀ : T.Carrier S → Vec 4 := fun p => Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p)
    have hext : ExtendsToOnePointEmbedding f₀ :=
      short_start_proper_and_onepoint.{0, 0, 0}.2.2 h b aX f₀ hprop hge1 hbpos hbtend haXtend
        hemb.2.continuous hemb.2.injective (fun p => by
          change vecDist (f₀ p) (f₀ p) < b (h p) / 2
          rw [vecDist_self]
          exact half_pos (hbpos (h p)))
    have hbdd : IsBoundedMap f₀ := isBoundedMap_of_extendsToOnePointEmbedding hext
    exact ⟨f₀, hemb, hshort, hbdd, hext⟩
  · intro hcomp
    exact H.proper_short_start S g hconn hopen hcomp

/-- Corollary 1.3 (connected open surface: bounded smooth isometric embedding in `ℝ⁴` extending
to a topological embedding of the one-point compactification). Deduces both boundedness and
one-point extension unconditionally from `short_start_proper_and_onepoint` with tolerance `b(h)/2`. -/
theorem corollary_1_3_open_bounded_onepoint
    (T : SurfaceTheory) (I : PaperInputs T)
    (S : T.Surface) (g : T.Metric S)
    (hconn : T.isConnected S) (hopen : T.isOpen S) :
    ∃ f : T.Carrier S → Vec 4, T.IsBoundedOnePointIsoEmbed g f := by
  let : TopologicalSpace (T.Carrier S) := T.topSpace S
  obtain ⟨h, b, aX, hprop, hge1, hbcont, hbpos, hbtend, haXtend, hemb₀, hshort₀⟩ :=
    I.shortStart.bounded_short_start S g hconn hopen
  let f₀ : T.Carrier S → Vec 4 := fun p => Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p)
  let η : T.Carrier S → ℝ := fun p => b (h p) / 2
  have hη : T.IsPositiveTolerance η :=
    ⟨(hbcont.comp hprop.continuous).div_const 2, fun p => half_pos (hbpos (h p))⟩
  obtain ⟨f, hiso, hfine⟩ := theorem_1_2_part1_open T I g f₀ η hconn hopen hemb₀ hshort₀ hη
  have hext : ExtendsToOnePointEmbedding f :=
    short_start_proper_and_onepoint.{0, 0, 0}.2.2 h b aX f hprop hge1 hbpos hbtend haXtend
      hiso.1.2.continuous hiso.1.2.injective hfine
  have hbdd : IsBoundedMap f := isBoundedMap_of_extendsToOnePointEmbedding hext
  exact ⟨f, hiso, hbdd, hext⟩

/-- Corollary 1.3 (complete connected open surface: proper smooth isometric embedding in `ℝ⁴`).
Deduces properness unconditionally via `proper_of_uniform_close_concrete` (`|f - f₀| < 1`). -/
theorem corollary_1_3_open_complete_proper
    (T : SurfaceTheory) (I : PaperInputs T)
    (S : T.Surface) (g : T.Metric S)
    (hconn : T.isConnected S) (hopen : T.isOpen S) (hcomp : T.isComplete g) :
    ∃ f : T.Carrier S → Vec 4,
      T.IsIsometricEmbedding g f ∧ T.IsProperVecMap f := by
  let : TopologicalSpace (T.Carrier S) := T.topSpace S
  obtain ⟨f₀, hemb₀, hshort₀, hprop₀⟩ :=
    I.shortStart.proper_short_start S g hconn hopen hcomp
  have hη : T.IsPositiveTolerance (fun _ : T.Carrier S => (1 : ℝ)) :=
    ⟨continuous_const, fun _ => zero_lt_one⟩
  obtain ⟨f, hiso, hfine⟩ := theorem_1_2_part1_open T I g f₀ (fun _ => 1) hconn hopen hemb₀ hshort₀ hη
  have hprop : T.IsProperVecMap f :=
    proper_of_uniform_close_concrete f₀ f hprop₀ hiso.1.2.continuous hfine
  exact ⟨f, hiso, hprop⟩

/-- Corollary 1.3 (connected closed surface with `K_g(p) < 0` somewhere: smooth isometric
embedding in every smooth isotopy class, including on `ℝP²`). -/
theorem corollary_1_3_neg_curv_every_isotopy
    (T : SurfaceTheory) (I : PaperInputs T)
    (S : T.Surface) (g : T.Metric S) (f₀ : T.Carrier S → Vec 4)
    (hconn : T.isConnected S) (hclosed : T.isClosed S)
    (hneg : T.HasNegCurvSomewhere g) (hemb : T.IsSmoothEmbedding f₀) :
    ∃ f : T.Carrier S → Vec 4,
      T.IsIsometricEmbedding g f ∧ T.SmoothIsotopic f₀ f := by
  obtain ⟨f₁, hemb₁, hshort₁, hiso₀₁, _⟩ := I.classical.scale_short_isotopic g f₀ hclosed hemb
  let : TopologicalSpace (T.Carrier S) := T.topSpace S
  have hη : T.IsPositiveTolerance (fun _ : T.Carrier S => (1 : ℝ)) :=
    ⟨continuous_const, fun _ => zero_lt_one⟩
  obtain ⟨f, hisoEmb, _hfine, hiso₁⟩ :=
    theorem_1_2_part3_neg_curv T I g f₁ (fun _ => 1) hconn hemb₁ hshort₁ hneg hη
  exact ⟨f, hisoEmb, T.smoothIsotopic_trans hiso₀₁ (hiso₁ hclosed)⟩

/-- Corollary 1.3 (every connected closed Riemannian surface other than `ℝP²` embeds smoothly
and isometrically in `ℝ⁴`). -/
theorem corollary_1_3_closed_non_RP2
    (T : SurfaceTheory) (I : PaperInputs T)
    (S : T.Surface) (g : T.Metric S)
    (hconn : T.isConnected S) (hclosed : T.isClosed S) (hnotRP2 : ¬ T.isRP2 S) :
    ∃ f : T.Carrier S → Vec 4, T.IsIsometricEmbedding g f := by
  have hclass := I.classical.closed_surface_classification S hclosed hconn
  rcases hclass with hRP2 | hchi | hS2 | hT2 | hK
  · exact absurd hRP2 hnotRP2
  · have hneg := I.classical.gauss_bonnet_neg_curv g hclosed hconn hchi
    obtain ⟨f₀, hemb₀⟩ := I.classical.whitney_embed_R4 S hclosed hconn
    obtain ⟨f, hisoEmb, _⟩ :=
      corollary_1_3_neg_curv_every_isotopy T I S g f₀ hconn hclosed hneg hemb₀
    exact ⟨f, hisoEmb⟩
  · obtain ⟨f₀, hemb₀, he₀⟩ := I.classical.sphere_euler_zero_embed S hclosed hconn hS2
    obtain ⟨f₁, hemb₁, hshort₁, _, he₁⟩ := I.classical.scale_short_isotopic g f₀ hclosed hemb₀
    let : TopologicalSpace (T.Carrier S) := T.topSpace S
    have hη : T.IsPositiveTolerance (fun _ : T.Carrier S => (1 : ℝ)) :=
      ⟨continuous_const, fun _ => zero_lt_one⟩
    obtain ⟨f, hisoEmb, _, _⟩ :=
      theorem_1_2_part2_euler_zero T I g f₁ (fun _ => 1) hconn hclosed hemb₁ hshort₁
        (he₁.trans he₀) hη
    exact ⟨f, hisoEmb⟩
  · obtain ⟨f₀, hemb₀, he₀⟩ := I.classical.torus_euler_zero_embed S hclosed hconn hT2
    obtain ⟨f₁, hemb₁, hshort₁, _, he₁⟩ := I.classical.scale_short_isotopic g f₀ hclosed hemb₀
    let : TopologicalSpace (T.Carrier S) := T.topSpace S
    have hη : T.IsPositiveTolerance (fun _ : T.Carrier S => (1 : ℝ)) :=
      ⟨continuous_const, fun _ => zero_lt_one⟩
    obtain ⟨f, hisoEmb, _, _⟩ :=
      theorem_1_2_part2_euler_zero T I g f₁ (fun _ => 1) hconn hclosed hemb₁ hshort₁
        (he₁.trans he₀) hη
    exact ⟨f, hisoEmb⟩
  · obtain ⟨f₀, hemb₀, he₀⟩ := I.classical.klein_euler_zero_embed S hclosed hconn hK
    obtain ⟨f₁, hemb₁, hshort₁, _, he₁⟩ := I.classical.scale_short_isotopic g f₀ hclosed hemb₀
    let : TopologicalSpace (T.Carrier S) := T.topSpace S
    have hη : T.IsPositiveTolerance (fun _ : T.Carrier S => (1 : ℝ)) :=
      ⟨continuous_const, fun _ => zero_lt_one⟩
    obtain ⟨f, hisoEmb, _, _⟩ :=
      theorem_1_2_part2_euler_zero T I g f₁ (fun _ => 1) hconn hclosed hemb₁ hshort₁
        (he₁.trans he₀) hη
    exact ⟨f, hisoEmb⟩

/-- Proposition 4.4 (connected closed and open `C⁰` residual-shortness consequences in dimension
`m = 4 + k ≥ 5`). -/
theorem prop_4_4_generic
    (T : SurfaceTheory) (G : HighDimInputs T)
    {k : ℕ} (hk : 1 ≤ k) :
    (∀ (S : T.Surface) (g : T.Metric S) (f₀ : T.Carrier S → Vec (4 + k)) (ε : ℝ),
      T.isClosed S → T.isConnected S → T.IsDistNonincreasing g f₀ → 0 < ε →
        ∃ (F : T.Carrier S → Vec 4) (u : T.Carrier S → Vec k),
          T.IsImmersion F ∧ T.IsSmoothMap u ∧ T.IsEmbeddedLift F u ∧
          T.metricLt (T.pullbackMetric F) (T.residualMetric g u) ∧
          T.HasNegCurvSomewhere (T.residualMetric g u) ∧
          UniformClose (liftMap F u) f₀ ε) ∧
    (∀ (S : T.Surface) (g : T.Metric S) (f₀ : T.Carrier S → Vec (4 + k)) (η : T.Carrier S → ℝ),
      T.isOpen S → T.IsSmoothMap f₀ → T.IsStrictlyShort g f₀ → T.IsProperVecMap f₀ →
      T.IsPositiveTolerance η →
        ∃ (F : T.Carrier S → Vec 4) (u : T.Carrier S → Vec k),
          T.IsImmersion F ∧ T.IsSmoothMap u ∧ T.IsEmbeddedLift F u ∧
          T.metricLt (T.pullbackMetric F) (T.residualMetric g u) ∧
          T.IsProperVecMap (liftMap F u) ∧
          FineClose (liftMap F u) f₀ η) := by
  constructor
  · intro S g f₀ ε hclosed hconn hdist hε
    obtain ⟨F, u, himm, hsm, hlift, hshort, hneg, hunif⟩ :=
      G.generic_closed_connected hk g f₀ hclosed hconn hdist ε hε
    exact ⟨F, u, himm, hsm, hlift, T.short_lift_residual himm hshort, hneg, hunif⟩
  · intro S g f₀ η hopen hsm₀ hshort₀ hprop₀ hη
    obtain ⟨F, u, himm, hsm, hlift, hshort, hprop, hfine⟩ :=
      G.generic_open hk g f₀ η hopen hsm₀ hshort₀ hprop₀ hη
    exact ⟨F, u, himm, hsm, hlift, T.short_lift_residual himm hshort, hprop, hfine⟩

/-- Theorem 1.1(1): uniform approximation of distance-nonincreasing maps from closed surfaces
into `ℝ^{4 + k}` (`k ≥ 1`) by smooth isometric embeddings. -/
theorem theorem_1_1_part1_closed_approx
    (T : SurfaceTheory) (I : PaperInputs T)
    {S : T.Surface} {k : ℕ} (hk : 1 ≤ k)
    (g : T.Metric S) (f₀ : T.Carrier S → Vec (4 + k))
    (hclosed : T.isClosed S) (hshort : T.IsDistNonincreasing g f₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : T.Carrier S → Vec (4 + k),
      T.IsIsometricEmbedding g f ∧ UniformClose f f₀ ε := by
  refine I.highDim.closed_components_assemble hk g f₀ ε hclosed hshort hε ?_
  intro C gC fC δ hCclosed hCconn hCdist hδ
  have hhalf : 0 < δ / 2 := half_pos hδ
  obtain ⟨F, u, himm, hsm, hlift, hshortFU, hneg, hclose₁⟩ :=
    I.highDim.generic_closed_connected hk gC fC hCclosed hCconn hCdist (δ / 2) hhalf
  have hresShort : T.metricLt (T.pullbackMetric F) (T.residualMetric gC u) :=
    T.short_lift_residual himm hshortFU
  obtain ⟨F', himm', hmet', hclose₂, hlift', _hiso⟩ :=
    prop_3_1_negative T I.assembly I.negCurv (T.residualMetric gC u) F u
      hCclosed hCconn himm hresShort hlift hneg (δ / 2) hhalf
  have hmetLift : T.pullbackMetric (liftMap F' u) = gC :=
    T.pullback_lift_of_residual himm' hsm (Or.inl ⟨F, himm, hshortFU⟩) hmet'
  refine ⟨liftMap F' u, ⟨hlift', hmetLift⟩, ?_⟩
  have hliftClose : UniformClose (liftMap F' u) (liftMap F u) (δ / 2) := by
    intro p
    rw [vecDist_liftMap_eq]
    exact hclose₂ p
  have hsum := uniformClose_trans hclose₁ hliftClose
  simpa [add_halves] using hsum

/-- Theorem 1.1(2): fine `C⁰` approximation of proper smooth strictly short maps from open
surfaces into `ℝ^{4 + k}` (`k ≥ 1`) by proper smooth isometric embeddings. Properness of the
perturbed lift is deduced unconditionally via `proper_of_uniform_close_concrete`. -/
theorem theorem_1_1_part2_open_approx
    (T : SurfaceTheory) (I : PaperInputs T)
    {S : T.Surface} {k : ℕ} (hk : 1 ≤ k)
    (g : T.Metric S) (f₀ : T.Carrier S → Vec (4 + k)) (η : T.Carrier S → ℝ)
    (hopen : T.isOpen S) (hsmooth : T.IsSmoothMap f₀)
    (hshort : T.IsStrictlyShort g f₀) (hproper : T.IsProperVecMap f₀)
    (hη : T.IsPositiveTolerance η) :
    ∃ f : T.Carrier S → Vec (4 + k),
      T.IsIsometricEmbedding g f ∧ T.IsProperVecMap f ∧ FineClose f f₀ η := by
  let : TopologicalSpace (T.Carrier S) := T.topSpace S
  have hηHalf : T.IsPositiveTolerance (fun p => η p / 2) :=
    ⟨hη.1.div_const 2, fun p => half_pos (hη.2 p)⟩
  obtain ⟨F, u, himm, hsm, hlift, hshortFU, hpropFU, hclose₁⟩ :=
    I.highDim.generic_open hk g f₀ (fun p => η p / 2)
      hopen hsmooth hshort hproper hηHalf
  have hresShort : T.metricLt (T.pullbackMetric F) (T.residualMetric g u) :=
    T.short_lift_residual himm hshortFU
  have hnorm : T.HasSmoothUnitNormal F := I.openNormal.open_has_unit_normal hopen himm
  have hηStep : T.IsPositiveTolerance (fun p => min (η p / 2) 1) :=
    ⟨hηHalf.1.min continuous_const, fun p => lt_min (hηHalf.2 p) zero_lt_one⟩
  obtain ⟨F', himm', hmet', hclose₂, hlift'⟩ :=
    prop_2_1_assembly_open T I.assembly (T.residualMetric g u) F u
      (fun p => min (η p / 2) 1) hopen himm hresShort hlift hnorm hηStep
  have hliftFineStep : FineClose (liftMap F' u) (liftMap F u) (fun p => min (η p / 2) 1) := by
    intro p
    rw [vecDist_liftMap_eq]
    exact hclose₂ p
  have hliftUnif1 : UniformClose (liftMap F' u) (liftMap F u) 1 :=
    fun p => lt_of_lt_of_le (hliftFineStep p) (min_le_right _ _)
  have hliftFineHalf : FineClose (liftMap F' u) (liftMap F u) (fun p => η p / 2) :=
    fun p => lt_of_lt_of_le (hliftFineStep p) (min_le_left _ _)
  have hprop' : T.IsProperVecMap (liftMap F' u) :=
    proper_of_uniform_close_concrete (liftMap F u) (liftMap F' u)
      hpropFU hlift'.2.continuous hliftUnif1
  have hmetLift : T.pullbackMetric (liftMap F' u) = g :=
    T.pullback_lift_of_residual himm' hsm (Or.inl ⟨F, himm, hshortFU⟩) hmet'
  refine ⟨liftMap F' u, ⟨hlift', hmetLift⟩, hprop', ?_⟩
  have hsum := fineClose_trans hclose₁ hliftFineHalf
  intro p
  have hp := hsum p
  simpa [add_halves] using hp

/-- Theorem 1.1 (existence in `ℝ⁵`): Every smooth Riemannian surface without boundary admits a
smooth isometric embedding in `ℝ⁵`. -/
theorem theorem_1_1_existence_R5
    (T : SurfaceTheory) (I : PaperInputs T)
    (S : T.Surface) (g : T.Metric S) :
    ∃ f : T.Carrier S → Vec 5, T.IsIsometricEmbedding g f := by
  refine I.highDim.countable_components_embed_R5 S g ?_ ?_
  · intro C gC _hconn hclosed
    have hconst : T.IsDistNonincreasing gC (fun _ : T.Carrier C => (0 : Vec (4 + 1))) :=
      I.highDim.const_dist_nonincreasing gC hclosed
    obtain ⟨f, hiso, _⟩ :=
      theorem_1_1_part1_closed_approx T I (k := 1) le_rfl gC _ hclosed hconst 1 zero_lt_one
    exact ⟨f, hiso⟩
  · intro C gC hconn hopen
    obtain ⟨f4, hiso4, hbdd4, _⟩ := corollary_1_3_open_bounded_onepoint T I C gC hconn hopen
    let u0 : T.Carrier C → Vec 1 := fun _ => (0 : Vec 1)
    have himm5 : T.IsImmersion (liftMap f4 u0) :=
      T.immersion_lift hiso4.1.1 (T.isSmoothMap_const (0 : Vec 1))
    let : TopologicalSpace (T.Carrier C) := T.topSpace C
    have hemb5 : @Topology.IsEmbedding (T.Carrier C) (Vec 5) (T.topSpace C) inferInstance
        (liftMap f4 u0) :=
      isEmbedding_liftMap_const hiso4.1.2 (0 : Vec 1)
    have hmet5 : T.pullbackMetric (liftMap f4 u0) = gC := by
      refine T.pullback_lift_of_residual hiso4.1.1 (T.isSmoothMap_const (0 : Vec 1))
        (Or.inr ⟨0, rfl⟩) ?_
      rw [T.residualMetric_const]
      exact hiso4.2
    have hbdd5 : IsBoundedMap (liftMap f4 u0) := by
      obtain ⟨R, hR⟩ := hbdd4
      refine ⟨R, fun p => ?_⟩
      simpa [u0, vecNorm_liftMap_zero] using hR p
    exact ⟨liftMap f4 u0, ⟨⟨himm5, hemb5⟩, hmet5⟩, hbdd5⟩

/-- Theorem 1.1 (lower bound): No dimension `m ≤ 4` admits a smooth isometric embedding of every
connected closed Riemannian surface (round `ℝP²` obstruction via Gauss equation + Massey). -/
theorem theorem_1_1_lower_bound
    (T : SurfaceTheory) (I : PaperInputs T) :
    ∀ m : ℕ, m ≤ 4 →
      ¬ (∀ (S : T.Surface), T.isClosed S → T.isConnected S →
          ∀ g : T.Metric S, ∃ f : T.Carrier S → Vec m, T.IsIsometricEmbedding g f) := by
  intro m hm hall
  obtain ⟨S, g, hclosed, hconn, hRP2, hpos⟩ := I.classical.round_RP2
  obtain ⟨f, ⟨himm, hemb⟩, hmet⟩ := hall S hclosed hconn g
  obtain ⟨f4, himm4, hemb4, hmet4⟩ := T.pad_to_R4 hm f himm hemb hmet
  have he0 : T.normalEuler f4 = 0 :=
    I.classical.pos_curv_implies_euler_zero hclosed hconn hpos ⟨himm4, hmet4⟩
  have hpm2 : T.normalEuler f4 = 2 ∨ T.normalEuler f4 = -2 :=
    I.classical.massey_RP2_euler_pm2 hclosed hconn hRP2 ⟨himm4, hemb4⟩
  rcases hpm2 with h2 | hm2 <;> omega

end SurfaceEmbed5D.Proofs
