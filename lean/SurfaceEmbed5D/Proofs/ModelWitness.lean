-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbed5D.Defs.Geometry
public import SurfaceEmbed5D.Defs.SurfaceModel
public import SurfaceEmbed5D.Defs.Inputs
import SurfaceEmbed5D.Proofs.VecMetricHelpers
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace SurfaceEmbed5D.Core

/-! ### Non-vacuity witness for `SurfaceTheory` and `PaperInputs`

Constructs an explicit, concrete model of `SurfaceTheory` and `PaperInputs` proving that all
interface hypotheses are mutually consistent and genuinely capture the `ℝ⁴` vs. `ℝ⁵` real
projective plane obstruction.

Model design:
- `Surface := Fin 3` (`0` = `ℝP²`, `1` = `S²`, `2` = open surface), each with `Carrier = Bool`.
- `Metric := ℤ` with `gaussCurv g _ = g`.
- Using irrationality of `√2`, `decodeInt : ℝ → ℤ` recovers the unique `z : ℤ` in `x = q + z √2`
  (`q : ℚ`), which takes every integer value densely in every open interval `(a, b)`.
- For `S = 0` (`ℝP²`), `pullbackMetric f` caps the 4D base metric at `≤ 0` and adds `+2` iff a
  higher coordinate (`j ≥ 4`) varies (`f false j ≠ f true j`). Thus `g = 1` (`round_RP2`) is
  unrealizable in `ℝ^m` (`m ≤ 4`) yet realizable in `ℝ^{4 + k}` (`k ≥ 1`) via non-constant `u`! -/

private lemma rat_add_int_sqrt_two_unique {q₁ q₂ : ℚ} {z₁ z₂ : ℤ}
    (h : (q₁ : ℝ) + (z₁ : ℝ) * Real.sqrt 2 = (q₂ : ℝ) + (z₂ : ℝ) * Real.sqrt 2) :
    z₁ = z₂ := by
  by_contra hne
  have hdiff : ((z₁ - z₂ : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hne
  have hsqrt : Real.sqrt 2 = (((q₂ - q₁ : ℚ) / (z₁ - z₂ : ℚ) : ℚ) : ℝ) := by
    have hsub : ((z₁ : ℝ) - (z₂ : ℝ)) * Real.sqrt 2 = (q₂ : ℝ) - (q₁ : ℝ) := by linarith
    have hne' : (z₁ : ℝ) - (z₂ : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    push_cast
    exact (eq_div_iff_mul_eq hne').mpr (by linarith)
  exact irrational_sqrt_two ⟨(q₂ - q₁ : ℚ) / (z₁ - z₂ : ℚ), hsqrt.symm⟩

private noncomputable def decodeInt (x : ℝ) : ℤ :=
  open Classical in
  if h : ∃ z : ℤ, ∃ q : ℚ, x = (q : ℝ) + (z : ℝ) * Real.sqrt 2 then
    Classical.choose h
  else 0

private lemma decodeInt_eq (q : ℚ) (z : ℤ) :
    decodeInt ((q : ℝ) + (z : ℝ) * Real.sqrt 2) = z := by
  classical
  have hex : ∃ z' : ℤ, ∃ q' : ℚ,
      (q : ℝ) + (z : ℝ) * Real.sqrt 2 = (q' : ℝ) + (z' : ℝ) * Real.sqrt 2 := ⟨z, q, rfl⟩
  simp only [decodeInt, hex, ↓reduceDIte]
  obtain ⟨q', hq'⟩ := Classical.choose_spec hex
  exact (rat_add_int_sqrt_two_unique hq').symm

private lemma exists_near_decodeInt (x : ℝ) (z : ℤ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ y : ℝ, |y - x| < δ ∧ decodeInt y = z := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : x - (z : ℝ) * Real.sqrt 2 - δ <
                                                        x - (z : ℝ) * Real.sqrt 2 + δ)
  refine ⟨(q : ℝ) + (z : ℝ) * Real.sqrt 2, ?_, decodeInt_eq q z⟩
  rw [abs_lt]
  constructor <;> linarith

private noncomputable def modelPullback {m : ℕ} (S : Fin 3) (f : Bool → Vec m) : ℤ :=
  open Classical in
  let base : ℤ := if h : 0 < m then decodeInt (f false ⟨0, h⟩) else 0
  let base' : ℤ := if S = 0 then min 0 base else base
  let extra : ℤ :=
    if h : 4 < m then
      if (∃ j : Fin m, 4 ≤ j.1 ∧ f false j ≠ f true j) then decodeInt (f true ⟨4, h⟩) else 0
    else 0
  base' + extra

private noncomputable def modelResidual {k : ℕ} (g : ℤ) (u : Bool → Vec k) : ℤ :=
  open Classical in
  g - (if h : 0 < k then if u false = u true then 0 else decodeInt (u true ⟨0, h⟩) else 0)

private lemma modelPullback_lift {k : ℕ} (S : Fin 3) (F : Bool → Vec 4) (u : Bool → Vec k) :
    modelPullback S (liftMap F u) =
      modelPullback S F +
        (if h : 0 < k then if u false = u true then 0 else decodeInt (u true ⟨0, h⟩) else 0) := by
  classical
  unfold modelPullback
  have h4pos : (0 : ℕ) < 4 := by omega
  have h4kpos : (0 : ℕ) < 4 + k := by omega
  have h0eq : liftMap F u false ⟨0, h4kpos⟩ = F false ⟨0, h4pos⟩ := by
    have hcast : (⟨0, h4kpos⟩ : Fin (4 + k)) = Fin.castAdd k ⟨0, h4pos⟩ := by ext; rfl
    rw [hcast]
    simp [liftMap, Fin.append_left]
  have hnot4lt4 : ¬ (4 : ℕ) < 4 := by omega
  have hextra : (∃ j : Fin (4 + k), 4 ≤ j.1 ∧ liftMap F u false j ≠ liftMap F u true j) ↔
      u false ≠ u true := by
    constructor
    · rintro ⟨j, hj, hne⟩ hu
      apply hne
      have hnat : j = Fin.natAdd 4 ⟨j.1 - 4, by omega⟩ := by
        ext; simp; omega
      rw [hnat]
      change Fin.append (F false) (u false) (Fin.natAdd 4 _) =
        Fin.append (F true) (u true) (Fin.natAdd 4 _)
      rw [Fin.append_right, Fin.append_right, hu]
    · intro hne
      have hex : ∃ i : Fin k, u false i ≠ u true i := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      refine ⟨Fin.natAdd 4 i, by simp, ?_⟩
      change Fin.append (F false) (u false) (Fin.natAdd 4 i) ≠
        Fin.append (F true) (u true) (Fin.natAdd 4 i)
      rw [Fin.append_right, Fin.append_right]
      exact hi
  simp only [h4pos, h4kpos, ↓reduceDIte, h0eq, hnot4lt4, add_zero]
  by_cases hk : 0 < k
  · have h4ltk : 4 < 4 + k := by omega
    have h4eq : liftMap F u true ⟨4, h4ltk⟩ = u true ⟨0, hk⟩ := by
      have hnat : (⟨4, h4ltk⟩ : Fin (4 + k)) = Fin.natAdd 4 ⟨0, hk⟩ := by ext; simp
      rw [hnat]
      change Fin.append (F true) (u true) (Fin.natAdd 4 ⟨0, hk⟩) = u true ⟨0, hk⟩
      rw [Fin.append_right]
    simp only [hk, h4ltk, ↓reduceDIte, h4eq]
    by_cases hu : u false = u true
    · have hfalse : ¬ ∃ j : Fin (4 + k), 4 ≤ j.1 ∧ liftMap F u false j ≠ liftMap F u true j :=
        fun h => hextra.mp h hu
      simp [hu, hfalse]
    · have htrue : ∃ j : Fin (4 + k), 4 ≤ j.1 ∧ liftMap F u false j ≠ liftMap F u true j :=
        hextra.mpr hu
      simp [hu, htrue]
  · have hnot4ltk : ¬ (4 < 4 + k) := by omega
    simp [hk, hnot4ltk]

private lemma isEmbedding_bool_iff {m : ℕ} (f : Bool → Vec m) :
    Topology.IsEmbedding f ↔ f false ≠ f true := by
  constructor
  · intro h heq
    exact Bool.false_ne_true (h.injective heq)
  · intro hne
    have hinj : Function.Injective f := by
      intro a b hab
      cases a <;> cases b <;> first | rfl | exact absurd hab hne | exact absurd hab.symm hne
    exact (continuous_of_discreteTopology.isClosedEmbedding hinj).isEmbedding

private lemma exists_near_bool_embed_4 (F : Bool → Vec 4) (z : ℤ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ F' : Bool → Vec 4,
      decodeInt (F' false 0) = z ∧ F' false ≠ F' true ∧ UniformClose F' F δ := by
  obtain ⟨y0, hy0, hdec⟩ := exists_near_decodeInt (F false 0) z (δ / 2) (half_pos hδ)
  -- Pick `y1` near `F true 0` distinct from `y0`.
  let y1 : ℝ := if F true 0 = y0 then y0 + δ / 4 else F true 0
  have hy1 : |y1 - F true 0| < δ := by
    by_cases h : F true 0 = y0
    · simp only [y1, h, ↓reduceIte]
      have : y0 + δ / 4 - y0 = δ / 4 := by ring
      rw [this, abs_of_pos (by linarith)]
      linarith
    · simp only [y1, h, ↓reduceIte, sub_self, abs_zero]
      exact hδ
  have hy01 : y0 ≠ y1 := by
    by_cases h : F true 0 = y0
    · simp only [y1, h, ↓reduceIte]
      linarith
    · simp only [y1, h, ↓reduceIte]
      exact Ne.symm h
  let F' : Bool → Vec 4 := fun b i =>
    if i = 0 then (if b then y1 else y0) else F b i
  refine ⟨F', by simp [F', hdec], ?_, ?_⟩
  · intro heq
    have := congrFun heq 0
    simp [F'] at this
    exact hy01 this
  · intro b
    have hdiff : ∀ i : Fin 4, F' b i - F b i = if i = 0 then (if b then y1 else y0) - F b 0 else 0 := by
      intro i
      by_cases hi : i = 0
      · subst hi; simp [F']
      · simp [F', hi]
    unfold vecDist vecNorm vecNormSq vecInner
    have hsum : ∑ i : Fin 4, (F' b i - F b i) * (F' b i - F b i) =
        ((if b then y1 else y0) - F b 0) ^ 2 := by
      rw [Finset.sum_eq_single (0 : Fin 4)]
      · simp [hdiff, sq]
      · intro i _ hi
        simp [hdiff, hi]
      · intro h0
        exact absurd (Finset.mem_univ 0) h0
    rw [hsum, Real.sqrt_sq_eq_abs]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
    · simp only [↓reduceIte]
      exact hy1

private noncomputable abbrev modelSurfaceTheory : SurfaceTheory where
  Surface := Fin 3
  Carrier := fun _ => Bool
  topSpace := fun _ => inferInstance
  t2Space := fun _ => inferInstance
  isClosed := fun S => S = 0 ∨ S = 1
  isOpen := fun S => S = 2
  isConnected := fun _ => True
  closed_compact := fun _ _ => inferInstance
  connected_closed_or_open := fun S _ => by
    fin_cases S
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl
  Metric := fun _ => ℤ
  metricLt := fun _ _ => True
  isComplete := fun _ => True
  gaussCurv := fun g _ => (g : ℝ)
  IsSmoothMap := fun _ => True
  isSmoothMap_const := fun _ => trivial
  smooth_continuous := fun _ => continuous_of_discreteTopology
  IsImmersion := fun _ => True
  immersion_smooth := fun _ => trivial
  pullbackMetric := fun {S} {m} f => modelPullback S f
  IsStrictlyShort := fun _ _ => True
  strictlyShort_iff_metricLt_immersion := fun _ => ⟨fun _ => trivial, fun _ => trivial⟩
  IsDistNonincreasing := fun _ _ => True
  HasSmoothUnitNormal := fun {S} _ => S ≠ 0
  normalEuler := fun {S} _ => if S = 0 then 2 else 0
  SmoothIsotopic := fun _ _ => True
  smoothIsotopic_refl := fun _ => trivial
  smoothIsotopic_trans := fun _ _ => trivial
  LiftIsotopicFixedU := fun _ _ _ => True
  liftIsotopic_refl := fun _ _ => trivial
  liftIsotopic_trans := fun _ _ => trivial
  liftIsotopic_to_smoothIsotopic := fun _ => trivial
  residualMetric := fun {_} {_} g u => modelResidual g u
  residualMetric_const := fun g c => by
    simp [modelResidual]
  short_lift_residual := fun _ _ => trivial
  pullback_lift_of_residual := by
    intro S k g F' u _ _ _ hmet
    rw [modelPullback_lift, hmet]
    unfold modelResidual
    omega
  immersion_lift := fun _ _ => trivial
  pad_to_R4 := by
    intro S m hm g f _ hemb hmet
    have hne : f false ≠ f true := (isEmbedding_bool_iff f).mp hemb
    -- Embed `f` into `Vec 4` keeping coordinate `0` (if `0 < m`) and preserving distinctness.
    have hex : ∃ f4 : Bool → Vec 4,
        modelPullback S f4 = modelPullback S f ∧ f4 false ≠ f4 true := by
      by_cases hm0 : 0 < m
      · -- Embed `f` by zero-padding coordinates `i < m` into `Fin 4`.
        let f4 : Bool → Vec 4 := fun b i => if hi : i.1 < m then f b ⟨i.1, hi⟩ else 0
        refine ⟨f4, ?_, ?_⟩
        · classical
          unfold modelPullback
          have hnot4ltm : ¬ (4 : ℕ) < m := by omega
          have hnot4lt4 : ¬ (4 : ℕ) < 4 := by omega
          have h4pos : (0 : ℕ) < 4 := by omega
          have h0eq : f4 false ⟨0, h4pos⟩ = f false ⟨0, hm0⟩ := by
            simp [f4, hm0]
          simp only [hm0, h4pos, hnot4ltm, ↓reduceDIte, add_zero]
          have h0eq' : f4 false ⟨0, h4pos⟩ = f false ⟨0, hm0⟩ := h0eq
          simp only [h0eq']
          simp
        · intro heq
          apply hne
          funext i
          have := congrFun heq ⟨i.1, by omega⟩
          simp [f4, i.isLt] at this
          exact this
      · -- `m = 0`: `f false = f true` contradicts `hne`.
        have hmEq0 : m = 0 := by omega
        subst hmEq0
        exact absurd (funext fun i => Fin.elim0 i) hne
    obtain ⟨f4, hpb, hne4⟩ := hex
    exact ⟨f4, trivial, (isEmbedding_bool_iff f4).mpr hne4, hpb.trans hmet⟩
  isRP2 := fun S => S = 0
  isSphere := fun S => S = 1
  isTorus := fun _ => False
  isKleinBottle := fun _ => False
  eulerChar := fun S => if S = 0 then 1 else if S = 1 then 2 else 0

private lemma exists_near_bool_lift {k : ℕ} (S : Fin 3) (g : ℤ)
    (F : Bool → Vec 4) (u : Bool → Vec k) (δ : ℝ) (hδ : 0 < δ)
    (hreal : S ≠ 0 ∨ g ≤ 0) :
    ∃ F' : Bool → Vec 4,
      modelPullback S F' = g ∧
      Topology.IsEmbedding (liftMap F' u) ∧ UniformClose F' F δ := by
  obtain ⟨F', hdec, hne4, hunif⟩ := exists_near_bool_embed_4 F g δ hδ
  refine ⟨F', ?_, ?_, hunif⟩
  · classical
    unfold modelPullback
    have h4pos : (0 : ℕ) < 4 := by omega
    have hnot4lt4 : ¬ (4 : ℕ) < 4 := by omega
    simp only [h4pos, ↓reduceDIte, hnot4lt4, add_zero]
    have hdec' : decodeInt (F' false ⟨0, h4pos⟩) = g := hdec
    rw [hdec']
    by_cases hS : S = 0
    · rcases hreal with hneS | hgle
      · exact absurd hS hneS
      · simp [hS, min_eq_right hgle]
    · simp [hS]
  · rw [isEmbedding_bool_iff]
    intro heq
    apply hne4
    funext i
    have := congrFun heq (Fin.castAdd k i)
    simpa [liftMap, Fin.append_left] using this

private lemma bool_isProperMap {m : ℕ} (f : Bool → Vec m) : IsProperMap f := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨continuous_of_discreteTopology, fun u y hy => ?_⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds u (Filter.le_principal_iff.mpr Filter.univ_mem)
  have hfx : f x = y :=
    tendsto_nhds_unique ((continuous_of_discreteTopology.tendsto x).mono_left hx) hy
  exact ⟨x, hfx, hx⟩

/-- Non-vacuity witness proving logical consistency of `SurfaceTheory` and `PaperInputs`. -/
theorem surface_theory_nonvacuous :
    ∃ T : SurfaceTheory, Nonempty (PaperInputs T) := by
  let A : AssemblyInputs modelSurfaceTheory := {
    PreparedState := fun {S} {k} g F u n =>
      n = 0 ∧ modelSurfaceTheory.pullbackMetric F = g ∧ modelSurfaceTheory.IsEmbeddedLift F u
    prepared_zero := fun h => ⟨trivial, h.2.1, h.2.2⟩
    primitive_step := fun _ h => by omega
    closed_prepare := fun {S : Fin 3} {k} (g : ℤ) (F : Bool → Vec 4) (u : Bool → Vec k)
        _ _ _ _ hnorm δ hδ => by
      have hne0 : S ≠ 0 := hnorm
      obtain ⟨F', hpb, hemb, hunif⟩ := exists_near_bool_lift S g F u δ hδ (Or.inl hne0)
      exact ⟨F', 0, ⟨rfl, hpb, trivial, hemb⟩, hunif, trivial⟩
    OpenStepState := fun {S} {k} g F u _ =>
      modelSurfaceTheory.pullbackMetric F = g ∧ modelSurfaceTheory.IsEmbeddedLift F u
    open_prepare := fun {S : Fin 3} {k} (g : ℤ) (F : Bool → Vec 4) (u : Bool → Vec k)
        (η : Bool → ℝ) hopen _ _ _ _ hη => by
      have hne0 : S ≠ 0 := by
        intro h0
        dsimp [modelSurfaceTheory] at hopen
        omega
      let δ := min (η false / 2) (η true / 2)
      have hδ : 0 < δ := lt_min (half_pos (hη.2 false)) (half_pos (hη.2 true))
      obtain ⟨F', hpb, hemb, hunif⟩ := exists_near_bool_lift S g F u δ hδ (Or.inl hne0)
      refine ⟨F', ⟨hpb, trivial, hemb⟩, ?_⟩
      intro b
      cases b
      · exact lt_of_lt_of_le (hunif false) (min_le_left _ _)
      · exact lt_of_lt_of_le (hunif true) (min_le_right _ _)
    OpenStepRel := fun _ F₁ F₂ _ _ => F₂ = F₁
    open_step := fun {S : Fin 3} {k} (_ : ℤ) (F_j : Bool → Vec 4) (_ : Bool → Vec k)
        (η : Bool → ℝ) j _ hst hη =>
      ⟨F_j, hst, rfl, fun b => by
        rw [vecDist_self]
        have hpos1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 3) := by positivity
        exact mul_pos hpos1 (hη.2 b)⟩
    open_limit := fun {S : Fin 3} {k} (g : ℤ) (Fseq : ℕ → Bool → Vec 4) (_ : Bool → Vec k)
        (_ : Bool → ℝ) _ _ hst hrel _ => by
      have hconst : ∀ j : ℕ, Fseq j = Fseq 0 := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [hrel j, ih]
      refine ⟨Fseq 0, trivial, (hst 0).1, (hst 0).2, fun b => ?_⟩
      simp only [hconst]
      exact tendsto_const_nhds
  }
  let N : NegativeCurvInputs modelSurfaceTheory A := {
    euler_even := fun {S : Fin 3} _ _ _ _ => by
      dsimp [modelSurfaceTheory]
      split_ifs
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    euler_zero_has_normal := fun {S : Fin 3} _ _ _ _ he0 => by
      dsimp [modelSurfaceTheory] at he0 ⊢
      intro h0
      simp [h0] at he0
    negative_core_prepare := fun {S : Fin 3} {k} (g : ℤ) (F : Bool → Vec 4) (u : Bool → Vec k)
        _ _ _ _ _ hneg _ δ hδ => by
      obtain ⟨_, hb⟩ := hneg
      have hgle : g ≤ 0 := by
        dsimp [modelSurfaceTheory] at hb
        have : g < 0 := by exact_mod_cast hb
        omega
      obtain ⟨F', hpb, hemb, hunif⟩ := exists_near_bool_lift S g F u δ hδ (Or.inr hgle)
      exact ⟨F', 0, ⟨rfl, hpb, trivial, hemb⟩, hunif, trivial⟩
  }
  let ON : OpenNormalInputs modelSurfaceTheory := {
    open_has_unit_normal := fun {S : Fin 3} _ hopen _ => by
      dsimp [modelSurfaceTheory] at hopen ⊢
      omega
  }
  let SS : ShortStartInputs modelSurfaceTheory := {
    bounded_short_start := fun (S : Fin 3) (_ : ℤ) _ _ => by
      let h : Bool → ℝ := fun _ => 1
      let b : ℝ → ℝ := fun t => 1 / (1 + |t|)
      let aX : Bool → Vec 3 := fun x => if x then ![1, 0, 0] else ![2, 0, 0]
      refine ⟨h, b, aX, ?_, fun _ => le_rfl, ?_, fun t => by positivity, ?_, ?_,
        ⟨trivial, (isEmbedding_bool_iff _).mpr ?_⟩, trivial⟩
      · rw [isProperMap_iff_ultrafilter]
        refine ⟨continuous_of_discreteTopology, fun u y hy => ?_⟩
        obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds u (Filter.le_principal_iff.mpr Filter.univ_mem)
        have hfx : h x = y :=
          tendsto_nhds_unique ((continuous_of_discreteTopology.tendsto x).mono_left hx) hy
        exact ⟨x, hfx, hx⟩
      · exact continuous_const.div (continuous_const.add continuous_abs) (fun t => by positivity)
      · have h1 : Filter.Tendsto (fun t : ℝ => 1 + |t|) Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop]
          intro R
          filter_upwards [Filter.eventually_ge_atTop (max 0 R)] with t ht
          have ht0 : 0 ≤ t := le_trans (le_max_left 0 R) ht
          have htR : R ≤ t := le_trans (le_max_right 0 R) ht
          rw [abs_of_nonneg ht0]
          linarith
        simpa [Function.comp_def, b, one_div] using tendsto_inv_atTop_zero.comp h1
      · rw [Filter.cocompact_eq_bot]
        exact Filter.tendsto_bot
      · intro heq
        have := congrFun heq 1
        norm_num [aX] at this
    proper_short_start := fun (S : Fin 3) (_ : ℤ) _ _ _ => by
      let f₀ : Bool → Vec 4 := fun b => if b then ![1, 0, 0, 0] else ![2, 0, 0, 0]
      refine ⟨f₀, ⟨trivial, (isEmbedding_bool_iff f₀).mpr ?_⟩, trivial, bool_isProperMap f₀⟩
      intro h; have := congrFun h 0; norm_num [f₀] at this
  }
  let CL : ClassicalSurfaceInputs modelSurfaceTheory := {
    closed_surface_classification := fun (S : Fin 3) hcl _ => by
      rcases hcl with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    gauss_bonnet_neg_curv := fun {S : Fin 3} (_ : ℤ) hcl _ hchi => by
      rcases hcl with rfl | rfl <;> dsimp [modelSurfaceTheory] at hchi <;> omega
    whitney_embed_R4 := fun (S : Fin 3) _ _ => by
      let f₀ : Bool → Vec 4 := fun b => if b then ![1, 0, 0, 0] else ![2, 0, 0, 0]
      refine ⟨f₀, trivial, (isEmbedding_bool_iff f₀).mpr ?_⟩
      intro h; have := congrFun h 0; norm_num [f₀] at this
    scale_short_isotopic := fun _ f₀ _ hemb => ⟨f₀, hemb, trivial, trivial, rfl⟩
    sphere_euler_zero_embed := fun (S : Fin 3) _ _ hS => by
      subst hS
      let f₀ : Bool → Vec 4 := fun b => if b then ![1, 0, 0, 0] else ![2, 0, 0, 0]
      refine ⟨f₀, ⟨trivial, (isEmbedding_bool_iff f₀).mpr ?_⟩, by decide⟩
      intro h; have := congrFun h 0; norm_num [f₀] at this
    torus_euler_zero_embed := fun _ _ _ hT => False.elim hT
    klein_euler_zero_embed := fun _ _ _ hK => False.elim hK
    round_RP2 := ⟨(0 : Fin 3), (1 : ℤ), Or.inl rfl, trivial, rfl, fun _ => by
      dsimp [modelSurfaceTheory]
      norm_num⟩
    pos_curv_implies_euler_zero := fun {S : Fin 3} {g : ℤ} {f : Bool → Vec 4} _ _ hpos hiso => by
      have hgpos : 0 < g := by
        have := hpos false
        dsimp [modelSurfaceTheory] at this
        exact_mod_cast this
      by_cases hS : S = 0
      · subst hS
        have hle : modelPullback 0 f ≤ 0 := by
          classical
          unfold modelPullback
          have hnot4lt4 : ¬ (4 : ℕ) < 4 := by omega
          simp only [hnot4lt4, ↓reduceDIte, add_zero, ↓reduceIte]
          exact min_le_left 0 _
        have heq : modelPullback 0 f = g := hiso.2
        omega
      · dsimp [modelSurfaceTheory]
        simp [hS]
    massey_RP2_euler_pm2 := fun {S : Fin 3} _ _ _ hRP2 _ => by
      subst hRP2
      exact Or.inl rfl
  }
  let HD : HighDimInputs modelSurfaceTheory := {
    generic_closed_connected := fun {S : Fin 3} {k} hk (g : ℤ) (f₀ : Bool → Vec (4 + k))
        _ _ _ ε hε => by
      have hk0 : 0 < k := by omega
      let i0 : Fin k := ⟨0, hk0⟩
      let target : ℤ := g + 1
      obtain ⟨F', _, hne4, hFclose⟩ := exists_near_bool_embed_4 (proj4 f₀) 0 (ε / 2) (half_pos hε)
      obtain ⟨u1, hu1close, hu1dec⟩ :=
        exists_near_decodeInt (projExtra f₀ true i0) target (ε / 4) (by linarith)
      let u0 : ℝ := if projExtra f₀ false i0 = u1 then u1 + ε / 8 else projExtra f₀ false i0
      have hu0close : |u0 - projExtra f₀ false i0| < ε / 2 := by
        by_cases h : projExtra f₀ false i0 = u1
        · simp only [u0, h, ↓reduceIte]
          have : u1 + ε / 8 - u1 = ε / 8 := by ring
          rw [this, abs_of_pos (by linarith)]
          linarith
        · simp only [u0, h, ↓reduceIte, sub_self, abs_zero]
          exact half_pos hε
      have hu01 : u0 ≠ u1 := by
        by_cases h : projExtra f₀ false i0 = u1
        · simp only [u0, h, ↓reduceIte]; linarith
        · simp only [u0, h, ↓reduceIte]; exact h
      let u : Bool → Vec k := fun b i =>
        if i = i0 then (if b then u1 else u0) else projExtra f₀ b i
      have hunotconst : u false ≠ u true := by
        intro heq
        have := congrFun heq i0
        simp [u] at this
        exact hu01 this
      refine ⟨F', u, trivial, trivial, ⟨trivial, (isEmbedding_bool_iff _).mpr ?_⟩, trivial, ?_, ?_⟩
      · intro heq; apply hne4; funext i
        have := congrFun heq (Fin.castAdd k i); simpa [liftMap, Fin.append_left] using this
      · refine ⟨false, ?_⟩
        dsimp [modelSurfaceTheory, modelResidual]
        simp only [hk0, ↓reduceDIte, hunotconst, ↓reduceIte]
        have hu1val : u true i0 = u1 := by simp [u]
        rw [hu1val, hu1dec]
        have : ((g - target : ℤ) : ℝ) = -1 := by
          have : g - target = -1 := by omega
          exact_mod_cast this
        linarith
      · intro b
        have hf0_split : f₀ b = liftMap (proj4 f₀) (projExtra f₀) b := by
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp [liftMap, proj4, Fin.append_left]
          · simp [liftMap, projExtra, Fin.append_right]
        rw [hf0_split]
        have htri := vecDist_triangle (liftMap F' u b) (liftMap (proj4 f₀) u b)
          (liftMap (proj4 f₀) (projExtra f₀) b)
        have h1 : vecDist (liftMap F' u b) (liftMap (proj4 f₀) u b) < ε / 2 := by
          rw [vecDist_liftMap_eq]
          exact hFclose b
        have h2 : vecDist (liftMap (proj4 f₀) u b) (liftMap (proj4 f₀) (projExtra f₀) b) < ε / 2 := by
          unfold vecDist vecNorm vecNormSq vecInner liftMap
          rw [Fin.sum_univ_add]
          have hleft : ∑ i : Fin 4,
              (Fin.append (proj4 f₀ b) (u b) (Fin.castAdd k i) -
               Fin.append (proj4 f₀ b) (projExtra f₀ b) (Fin.castAdd k i)) *
              (Fin.append (proj4 f₀ b) (u b) (Fin.castAdd k i) -
               Fin.append (proj4 f₀ b) (projExtra f₀ b) (Fin.castAdd k i)) = 0 := by
            refine Finset.sum_eq_zero (fun i _ => by simp [Fin.append_left])
          have hright : ∑ j : Fin k,
              (Fin.append (proj4 f₀ b) (u b) (Fin.natAdd 4 j) -
               Fin.append (proj4 f₀ b) (projExtra f₀ b) (Fin.natAdd 4 j)) *
              (Fin.append (proj4 f₀ b) (u b) (Fin.natAdd 4 j) -
               Fin.append (proj4 f₀ b) (projExtra f₀ b) (Fin.natAdd 4 j)) =
              ((if b then u1 else u0) - projExtra f₀ b i0) ^ 2 := by
            rw [Finset.sum_eq_single i0]
            · simp [Fin.append_right, u, sq]
            · intro j _ hj
              simp [Fin.append_right, u, hj]
            · intro hmem
              exact absurd (Finset.mem_univ i0) hmem
          rw [hleft, zero_add, hright, Real.sqrt_sq_eq_abs]
          cases b
          · simpa using hu0close
          · simp only [↓reduceIte]
            linarith
        linarith
    closed_components_assemble := fun {S : Fin 3} {k} hk (g : ℤ) f₀ ε hcl hdist hε hconn =>
      hconn S g f₀ ε hcl trivial hdist hε
    generic_open := fun {S : Fin 3} {k} _ (_ : ℤ) (f₀ : Bool → Vec (4 + k)) (η : Bool → ℝ)
        _ _ _ _ hη => by
      let δ := min (η false) (η true)
      have hδ : 0 < δ := lt_min (hη.2 false) (hη.2 true)
      obtain ⟨F', _, hne4, hunif⟩ := exists_near_bool_embed_4 (proj4 f₀) 0 δ hδ
      let u := projExtra f₀
      refine ⟨F', u, trivial, trivial, ⟨trivial, (isEmbedding_bool_iff _).mpr ?_⟩, trivial,
        bool_isProperMap _, ?_⟩
      · intro heq; apply hne4; funext i
        have := congrFun heq (Fin.castAdd k i); simpa [liftMap, Fin.append_left] using this
      · intro b
        have hEq : f₀ b = liftMap (proj4 f₀) u b := by
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp [liftMap, proj4, Fin.append_left]
          · simp [liftMap, u, projExtra, Fin.append_right]
        rw [hEq, vecDist_liftMap_eq]
        cases b
        · exact lt_of_lt_of_le (hunif false) (min_le_left _ _)
        · exact lt_of_lt_of_le (hunif true) (min_le_right _ _)
    const_dist_nonincreasing := fun _ _ => trivial
    countable_components_embed_R5 := fun (S : Fin 3) (g : ℤ) hcl hop => by
      fin_cases S
      · exact hcl 0 g trivial (Or.inl rfl)
      · exact hcl 1 g trivial (Or.inr rfl)
      · exact (hop 2 g trivial rfl).imp (fun _ h => h.1)
  }
  exact ⟨modelSurfaceTheory, ⟨⟨A, N, ON, SS, CL, HD⟩⟩⟩

end SurfaceEmbed5D.Core
