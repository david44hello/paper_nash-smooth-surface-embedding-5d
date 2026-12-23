-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# Counting modulo two

Let `Sol t` be the solutions, in a compact space, of a system with a parameter `t`. If the number of
solutions near each point is constant modulo two for `t` near `t₀`, then so is the total number. A
function with values modulo two that is constant on a punctured neighbourhood of each `t₀ > 0` has the
same value near zero and near infinity.
-/

namespace SurfaceEmbedding.EulerEven

open Set Topology Filter

section Global

variable {X T : Type*} [TopologicalSpace X] {l : Filter T} {Sol : T → Set X}

/-- The set `S` is finite and its number of points is `z` modulo two. -/
def Par (S : Set X) (z : ZMod 2) : Prop := S.Finite ∧ (S.ncard : ZMod 2) = z

omit [TopologicalSpace X] in
theorem Par.eq {S : Set X} {z z' : ZMod 2} (h : Par S z) (h' : Par S z') : z = z' :=
  h.2.symm.trans h'.2

omit [TopologicalSpace X] in
theorem par_empty : Par (∅ : Set X) 0 := ⟨finite_empty, by simp⟩

omit [TopologicalSpace X] in
theorem par_singleton (x : X) : Par ({x} : Set X) 1 := ⟨finite_singleton x, by simp⟩

omit [TopologicalSpace X] in
theorem par_biUnion {S : Set X} (N : Finset X) (U : X → Set X) (z : X → ZMod 2)
    (hS : S ⊆ ⋃ x ∈ N, U x) (hd : (N : Set X).PairwiseDisjoint U)
    (h : ∀ x ∈ N, Par (S ∩ U x) (z x)) : Par S (∑ x ∈ N, z x) := by
  classical
  have h1 : S = ⋃ x ∈ N, S ∩ U x := by
    rw [← inter_iUnion₂]
    exact (inter_eq_left.2 hS).symm
  have hfin : S.Finite := by
    rw [h1]
    exact N.finite_toSet.biUnion fun x hx => (h x hx).1
  refine ⟨hfin, ?_⟩
  have h2 : S.ncard = ∑ x ∈ N, (S ∩ U x).ncard := by
    conv_lhs => rw [h1]
    have h3 := N.finite_toSet.ncard_biUnion (s := fun x => S ∩ U x) (fun x hx => (h x hx).1)
      fun x hx y hy hxy => (hd hx hy hxy).mono inter_subset_right inter_subset_right
    rw [finsum_mem_coe_finset] at h3
    exact h3
  rw [h2, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x hx => (h x hx).2

/-- A subset of a compact space without accumulation points is finite. -/
theorem finite_of_isolated [CompactSpace X] {N : Set X}
    (h : ∀ x, ∃ U ∈ 𝓝 x, N ∩ U ⊆ {x}) : N.Finite := by
  choose U hU hN using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  refine t.finite_toSet.subset fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  rw [show x = y from hN y ⟨hx, hxy⟩]
  exact hy

/-- The local numbers of solutions add up to the total number. -/
theorem eventually_par [CompactSpace X] [T2Space X] {N : Set X} (hN : N.Finite) (z : X → ZMod 2)
    (h0 : ∀ x ∉ N, ∃ U ∈ 𝓝 x, ∀ᶠ t in l, Sol t ∩ U = ∅)
    (h1 : ∀ x ∈ N, ∀ V ∈ 𝓝 x, ∃ U ∈ 𝓝 x, U ⊆ V ∧ ∀ᶠ t in l, Par (Sol t ∩ U) (z x)) :
    ∀ᶠ t in l, Par (Sol t) (∑ x ∈ hN.toFinset, z x) := by
  obtain ⟨V, hV, hd⟩ := hN.t2_separation
  choose! U hU hUV hP using fun x (hx : x ∈ N) => h1 x hx (V x) ((hV x).2.mem_nhds (hV x).1)
  choose! W hW hE using h0
  let G : X → Set X := fun x => by classical exact if x ∈ N then U x else W x
  have hG : ∀ x, G x ∈ 𝓝 x := by
    intro x
    by_cases hx : x ∈ N
    · simpa [G, hx] using hU x hx
    · simpa [G, hx] using hW x hx
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover G fun x _ => hG x
  have h2 : ∀ᶠ s in l, ∀ x ∈ t, x ∉ N → Sol s ∩ W x = ∅ :=
    (Filter.eventually_all_finset t).2 fun x _ => by
      by_cases hx : x ∈ N
      · exact Eventually.of_forall fun s h => absurd hx h
      · exact (hE x hx).mono fun s hs _ => hs
  have h3 : ∀ᶠ s in l, ∀ x ∈ hN.toFinset, Par (Sol s ∩ U x) (z x) :=
    (Filter.eventually_all_finset _).2 fun x hx => hP x (hN.mem_toFinset.1 hx)
  filter_upwards [h2, h3] with s hs2 hs3
  refine par_biUnion _ U z (fun x hx => ?_) ?_ hs3
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    by_cases hyN : y ∈ N
    · exact mem_iUnion₂.2 ⟨y, hN.mem_toFinset.2 hyN, by simpa [G, hyN] using hxy⟩
    · have h4 : x ∈ Sol s ∩ W y := ⟨hx, by simpa [G, hyN] using hxy⟩
      rw [hs2 y hy hyN] at h4
      exact h4.elim
  · intro x hx y hy hxy
    have hx' := hN.mem_toFinset.1 hx
    have hy' := hN.mem_toFinset.1 hy
    exact (hd hx' hy' hxy).mono (hUV x hx') (hUV y hy')

end Global

/-- The parity near zero is the parity near infinity. -/
theorem eq_of_punctured {X : Type*} {Sol : ℝ → Set X} {z₀ z₁ : ZMod 2}
    (h : ∀ t > 0, ∃ z, ∀ᶠ s in 𝓝[≠] t, Par (Sol s) z)
    (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), Par (Sol s) z₀) (h1 : ∀ᶠ s in atTop, Par (Sol s) z₁) : z₀ = z₁ := by
  choose! c hc using h
  have key : ∀ (z : ZMod 2) (O : Set ℝ), IsOpen O → (∀ s ∈ O, 0 < s) → (∀ s ∈ O, Par (Sol s) z) →
      ∀ s ∈ O, c s = z := by
    intro z O hO hpos hz s hs
    obtain ⟨r, hr1, hr2⟩ := ((hc s (hpos s hs)).and
      (nhdsWithin_le_nhds (hO.mem_nhds hs))).exists
    exact hr1.eq (hz r hr2)
  have hloc : ∀ t ∈ Ioi (0 : ℝ), ∀ᶠ s in 𝓝[Ioi 0] t, c t = c s := by
    intro t ht
    have h2 : ∀ᶠ s in 𝓝[≠] t, Par (Sol s) (c t) ∧ 0 < s :=
      (hc t ht).and (nhdsWithin_le_nhds (lt_mem_nhds ht))
    have h3 : ∀ᶠ s in 𝓝[≠] t, c s = c t := by
      filter_upwards [eventually_eventually_nhdsWithin.2 h2, self_mem_nhdsWithin] with s hs hst
      rw [isOpen_compl_singleton.nhdsWithin_eq hst] at hs
      obtain ⟨O, hO, hOo, hsO⟩ := _root_.mem_nhds_iff.1 hs
      exact key _ O hOo (fun r hr => (hO hr).2) (fun r hr => (hO hr).1) s hsO
    refine nhdsWithin_le_nhds ?_
    rw [eventually_nhdsWithin_iff] at h3
    filter_upwards [h3] with s hs
    by_cases hst : s = t
    · rw [hst]
    · exact (hs hst).symm
  have hconst : ∀ s ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ), c s = c t := fun s hs t ht =>
    isPreconnected_Ioi.induction₂ (fun x y => c x = c y) hloc (fun _ _ _ _ _ _ => Eq.trans)
      (fun _ _ _ _ => Eq.symm) hs ht
  obtain ⟨ε, hε, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h0
  obtain ⟨B, hB⟩ := eventually_atTop.1 h1
  have h3 := key z₀ (Ioo 0 ε) isOpen_Ioo (fun s hs => hs.1) (fun s hs => h2 hs) (ε / 2)
    ⟨half_pos hε, half_lt_self hε⟩
  have h4 := key z₁ (Ioi (max B 0)) isOpen_Ioi (fun s hs => (le_max_right _ _).trans_lt hs)
    (fun s hs => hB s ((le_max_left _ _).trans (le_of_lt hs))) (max B 0 + 1) (by simp)
  rw [← h3, ← h4]
  exact hconst _ (half_pos hε) _ ((le_max_right B 0).trans_lt (lt_add_one _))

section Fold

/-- A function with positive second derivative at a critical point takes each nearby value an even
number of times. -/
theorem fold_pos {τ τ' : ℝ → ℝ} {k : ℝ} (h : ∀ᶠ s in 𝓝 0, HasDerivAt τ (τ' s) s)
    (h0 : τ' 0 = 0) (h2 : HasDerivAt τ' k 0) (hk : 0 < k) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ η > 0, η ≤ η₀ ∧ (∀ s ∈ Ioo (-η) η, τ s = τ 0 → s = 0) ∧
      ∀ᶠ t in 𝓝[≠] (τ 0), Par {s | s ∈ Ioo (-η) η ∧ τ s = t} 0 := by
  have h3 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < τ' s / s := by
    have h4 := (hasDerivAt_iff_tendsto_slope.1 h2).eventually (lt_mem_nhds hk)
    filter_upwards [h4] with s hs
    rwa [slope_def_field, h0, sub_zero, sub_zero] at hs
  rw [eventually_nhdsWithin_iff] at h3
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (h.and h3)
  let η := min η₀ (r / 2)
  have hη : 0 < η := lt_min hη₀ (half_pos hr)
  have hηr : η < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hd : ∀ s ∈ Icc (-η) η, HasDerivAt τ (τ' s) s ∧ (s ≠ 0 → 0 < τ' s / s) := fun s hs => by
    refine hball ?_
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.2 hs).trans_lt hηr
  have hcont : ContinuousOn τ (Icc (-η) η) := fun s hs => (hd s hs).1.continuousAt.continuousWithinAt
  have hR : StrictMonoOn τ (Icc 0 η) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hcont.mono (Icc_subset_Icc (by linarith) le_rfl)) fun s hs => ?_
    rw [interior_Icc] at hs
    have h4 := hd s ⟨by linarith [hs.1], hs.2.le⟩
    rw [h4.1.deriv]
    exact (div_pos_iff_of_pos_right hs.1).1 (h4.2 hs.1.ne')
  have hL : StrictAntiOn τ (Icc (-η) 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hcont.mono (Icc_subset_Icc le_rfl hη.le)) fun s hs => ?_
    rw [interior_Icc] at hs
    have h4 := hd s ⟨hs.1.le, by linarith [hs.2]⟩
    rw [h4.1.deriv]
    by_contra h5
    exact absurd (h4.2 hs.2.ne) (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (not_lt.1 h5) hs.2.le))
  have h0R : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, hη.le⟩
  have h0L : (0 : ℝ) ∈ Icc (-η) 0 := ⟨by linarith, le_rfl⟩
  have hmin : ∀ s ∈ Ioo (-η) η, s ≠ 0 → τ 0 < τ s := by
    intro s hs hs0
    rcases lt_or_gt_of_ne hs0 with h4 | h4
    · exact hL ⟨hs.1.le, h4.le⟩ h0L h4
    · exact hR h0R ⟨h4.le, hs.2.le⟩ h4
  refine ⟨η, hη, min_le_left _ _, fun s hs hs0 => ?_, ?_⟩
  · by_contra h4
    exact (hmin s hs h4).ne' hs0
  have hηR : τ 0 < τ η := hR h0R ⟨hη.le, le_rfl⟩ hη
  have hηL : τ 0 < τ (-η) := hL ⟨le_rfl, by linarith⟩ h0L (by linarith)
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hηR), nhdsWithin_le_nhds (gt_mem_nhds hηL),
    self_mem_nhdsWithin] with t ht1 ht2 ht0
  rcases lt_or_gt_of_ne ht0 with h4 | h4
  · have h5 : {s | s ∈ Ioo (-η) η ∧ τ s = t} = ∅ := by
      refine eq_empty_of_forall_notMem fun s hs => ?_
      by_cases h6 : s = 0
      · rw [← hs.2, h6] at h4
        exact lt_irrefl _ h4
      · exact absurd (hmin s hs.1 h6) (by rw [hs.2]; exact not_lt.2 h4.le)
    rw [h5]
    exact par_empty
  · obtain ⟨a, ha, hat⟩ := intermediate_value_Ioo hη.le
      (hcont.mono (Icc_subset_Icc (by linarith) le_rfl)) ⟨h4, ht1⟩
    obtain ⟨b, hb, hbt⟩ := intermediate_value_Ioo' (by linarith : -η ≤ 0)
      (hcont.mono (Icc_subset_Icc le_rfl hη.le)) ⟨h4, ht2⟩
    have h5 : {s | s ∈ Ioo (-η) η ∧ τ s = t} = {a, b} := by
      ext s
      constructor
      · rintro ⟨hs, hst⟩
        rcases le_total 0 s with h6 | h6
        · exact Or.inl (hR.injOn ⟨h6, hs.2.le⟩ ⟨ha.1.le, ha.2.le⟩ (hst.trans hat.symm))
        · exact Or.inr (hL.injOn ⟨hs.1.le, h6⟩ ⟨hb.1.le, hb.2.le⟩ (hst.trans hbt.symm))
      · rintro (rfl | rfl)
        · exact ⟨⟨by linarith [ha.1], ha.2⟩, hat⟩
        · exact ⟨⟨hb.1, by linarith [hb.2]⟩, hbt⟩
    have h6 : a ≠ b := by linarith [ha.1, hb.2] |> fun (h : b < a) => h.ne'
    rw [h5]
    refine ⟨(finite_singleton b).insert a, ?_⟩
    rw [ncard_pair h6]
    rfl

/-- A function with nonzero second derivative at a critical point takes each nearby value an even
number of times. -/
theorem fold {τ τ' : ℝ → ℝ} {k : ℝ} (h : ∀ᶠ s in 𝓝 0, HasDerivAt τ (τ' s) s)
    (h0 : τ' 0 = 0) (h2 : HasDerivAt τ' k 0) (hk : k ≠ 0) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ η > 0, η ≤ η₀ ∧ (∀ s ∈ Ioo (-η) η, τ s = τ 0 → s = 0) ∧
      ∀ᶠ t in 𝓝[≠] (τ 0), Par {s | s ∈ Ioo (-η) η ∧ τ s = t} 0 := by
  rcases lt_or_gt_of_ne hk with h3 | h3
  · obtain ⟨η, hη, hη0, h4, h5⟩ := fold_pos (τ := fun s => -τ s) (τ' := fun s => -τ' s) (k := -k)
      (h.mono fun s hs => hs.neg) (by simp [h0]) h2.neg (neg_pos.2 h3) hη₀
    refine ⟨η, hη, hη0, fun s hs hs0 => h4 s hs (by simp [hs0]), ?_⟩
    have h6 : Tendsto (fun t : ℝ => -t) (𝓝[≠] (τ 0)) (𝓝[≠] (-τ 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht h7
      exact ht (neg_injective h7)
    filter_upwards [h6.eventually h5] with t ht
    simpa using ht
  · exact fold_pos h h0 h2 h3 hη₀

end Fold

end SurfaceEmbedding.EulerEven
