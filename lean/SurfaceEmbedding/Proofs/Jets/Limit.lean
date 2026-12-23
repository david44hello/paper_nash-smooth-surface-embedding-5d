-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Tensors

@[expose] public section

/-!
# Locally finite sequences of changes

Topological tools: locally finite covers by small compact sets, open neighbourhoods of the members of a
locally finite family, cutoff functions in the plane, and the limit of a sequence of changes with
locally finite supports.
-/

namespace SurfaceEmbedding.Jets

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u v

section Limit

variable {X Y ι : Type*} [TopologicalSpace X]

omit [TopologicalSpace X] in
/-- The steps of a sequence of changes, one for each index in the order of an enumeration. -/
theorem exists_sequence [Encodable ι] {V : ι → Set X} (Inv : (X → Y) → Prop)
    (Done : ι → (X → Y) → Prop) {F₀ : X → Y} (h0 : Inv F₀)
    (step : ∀ i F, Inv F → ∃ F', Inv F' ∧ Done i F' ∧ (∀ p ∉ V i, F' p = F p) ∧
      ∀ j, Done j F → Done j F') :
    ∃ s : ℕ → X → Y, (∀ m, Inv (s m)) ∧ (∀ i m, Encodable.encode i < m → Done i (s m)) ∧
      ∀ m p, (∀ i, Encodable.encode i = m → p ∉ V i) → s (m + 1) p = s m p := by
  classical
  choose! next h1 h2 h3 h4 using step
  let adv : ℕ → (X → Y) → X → Y := fun m F =>
    match Encodable.decode₂ ι m with
    | some i => next i F
    | none => F
  let s : ℕ → X → Y := fun m => Nat.rec F₀ (fun m F => adv m F) m
  have hs : ∀ m, s (m + 1) = adv m (s m) := fun _ => rfl
  have hsome : ∀ m i, Encodable.encode i = m → ∀ F, adv m F = next i F := by
    intro m i hi F
    have : Encodable.decode₂ ι m = some i := by rw [← hi]; exact Encodable.encodek₂ i
    simp only [adv, this]
  have hnone : ∀ m, (∀ i : ι, Encodable.encode i ≠ m) → ∀ F, adv m F = F := by
    intro m hm F
    have : Encodable.decode₂ ι m = none := by
      rw [Option.eq_none_iff_forall_not_mem]
      intro i hi
      exact hm i (Encodable.mem_decode₂.1 hi)
    simp only [adv, this]
  have hInv : ∀ m, Inv (s m) := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      rw [hs]
      by_cases h : ∃ i : ι, Encodable.encode i = m
      · obtain ⟨i, hi⟩ := h
        rw [hsome m i hi]
        exact h1 i _ ih
      · rw [hnone m fun i hi => h ⟨i, hi⟩]
        exact ih
  refine ⟨s, hInv, fun i m hm => ?_, fun m p hp => ?_⟩
  · induction m with
    | zero => omega
    | succ m ih =>
      rw [hs]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | h
      · by_cases h' : ∃ j : ι, Encodable.encode j = m
        · obtain ⟨j, hj⟩ := h'
          rw [hsome m j hj]
          exact h4 j _ (hInv m) i (ih h)
        · rw [hnone m fun j hj => h' ⟨j, hj⟩]
          exact ih h
      · rw [hsome m i h]
        exact h2 i _ (hInv m)
  · rw [hs]
    by_cases h : ∃ i : ι, Encodable.encode i = m
    · obtain ⟨i, hi⟩ := h
      rw [hsome m i hi]
      exact h3 i _ (hInv m) p (hp i hi)
    · rw [hnone m fun i hi => h ⟨i, hi⟩]

/-- A sequence of changes with locally finite supports has a limit. Near each point the limit is
one of the maps of the sequence, with any finite number of steps done. -/
theorem exists_limit [Countable ι] {V : ι → Set X} (hV : LocallyFinite V) (Inv : (X → Y) → Prop)
    (Done : ι → (X → Y) → Prop) {F₀ : X → Y} (h0 : Inv F₀)
    (step : ∀ i F, Inv F → ∃ F', Inv F' ∧ Done i F' ∧ (∀ p ∉ V i, F' p = F p) ∧
      ∀ j, Done j F → Done j F') :
    ∃ F : X → Y, ∀ p, ∀ s : Finset ι, ∃ F', Inv F' ∧ (∀ i ∈ s, Done i F') ∧ F =ᶠ[𝓝 p] F' := by
  have := Encodable.ofCountable ι
  obtain ⟨s, h1, h2, h3⟩ := exists_sequence Inv Done h0 step
  have hN : ∀ p, ∃ N, ∃ U ∈ 𝓝 p, ∀ m ≥ N, ∀ q ∈ U, s m q = s N q := by
    intro p
    obtain ⟨U, hU, hf⟩ := hV p
    obtain ⟨N, hN⟩ := (hf.image Encodable.encode).bddAbove
    refine ⟨N + 1, U, hU, fun m hm q hq => ?_⟩
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [← ih]
      refine h3 m q fun i hi hqi => ?_
      have := hN (mem_image_of_mem _ (show i ∈ {i | (V i ∩ U).Nonempty} from ⟨q, hqi, hq⟩))
      omega
  choose N U hU hNU using hN
  refine ⟨fun p => s (N p) p, fun p t => ?_⟩
  set m := max (N p) (t.sup fun i => Encodable.encode i + 1) with hm
  refine ⟨s m, h1 m, fun i hi => h2 i m ?_, ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self _)
      ((Finset.le_sup (f := fun i => Encodable.encode i + 1) hi).trans (le_max_right _ _))
  · filter_upwards [hU p] with q hq
    rw [hNU p m (le_max_left _ _) q hq]
    have h4 := hNU q (max (N p) (N q)) (le_max_right _ _) q (mem_of_mem_nhds (hU q))
    rw [← h4]
    exact hNU p _ (le_max_left _ _) q hq

end Limit

section Covers

variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]

/-- A locally finite cover by open sets of given bases of neighbourhoods, with smaller compact sets
that still cover. -/
theorem exists_cover_basis {ι : X → Type v} {P : ∀ p, ι p → Prop} {B : ∀ p, ι p → Set X}
    (hb : ∀ p, (𝓝 p).HasBasis (P p) (B p)) (hB : ∀ p i, P p i → IsOpen (B p i))
    (hc : ∀ p i, P p i → IsCompact (closure (B p i))) :
    ∃ (α : Type u) (_ : Countable α) (c : α → X) (r : ∀ a, ι (c a)) (K : α → Set X),
      (∀ a, P (c a) (r a)) ∧ LocallyFinite (fun a => B (c a) (r a)) ∧ (∀ a, IsCompact (K a)) ∧
      (∀ a, K a ⊆ B (c a) (r a)) ∧ ⋃ a, K a = univ := by
  obtain ⟨α, c, r, h1, h2, h3⟩ := refinement_of_locallyCompact_sigmaCompact_of_nhds_basis hb
  obtain ⟨K, k1, k2, k3⟩ := exists_iUnion_eq_closed_subset (fun a => hB _ _ (h1 a))
    (fun x => h3.point_finite x) h2
  refine ⟨α, countable_univ_iff.1 (h3.countable_univ fun a =>
    ⟨c a, mem_of_mem_nhds ((hb (c a)).mem_of_mem (h1 a))⟩), c, r, K, h1, h3, fun a => ?_, k3, k1⟩
  exact (hc _ _ (h1 a)).of_isClosed_subset (k2 a) ((k3 a).trans subset_closure)

/-- A locally finite cover by open sets that are subordinate to given neighbourhoods, with smaller
compact sets that still cover. -/
theorem exists_cover (N : X → Set X) (hN : ∀ p, N p ∈ 𝓝 p) :
    ∃ (α : Type u) (_ : Countable α) (c : α → X) (U K : α → Set X), (∀ a, IsOpen (U a)) ∧
      LocallyFinite U ∧ (∀ a, IsCompact (K a)) ∧ (∀ a, K a ⊆ U a) ∧ (∀ a, U a ⊆ N (c a)) ∧
      ⋃ a, K a = univ := by
  have hb : ∀ p : X, (𝓝 p).HasBasis
      (fun s : Set X => p ∈ s ∧ IsOpen s ∧ s ⊆ N p ∧ IsCompact (closure s)) id := by
    intro p
    refine ⟨fun t => ⟨fun ht => ?_, fun ⟨s, hs, hst⟩ =>
      mem_of_superset (hs.2.1.mem_nhds hs.1) hst⟩⟩
    obtain ⟨C, hCc, hC⟩ := exists_compact_mem_nhds p
    refine ⟨interior (t ∩ N p ∩ C), ⟨?_, isOpen_interior, ?_, ?_⟩, ?_⟩
    · exact mem_interior_iff_mem_nhds.2 (inter_mem (inter_mem ht (hN p)) hC)
    · exact interior_subset.trans fun q hq => hq.1.2
    · exact hCc.of_isClosed_subset isClosed_closure
        (closure_minimal (interior_subset.trans inter_subset_right) hCc.isClosed)
    · exact interior_subset.trans fun q hq => hq.1.1
  obtain ⟨α, hα, c, U, K, h1, h2, h3, h4, h5⟩ :=
    exists_cover_basis hb (fun p s hs => hs.2.1) fun p s hs => hs.2.2.2
  exact ⟨α, hα, c, U, K, fun a => (h1 a).2.1, h2, h3, h4, fun a => (h1 a).2.2.1, h5⟩

/-- Compact members of a locally finite family have locally finite open neighbourhoods. -/
theorem exists_locallyFinite_nhds {ι : Type*} {C : ι → Set X} (hC : LocallyFinite C) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, C i ⊆ U i) ∧ LocallyFinite U := by
  choose N hN hNf using hC
  obtain ⟨α, _, c, W, K, -, w2, k1, k2, k3, k4⟩ := exists_cover N hN
  -- `U i` leaves out the compact sets that do not meet `C i`
  refine ⟨fun i => (⋃ a : {a // Disjoint (K a) (C i)}, K a)ᶜ, fun i => ?_, fun i p hp => ?_, ?_⟩
  · have hK : LocallyFinite K := w2.subset k2
    exact ((hK.comp_injective Subtype.val_injective).isClosed_iUnion
      fun a => (k1 a.1).isClosed).isOpen_compl
  · simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun a ha => disjoint_left.1 a.2 ha hp
  · intro p
    obtain ⟨V, hV, hVf⟩ := w2 p
    refine ⟨V, hV, ?_⟩
    refine (hVf.biUnion fun a _ => hNf (c a)).subset ?_
    rintro i ⟨q, hq, hqV⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 (k4.ge (mem_univ q))
    simp only [mem_compl_iff, mem_iUnion, not_exists] at hq
    have h1 : ¬ Disjoint (K a) (C i) := fun h => hq ⟨a, h⟩ ha
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 h1
    exact mem_biUnion (x := a) ⟨q, k2 a ha, hqV⟩ ⟨x, hx', k3 a (k2 a hx)⟩

end Covers

/-- A smooth cutoff in the plane: one near a compact set and zero off a compact part of a given
neighbourhood. -/
theorem exists_cutoff {S W : Set (E 2)} (hS : IsCompact S) (hW : IsOpen W) (hSW : S ⊆ W) :
    ∃ (ζ : E 2 → ℝ) (K : Set (E 2)), ContDiff ℝ ∞ ζ ∧ IsCompact K ∧ K ⊆ W ∧ (∀ x ∉ K, ζ x = 0) ∧
      (∀ x, 0 ≤ ζ x) ∧ ∀ x ∈ S, ζ =ᶠ[𝓝 x] 1 := by
  obtain ⟨K₀, hK₀, h1, h2⟩ := exists_compact_between hS hW hSW
  obtain ⟨K, hK, h3, h4⟩ := exists_compact_between hK₀ hW h2
  obtain ⟨f, f0, f1, f2⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡 2)
    (isOpen_interior (s := K)).isClosed_compl hK₀.isClosed
    (disjoint_left.2 fun x hx hx' => hx (h3 hx'))
  refine ⟨f, K, contMDiff_iff_contDiff.1 f.contMDiff, hK, h4, fun x hx => ?_, fun x => (f2 x).1,
    fun x hx => ?_⟩
  · exact f0 fun h => hx (interior_subset h)
  · filter_upwards [isOpen_interior.mem_nhds (h1 hx)] with y hy using f1 (interior_subset hy)

end SurfaceEmbedding.Jets
