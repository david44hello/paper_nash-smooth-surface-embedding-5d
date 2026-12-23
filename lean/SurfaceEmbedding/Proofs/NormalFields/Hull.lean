-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# Exhaustions without bounded complementary components

In a space without compact components every compact set is contained in a compact set whose
complement has no relatively compact component.
-/

namespace SurfaceEmbedding.NormalFields

open Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- A set together with the relatively compact components of its complement. -/
def hull (K : Set X) : Set X :=
  {x | x ∈ K ∨ ∃ L, IsCompact L ∧ connectedComponentIn Kᶜ x ⊆ L}

theorem subset_hull (K : Set X) : K ⊆ hull K := fun _ hx => .inl hx

theorem mem_hull_of_mem_component {K : Set X} {x y : X} (hx : x ∉ hull K)
    (hy : y ∈ connectedComponentIn Kᶜ x) : y ∉ hull K := by
  have hxK : x ∈ Kᶜ := fun h => hx (.inl h)
  rintro (h | ⟨L, hL, h⟩)
  · exact connectedComponentIn_subset _ _ hy h
  · rw [← connectedComponentIn_eq hy] at h
    exact hx (.inr ⟨L, hL, h⟩)

/-- The complement of the hull has no relatively compact component. -/
theorem not_subset_of_notMem_hull {K : Set X} {x : X} (hx : x ∉ hull K) {L : Set X}
    (hL : IsCompact L) : ¬ connectedComponentIn (hull K)ᶜ x ⊆ L := by
  intro h
  have hxK : x ∈ Kᶜ := fun h => hx (.inl h)
  refine hx (.inr ⟨L, hL, Subset.trans ?_ h⟩)
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hxK) fun y hy => mem_hull_of_mem_component hx hy

theorem isClosed_hull [LocallyConnectedSpace X] {K : Set X} (hK : IsClosed K) :
    IsClosed (hull K) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hxK : x ∈ Kᶜ := fun h => hx (.inl h)
  exact Filter.mem_of_superset (hK.isOpen_compl.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn hxK)) fun y hy => mem_hull_of_mem_component hx hy

/-- A relatively compact component of the complement of `K` cannot stay outside a neighbourhood of
`K`. -/
theorem false_of_component_subset [T2Space X] [LocallyConnectedSpace X]
    (hX : ∀ x : X, ¬ IsCompact (connectedComponent x)) {K L L' : Set X} (hK : IsClosed K)
    (hKL : K ⊆ interior L) {x : X} (hx : x ∉ K) (hL' : IsCompact L')
    (h1 : connectedComponentIn Kᶜ x ⊆ L') (h2 : connectedComponentIn Kᶜ x ⊆ Lᶜ) : False := by
  set C := connectedComponentIn Kᶜ x with hC
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have h3 : closure C ⊆ Kᶜ := by
    refine (closure_mono h2).trans ?_
    rw [closure_compl]
    exact compl_subset_compl.2 hKL
  have h4 : IsClosed C := closure_subset_iff_isClosed.1
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure hxC) h3)
  have h5 : IsClopen C := ⟨h4, hK.isOpen_compl.connectedComponentIn⟩
  exact hX x ((hL'.of_isClosed_subset h4 h1).of_isClosed_subset isClosed_connectedComponent
    (h5.connectedComponent_subset hxC))

theorem isCompact_hull [T2Space X] [LocallyConnectedSpace X] [WeaklyLocallyCompactSpace X]
    (hX : ∀ x : X, ¬ IsCompact (connectedComponent x)) {K : Set X} (hK : IsCompact K) :
    IsCompact (hull K) := by
  classical
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  have hfr : IsCompact (frontier L) := hL.of_isClosed_subset isClosed_frontier
    (hL.isClosed.frontier_subset)
  have hfrK : ∀ y ∈ frontier L, y ∈ Kᶜ := fun y hy h => hy.2 (hKL h)
  obtain ⟨t, htf, ht⟩ := hfr.elim_nhds_subcover (fun y => connectedComponentIn Kᶜ y) fun y hy =>
    hK.isClosed.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn (hfrK y hy))
  let B : X → Set X := fun y =>
    if h : ∃ L, IsCompact L ∧ connectedComponentIn Kᶜ y ⊆ L then h.choose else ∅
  have hB : ∀ y, IsCompact (B y) := fun y => by
    by_cases h : ∃ L, IsCompact L ∧ connectedComponentIn Kᶜ y ⊆ L
    · simp only [B, dif_pos h]
      exact h.choose_spec.1
    · simp only [B, dif_neg h]
      exact isCompact_empty
  refine (hL.union (t.isCompact_biUnion fun y _ => hB y)).of_isClosed_subset
    (isClosed_hull hK.isClosed) ?_
  rintro x (hx | ⟨L', hL', hx⟩)
  · exact .inl (interior_subset (hKL hx))
  by_cases hxK : x ∈ K
  · exact .inl (interior_subset (hKL hxK))
  have hxC : x ∈ connectedComponentIn Kᶜ x := mem_connectedComponentIn hxK
  by_cases hC : ∃ y ∈ connectedComponentIn Kᶜ x, y ∈ frontier L
  · obtain ⟨y, hy, hyL⟩ := hC
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hyL)
    have h1 : connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ z :=
      (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hyz).symm
    have h2 : ∃ L, IsCompact L ∧ connectedComponentIn Kᶜ z ⊆ L := ⟨L', hL', h1 ▸ hx⟩
    refine .inr (mem_iUnion₂.2 ⟨z, hz, ?_⟩)
    simp only [B, dif_pos h2]
    exact h2.choose_spec.2 (h1 ▸ hxC)
  · push Not at hC
    have h1 : connectedComponentIn Kᶜ x ⊆ interior L ∪ Lᶜ := by
      intro y hy
      by_cases h : y ∈ L
      · by_contra h2
        exact hC y hy ⟨subset_closure h, fun h3 => h2 (.inl h3)⟩
      · exact .inr h
    have h2 := isPreconnected_iff_subset_of_disjoint.1
      (isPreconnected_connectedComponentIn (x := x) (F := Kᶜ)) (interior L) Lᶜ isOpen_interior
      hL.isClosed.isOpen_compl h1 (by
        ext y
        simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
        exact fun h => h.2.2 (interior_subset h.2.1))
    rcases h2 with h2 | h2
    · exact .inl (interior_subset (h2 hxC))
    · exact (false_of_component_subset hX hK.isClosed hKL hxK hL' hx h2).elim

/-- An exhaustion by compact sets whose complements have no relatively compact components. It starts
with the empty set. -/
theorem exists_exhaustion [T2Space X] [LocallyConnectedSpace X] [WeaklyLocallyCompactSpace X]
    [SigmaCompactSpace X] (hX : ∀ x : X, ¬ IsCompact (connectedComponent x)) :
    ∃ K : ℕ → Set X, K 0 = ∅ ∧ (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ interior (K (n + 1))) ∧
      (∀ x, ∃ n, x ∈ K n) ∧ ∀ n, ∀ x ∉ K n, ∀ L, IsCompact L →
        ¬ connectedComponentIn (K n)ᶜ x ⊆ L := by
  let C := CompactExhaustion.choice X
  have hstep : ∀ K : {K : Set X // IsCompact K}, ∃ L : {K : Set X // IsCompact K},
      K.1 ⊆ interior L.1 := fun K => by
    obtain ⟨L, hL, h⟩ := exists_compact_superset K.2
    exact ⟨⟨L, hL⟩, h⟩
  choose next hnext using hstep
  let S : ℕ → {K : Set X // IsCompact K} := fun n => Nat.rec ⟨∅, isCompact_empty⟩
    (fun n K => ⟨hull ((next K).1 ∪ C (n + 1)),
      isCompact_hull hX ((next K).2.union (C.isCompact (n + 1)))⟩) n
  have hS : ∀ n, (S (n + 1)).1 = hull ((next (S n)).1 ∪ C (n + 1)) := fun n => rfl
  refine ⟨fun n => (S n).1, rfl, fun n => (S n).2, fun n => ?_, fun x => ?_, fun n x hx L hL => ?_⟩
  · refine (hnext (S n)).trans (interior_mono ?_)
    change _ ⊆ (S (n + 1)).1
    rw [hS]
    exact subset_union_left.trans (subset_hull _)
  · obtain ⟨n, hn⟩ := C.exists_mem x
    refine ⟨n + 1, ?_⟩
    change x ∈ (S (n + 1)).1
    rw [hS]
    exact subset_hull _ (.inr (C.subset n.le_succ hn))
  · cases n with
    | zero =>
      intro h
      have h1 : connectedComponentIn (∅ : Set X)ᶜ x = connectedComponent x := by
        rw [compl_empty, connectedComponentIn_univ]
      change connectedComponentIn (∅ : Set X)ᶜ x ⊆ L at h
      rw [h1] at h
      exact hX x (hL.of_isClosed_subset isClosed_connectedComponent h)
    | succ n => exact not_subset_of_notMem_hull hx hL

end SurfaceEmbedding.NormalFields
