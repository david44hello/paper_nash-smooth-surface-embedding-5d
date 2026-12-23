-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# The order of the disks

The index `(l, c, q)` stands for the member `q` of the cycle `c` in the block `l`. The order is
lexicographic. A linear order in which every element has finitely many predecessors is a finite
interval or the order of the natural numbers.
-/

namespace SurfaceEmbedding.Decomposition

open Finset

/-- The indices of the members: block, cycle and member of the cycle. -/
def Idx (N m : ℕ → ℕ) : Type := Σ l : ℕ, Fin (N l) × Fin (m l)

namespace Idx

variable {N m : ℕ → ℕ}

/-- The index as a triple of numbers with the lexicographic order. -/
def key (i : Idx N m) : ℕ ×ₗ (ℕ ×ₗ ℕ) := toLex (i.1, toLex ((i.2.1 : ℕ), (i.2.2 : ℕ)))

lemma key_injective : Function.Injective (key : Idx N m → _) := by
  rintro ⟨l, c, q⟩ ⟨l', c', q'⟩ h
  have h1 := congrArg ofLex h
  simp only [key, ofLex_toLex, Prod.mk.injEq] at h1
  obtain ⟨rfl, h2⟩ := h1
  have h3 := congrArg ofLex h2
  simp only [ofLex_toLex, Prod.mk.injEq] at h3
  obtain ⟨h4, h5⟩ := h3
  rw [Fin.ext h4, Fin.ext h5]

noncomputable instance : LinearOrder (Idx N m) := LinearOrder.lift' key key_injective

lemma lt_iff (i j : Idx N m) : i < j ↔ i.1 < j.1 ∨ i.1 = j.1 ∧
    ((i.2.1 : ℕ) < j.2.1 ∨ (i.2.1 : ℕ) = j.2.1 ∧ (i.2.2 : ℕ) < j.2.2) := by
  change key i < key j ↔ _
  rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff]
  rfl

lemma fst_le_of_le {i j : Idx N m} (h : i ≤ j) : i.1 ≤ j.1 := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · rcases (lt_iff i j).1 h with h | h
    · exact h.le
    · exact h.1.le

instance : Countable (Idx N m) := inferInstanceAs (Countable (Σ l : ℕ, Fin (N l) × Fin (m l)))

/-- All members of a finite set of blocks. -/
def blocks (s : Finset ℕ) : Finset (Idx N m) := s.sigma fun _ => univ

lemma mem_blocks {s : Finset ℕ} {i : Idx N m} : i ∈ blocks s ↔ i.1 ∈ s :=
  mem_sigma.trans (and_iff_left (mem_univ _))

noncomputable instance : LocallyFiniteOrderBot (Idx N m) :=
  LocallyFiniteOrderBot.ofIic' _ (fun i => (blocks (range (i.1 + 1))).filter (· ≤ i)) fun i j => by
    rw [mem_filter, mem_blocks, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (fst_le_of_le h), h⟩⟩

variable {V : Type*} [AddCommMonoid V]

lemma sum_blocks (s : Finset ℕ) (g : ∀ l, Fin (m l) → V) :
    ∑ j ∈ (blocks s : Finset (Idx N m)), g j.1 j.2.2 = ∑ l ∈ s, N l • ∑ q, g l q := by
  rw [blocks]
  refine (sum_sigma s (fun _ => univ) fun j : Σ l : ℕ, Fin (N l) × Fin (m l) => g j.1 j.2.2).trans ?_
  refine sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type]
  simp

/-- The member `y` of the block `l`. -/
def emb (l : ℕ) : Fin (N l) × Fin (m l) ↪ Idx N m :=
  ⟨fun y => ⟨l, y⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2⟩

lemma Iio_eq (i : Idx N m) : Iio i = blocks (range i.1) ∪
    ((Iio i.2.1 ×ˢ univ).map (emb i.1) ∪
      (({i.2.1} : Finset (Fin (N i.1))) ×ˢ Iio i.2.2).map (emb i.1)) := by
  ext j
  rw [mem_Iio, lt_iff, mem_union, mem_blocks, mem_range, mem_union, mem_map, mem_map]
  refine or_congr_right ?_
  constructor
  · obtain ⟨l', c', q'⟩ := j
    rintro ⟨h, h2⟩
    dsimp only at h h2
    subst h
    rcases h2 with h2 | ⟨h2, h3⟩
    · exact Or.inl ⟨(c', q'), mem_product.2 ⟨mem_Iio.2 (Fin.lt_def.2 h2), mem_univ _⟩, rfl⟩
    · exact Or.inr ⟨(c', q'), mem_product.2 ⟨mem_singleton.2 (Fin.ext h2),
        mem_Iio.2 (Fin.lt_def.2 h3)⟩, rfl⟩
  · rintro (⟨⟨a, b⟩, h, rfl⟩ | ⟨⟨a, b⟩, h, rfl⟩)
    · exact ⟨rfl, Or.inl (Fin.lt_def.1 (mem_Iio.1 (mem_product.1 h).1))⟩
    · exact ⟨rfl, Or.inr ⟨congrArg Fin.val (mem_singleton.1 (mem_product.1 h).1),
        Fin.lt_def.1 (mem_Iio.1 (mem_product.1 h).2)⟩⟩

/-- The sum over the predecessors of an index: whole blocks, whole cycles and a part of a cycle. -/
lemma sum_Iio (i : Idx N m) (g : ∀ l, Fin (m l) → V) :
    ∑ j ∈ Iio i, g j.1 j.2.2 = ∑ l ∈ range i.1, N l • ∑ q, g l q +
      ((i.2.1 : ℕ) • ∑ q, g i.1 q + ∑ q ∈ Iio i.2.2, g i.1 q) := by
  have hd1 : Disjoint (blocks (range i.1) : Finset (Idx N m))
      ((Iio i.2.1 ×ˢ univ).map (emb i.1) ∪
        (({i.2.1} : Finset (Fin (N i.1))) ×ˢ Iio i.2.2).map (emb i.1)) := by
    rw [disjoint_left]
    intro j hj hj'
    rw [mem_blocks, mem_range] at hj
    rw [mem_union, mem_map, mem_map] at hj'
    rcases hj' with ⟨y, -, rfl⟩ | ⟨y, -, rfl⟩ <;> exact lt_irrefl _ hj
  have hd2 : Disjoint ((Iio i.2.1 ×ˢ univ).map (emb i.1))
      ((({i.2.1} : Finset (Fin (N i.1))) ×ˢ Iio i.2.2).map (emb (m := m) i.1)) := by
    rw [disjoint_map, disjoint_left]
    rintro ⟨a, b⟩ h h'
    rw [mem_product, mem_Iio] at h
    rw [mem_product, mem_singleton] at h'
    exact h.1.ne h'.1
  rw [Iio_eq, sum_union hd1, sum_union hd2, sum_blocks, sum_map, sum_map]
  congr 2
  · refine (sum_product (Iio i.2.1) univ fun y => g i.1 y.2).trans ?_
    simp
  · refine (sum_product ({i.2.1} : Finset (Fin (N i.1))) (Iio i.2.2) fun y => g i.1 y.2).trans ?_
    simp

end Idx

section Rank

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- The number of predecessors. -/
def rank (i : ι) : ℕ := (Iio i).card

lemma rank_lt {i j : ι} (h : i < j) : rank i < rank j := by
  refine card_lt_card ((ssubset_iff_of_subset fun k hk => ?_).2 ⟨i, ?_, ?_⟩)
  · exact mem_Iio.2 ((mem_Iio.1 hk).trans h)
  · exact mem_Iio.2 h
  · simp

lemma rank_strictMono : StrictMono (rank : ι → ℕ) := fun _ _ => rank_lt

/-- Every smaller number is the rank of a predecessor. -/
lemma exists_rank_eq (i : ι) {n : ℕ} (hn : n < rank i) : ∃ j : ι, rank j = n := by
  have h1 : ((Iio i).image rank) = range (rank i) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
      exact mem_range.2 (rank_lt (mem_Iio.1 hj))
    · rw [card_range, card_image_of_injective _ rank_strictMono.injective]
      rfl
  have h2 : n ∈ (Iio i).image rank := by
    rw [h1]
    exact mem_range.2 hn
  obtain ⟨j, -, hj⟩ := mem_image.1 h2
  exact ⟨j, hj⟩

/-- An infinite order with finitely many predecessors of each element is the order of `ℕ`. -/
lemma exists_orderIso_nat [Infinite ι] : Nonempty (ℕ ≃o ι) := by
  have hsurj : Function.Surjective (rank : ι → ℕ) := by
    intro n
    obtain ⟨i, hi⟩ : ∃ i : ι, n < rank i := by
      by_contra h
      push Not at h
      have h1 : Set.Finite (Set.range (rank : ι → ℕ)) :=
        (Set.finite_Iic n).subset (by rintro _ ⟨i, rfl⟩; exact h i)
      exact Set.infinite_range_of_injective rank_strictMono.injective h1
    exact exists_rank_eq i hi
  exact ⟨(StrictMono.orderIsoOfSurjective rank rank_strictMono hsurj).symm⟩

end Rank

end SurfaceEmbedding.Decomposition
