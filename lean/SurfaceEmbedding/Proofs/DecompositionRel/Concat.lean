-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Core

@[expose] public section

/-!
# The position conditions for two finite lists

The position conditions for the list `d` followed by the list `d'` are the conditions for both lists and
some conditions for the circles of `d'` in relation to the disks of `d`.
-/

namespace SurfaceEmbedding.DecompositionRel

open Set Topology Manifold Paper
open scoped ContDiff Manifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] {ι κ : Type} [LinearOrder ι]
  [LinearOrder κ] {d : ι → CoordDisk M} {d' : κ → CoordDisk M}

theorem position_concat [Finite ι] [Finite κ] (hd : Position d) (hd' : Position d')
    (htr : ∀ i j, ∀ p ∈ (d i).circle ∩ (d' j).circle, ∀ v : E 2,
      (d i).dρ p v = 0 → (d' j).dρ p v = 0 → v = 0)
    (h3 : ∀ i i' j, i < i' → (d i).circle ∩ (d i').circle ∩ (d' j).circle = ∅)
    (h3' : ∀ i j j', j < j' → (d i).circle ∩ (d' j).circle ∩ (d' j').circle = ∅)
    (hcr : ∀ i j, {p ∈ (d' j).circle ∩ (d i).closedDisk | ∃ v : E 2, v ≠ 0 ∧
      (d' j).dρ p v = 0 ∧ (d i).dxL p v = 0}.Finite)
    (hx : ∀ i i' j, i < i' → ∀ p ∈ (d i').circle ∩ (d' j).circle ∩ (d i).closedDisk,
      (d i).dxL p ((d i').Y p) ≠ 0 ∧ (d i).dxL p ((d' j).Y p) ≠ 0)
    (hx' : ∀ i j k, j ≠ k → ∀ p ∈ (d' j).circle ∩ (d' k).circle ∩ (d i).closedDisk,
      (d i).dxL p ((d' j).Y p) ≠ 0) : Position (concat d d') where
  locallyFinite := by
    have : Finite (ι ⊕ₗ κ) := Finite.of_equiv (ι ⊕ κ) toLex
    exact locallyFinite_of_finite _
  transverse := by
    refine Lex.forall.2 fun i => Lex.forall.2 fun j => ?_
    rcases i with i | i <;> rcases j with j | j
    · exact fun hij => hd.transverse i j fun h => hij (congrArg (fun k => toLex (Sum.inl k)) h)
    · exact fun _ => htr i j
    · exact fun _ p hp v hv hv' => htr j i p hp.symm v hv' hv
    · exact fun hij => hd'.transverse i j fun h => hij (congrArg (fun k => toLex (Sum.inr k)) h)
  no_triple := by
    refine Lex.forall.2 fun i => Lex.forall.2 fun j => Lex.forall.2 fun k => ?_
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;> intro hij hjk
    · exact hd.no_triple i j k (Sum.Lex.inl_lt_inl_iff.1 hij) (Sum.Lex.inl_lt_inl_iff.1 hjk)
    · exact h3 i j k (Sum.Lex.inl_lt_inl_iff.1 hij)
    · exact absurd hjk Sum.Lex.not_inr_lt_inl
    · exact h3' i j k (Sum.Lex.inr_lt_inr_iff.1 hjk)
    · exact absurd hij Sum.Lex.not_inr_lt_inl
    · exact absurd hij Sum.Lex.not_inr_lt_inl
    · exact absurd hjk Sum.Lex.not_inr_lt_inl
    · exact hd'.no_triple i j k (Sum.Lex.inr_lt_inr_iff.1 hij) (Sum.Lex.inr_lt_inr_iff.1 hjk)
  critical := by
    refine Lex.forall.2 fun i => Lex.forall.2 fun j => ?_
    rcases i with i | i <;> rcases j with j | j <;> intro hij
    · exact hd.critical i j (Sum.Lex.inl_lt_inl_iff.1 hij)
    · exact hcr i j
    · exact absurd hij Sum.Lex.not_inr_lt_inl
    · exact hd'.critical i j (Sum.Lex.inr_lt_inr_iff.1 hij)
  crossing := by
    refine Lex.forall.2 fun i => Lex.forall.2 fun j => Lex.forall.2 fun k => ?_
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;> intro hij hik hjk
    · exact hd.crossing i j k (Sum.Lex.inl_lt_inl_iff.1 hij) (Sum.Lex.inl_lt_inl_iff.1 hik)
        fun h => hjk (congrArg (fun k => toLex (Sum.inl k)) h)
    · exact fun p hp => (hx i j k (Sum.Lex.inl_lt_inl_iff.1 hij) p hp).1
    · exact fun p hp => (hx i k j (Sum.Lex.inl_lt_inl_iff.1 hik) p ⟨hp.1.symm, hp.2⟩).2
    · exact hx' i j k fun h => hjk (congrArg (fun k => toLex (Sum.inr k)) h)
    · exact absurd hij Sum.Lex.not_inr_lt_inl
    · exact absurd hij Sum.Lex.not_inr_lt_inl
    · exact absurd hik Sum.Lex.not_inr_lt_inl
    · exact hd'.crossing i j k (Sum.Lex.inr_lt_inr_iff.1 hij) (Sum.Lex.inr_lt_inr_iff.1 hik)
        fun h => hjk (congrArg (fun k => toLex (Sum.inr k)) h)
  tangency := by
    refine Lex.forall.2 fun i => ?_
    rcases i with i | i
    · exact hd.tangency i
    · exact hd'.tangency i

/-- A renumbering of the second list. -/
lemma concat_comp {κ' : Type} [LinearOrder κ'] (e : κ' ≃o κ) :
    concat d (d' ∘ e) = concat d d' ∘ (OrderIso.refl ι).sumLexCongr e := by
  funext i
  revert i
  refine Lex.forall.2 fun i => ?_
  rcases i with i | i <;> rfl

end SurfaceEmbedding.DecompositionRel
