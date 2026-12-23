-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Core
public import SurfaceEmbedding.Proofs.PreparedList

@[expose] public section

/-!
# Two lists, one after the other

Sums and partial sums over a lexicographic sum, sums over a part of a list, and Lemma 2.3 for a list with any
finite index set.
-/

namespace SurfaceEmbedding.CoreJoin

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

section Sums

variable {ι κ A : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid A]

lemma sum_lex (f : ι ⊕ₗ κ → A) :
    ∑ x, f x = ∑ i, f (toLex (Sum.inl i)) + ∑ j, f (toLex (Sum.inr j)) := by
  rw [← (toLex : ι ⊕ κ ≃ ι ⊕ₗ κ).sum_comp f, Fintype.sum_sum_type]

variable [LinearOrder ι] [LinearOrder κ]

lemma sum_lt_inl (f : ι ⊕ₗ κ → A) (i : ι) :
    ∑ x with x < toLex (Sum.inl i), f x = ∑ i' with i' < i, f (toLex (Sum.inl i')) := by
  rw [Finset.sum_filter, sum_lex, Finset.sum_filter]
  have h1 : ∀ j : κ, ¬ (toLex (Sum.inr j) : ι ⊕ₗ κ) < toLex (Sum.inl i) :=
    fun j => (Sum.Lex.inl_lt_inr i j).not_gt
  simp only [Sum.Lex.inl_lt_inl_iff, h1, ite_false, Finset.sum_const_zero, add_zero]

lemma sum_lt_inr (f : ι ⊕ₗ κ → A) (j : κ) :
    ∑ x with x < toLex (Sum.inr j), f x =
      ∑ i, f (toLex (Sum.inl i)) + ∑ j' with j' < j, f (toLex (Sum.inr j')) := by
  rw [Finset.sum_filter, sum_lex, Finset.sum_filter]
  have h1 : ∀ i : ι, (toLex (Sum.inl i) : ι ⊕ₗ κ) < toLex (Sum.inr j) :=
    fun i => Sum.Lex.inl_lt_inr i j
  simp only [Sum.Lex.inr_lt_inr_iff, h1, ite_true]

omit [LinearOrder κ] in
lemma sum_orderIso [LinearOrder κ] (s : κ ≃o ι) (f : ι → A) (i : κ) :
    ∑ j with j < i, f (s j) = ∑ j with j < s i, f j := by
  rw [Finset.sum_filter, Finset.sum_filter, ← s.toEquiv.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by
    change _ = if s j < s i then f (s j) else 0
    simp only [s.lt_iff_lt]

omit [LinearOrder ι] in
/-- Terms that vanish off a part of the list may be omitted. -/
lemma sum_part (q : ι → Prop) [Fintype {i // q i}] (f : ι → A) (h : ∀ i, ¬ q i → f i = 0) :
    ∑ i : {i // q i}, f i = ∑ i, f i := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter q) (p := q) (by simp) f, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hi : q i
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi, h i hi]

lemma sum_part_lt (q : ι → Prop) [Fintype {i // q i}] (f : ι → A) (h : ∀ i, ¬ q i → f i = 0)
    (j : {i // q i}) : ∑ i : {i // q i} with i < j, f i = ∑ i ∈ Finset.univ.filter (· < j.1), f i := by
  rw [Finset.sum_filter, Finset.sum_filter,
    ← sum_part q (fun i => if i < j.1 then f i else 0) fun i hi => by simp only [h i hi, ite_self]]
  rfl

end Sums

section Lists

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- A part of the second list keeps the position conditions of the joint list. -/
lemma position_concat_part {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {d : ι → CoordDisk M}
    {d' : κ → CoordDisk M} (h : Position (concat d d')) (q : κ → Prop) :
    Position (concat d fun j : {j // q j} => d' j) := by
  let φ : ι ⊕ₗ {j // q j} → ι ⊕ₗ κ := fun x => toLex (Sum.map id Subtype.val (ofLex x))
  have hφ : StrictMono φ := by
    rintro (i | i) (j | j) hij
    · have h1 : i < j := Sum.Lex.inl_lt_inl_iff.1 hij
      exact Sum.Lex.inl_lt_inl_iff.2 h1
    · exact Sum.Lex.inl_lt_inr _ _
    · exact absurd hij (Sum.Lex.inl_lt_inr j i).not_gt
    · have h1 : i < j := Sum.Lex.inr_lt_inr_iff.1 hij
      exact Sum.Lex.inr_lt_inr_iff.2 h1
  have h1 : (fun x => concat d d' (φ x)) = concat d fun j : {j // q j} => d' j := by
    funext x
    rcases x with i | i <;> rfl
  rw [← h1]
  exact PreparedList.position_comp h hφ

/-- Lemma 2.3 for a list with a finite index set. -/
theorem lemma23_fintype (h23 : Lemma23.{u}) [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] (g : Met M) {F n : M → E 4} {κ : Type} [Fintype κ]
    [LinearOrder κ] {d : κ → CoordDisk M} {P : Set M} {a : κ → M → ℝ} {k : ℕ} {u : M → E k}
    (hu : Smooth u) (hF : LiftEmb u F) (hnz : NonzeroOn F univ) (hP : P.Finite)
    (hdisj : ∀ i, Disjoint P (d i).closedDisk) (hn : IsUnitNormalOn F n Pᶜ) (hpos : Position d)
    (hbd : BoundaryOn F n d univ)
    (ha : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (a i) ∧ (∀ p ∈ (d i).carrier, 0 < a i p) ∧
      ∀ p ∉ (d i).carrier, a i p = 0)
    (hg : gam F + ∑ i, (d i).sq (fun p => a i p ^ 2) = (fun p => g.inner p : Ten M))
    (hhess : ∀ i, ∀ p ∈ (d i).closedDisk,
      0 < (d i).hess (gam F + ∑ j with j < i, (d j).sq fun p => a j p ^ 2) p) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : M → E 4, LiftEmb u f ∧ Iso g f ∧ (∀ p, dist (f p) (F p) < ε) ∧ LiftIsotopic u F f := by
  let s : Fin (Fintype.card κ) ≃o κ := Fintype.orderIsoFinOfCardEq κ rfl
  refine h23 M g F n _ (fun i => d (s i)) P (fun i => a (s i)) k u hu hF hnz hP (fun i => hdisj _) hn
    (PreparedList.position_comp hpos s.strictMono) ⟨fun i => hbd.ne_zero _, fun i => hbd.ne_neg _,
      fun i j hij => hbd.pos _ _ (s.injective.ne hij), fun i j hij => hbd.cross _ _ (s.injective.ne hij)⟩
    (fun i => ha _) (fun p v w => ?_) (fun i p hp => ?_) ε hε
  · have h1 : ∑ i, (d (s i)).sq (fun p => a (s i) p ^ 2) = ∑ i, (d i).sq fun p => a i p ^ 2 :=
      s.toEquiv.sum_comp fun i => (d i).sq fun p => a i p ^ 2
    rw [h1, hg]
  · rw [sum_orderIso s (fun j => (d j).sq fun p => a j p ^ 2) i]
    exact hhess _ p hp

end Lists

end SurfaceEmbedding.CoreJoin
