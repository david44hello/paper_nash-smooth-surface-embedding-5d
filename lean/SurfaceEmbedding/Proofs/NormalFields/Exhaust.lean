-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.NormalFields.Cancel
public import SurfaceEmbedding.Proofs.NormalFields.Hull

@[expose] public section

/-!
# Pushing the singular points of a normal field to infinity

On an open surface the singular points of a normal field are pushed out of the sets of an exhaustion,
one set after the other. On every compact set the field changes only finitely often.
-/

namespace SurfaceEmbedding.NormalFields

open Set Topology Filter Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F s : M → E 4} {κ : M → ℤ}
  {W Z K : Set M}

theorem St.finite_inter (h : St F s κ W Z) (hK : IsCompact K) (hKW : K ⊆ W) : (Z ∩ K).Finite := by
  have h1 : ∀ p ∈ K, {x | x ≠ p → x ∉ Z} ∈ 𝓝 p := fun p hp =>
    eventually_nhdsWithin_iff.1 (h.disc p (hKW hp))
  obtain ⟨t, _, ht⟩ := hK.elim_nhds_subcover (fun p => {x | x ≠ p → x ∉ Z}) h1
  refine t.finite_toSet.subset ?_
  rintro x ⟨hx, hxK⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hxK)
  by_cases h2 : x = y
  · exact h2 ▸ hy
  · exact (hxy h2 hx).elim

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

/-- The singular points in a finite set are pushed out of the compact set `L`, off the set `K`. -/
theorem push (hF : Imm F) {K L : Set M} (hK : IsClosed K)
    (hKL : ∀ x ∉ K, ¬ connectedComponentIn Kᶜ x ⊆ L) {A : Set M} (hA : A.Finite) :
    ∀ s κ Z, St F s κ univ Z → Z ∩ K = ∅ → Z ∩ L ⊆ A →
      ∃ s' κ' Z', EqOn s' s K ∧ St F s' κ' univ Z' ∧ Z' ∩ L = ∅ := by
  induction A, hA using Set.Finite.induction_on with
  | empty =>
    intro s κ Z h _ hZ
    exact ⟨s, κ, Z, fun _ _ => rfl, h, subset_empty_iff.1 hZ⟩
  | @insert a A _ _ ih =>
    intro s κ Z h hZK hZ
    by_cases ha : a ∈ Z ∩ L
    · have haK : a ∉ K := fun h1 => (hZK ▸ (⟨ha.1, h1⟩ : a ∈ Z ∩ K) : a ∈ (∅ : Set M))
      obtain ⟨w, hw, hwL⟩ := not_subset.1 (hKL a haK)
      have hsub := connectedComponentIn_subset Kᶜ a
      obtain ⟨s₁, κ₁, Z₁, he₁, hs₁, hZ₁, -⟩ := rel_of_isPreconnected hF isOpen_univ hK.isOpen_compl
        (subset_univ _) isPreconnected_connectedComponentIn hsub (mem_connectedComponentIn haK) hw
        s κ Z h
      obtain ⟨s₂, κ₂, Z₂, he₂, hs₂, hZ₂⟩ := ih s₁ κ₁ Z₁ hs₁ (by
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨hx, hxK⟩
        rcases hZ₁ hx with h3 | h3
        · exact (hZK ▸ (⟨h3.1, hxK⟩ : x ∈ Z ∩ K) : x ∈ (∅ : Set M))
        · exact hsub hw (h3 ▸ hxK)) (by
        rintro x ⟨hx, hxL⟩
        rcases hZ₁ hx with h3 | h3
        · exact (hZ ⟨h3.1, hxL⟩).resolve_left h3.2
        · exact (hwL (h3 ▸ hxL)).elim)
      rw [compl_compl] at he₁
      exact ⟨s₂, κ₂, Z₂, fun x hx => (he₂ hx).trans (he₁ hx), hs₂, hZ₂⟩
    · refine ih s κ Z h hZK fun x hx => (hZ hx).resolve_left ?_
      rintro rfl
      exact ha hx

/-- On an open surface a normal field with isolated singular points gives a normal field without
zeros. -/
theorem exists_reg_of_open [SecondCountableTopology M] (hM : IsOpenSurface M) (hF : Imm F)
    (h : St F s κ univ Z) : ∃ s', ∀ p, Reg F s' p := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E 2) M
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (E 2) M
  obtain ⟨K, hK0, hKc, hKi, hKx, hKn⟩ := exists_exhaustion hM
  let X := (M → E 4) × (M → ℤ) × Set M
  let P : ℕ → X → Prop := fun n x => St F x.1 x.2.1 univ x.2.2 ∧ x.2.2 ∩ K n = ∅
  have hstep : ∀ n x, P n x → ∃ y : X, P (n + 1) y ∧ EqOn y.1 x.1 (K n) := by
    rintro n x ⟨hx, hxK⟩
    obtain ⟨s', κ', Z', he, hs, hZ⟩ := push hF (hKc n).isClosed
      (fun x hx => hKn n x hx _ (hKc (n + 1))) (hx.finite_inter (hKc (n + 1)) (subset_univ _))
      x.1 x.2.1 x.2.2 hx hxK subset_rfl
    exact ⟨(s', κ', Z'), ⟨hs, hZ⟩, he⟩
  choose! next hP he using hstep
  let S : ℕ → X := fun n => Nat.rec (s, κ, Z) next n
  have hS : ∀ n, P n (S n) := fun n => by
    induction n with
    | zero => exact ⟨h, by rw [hK0, inter_empty]⟩
    | succ n ih => exact hP n (S n) ih
  have hmono : Monotone K := monotone_nat_of_le_succ fun n => (hKi n).trans interior_subset
  have hE : ∀ n m, n ≤ m → EqOn (S m).1 (S n).1 (K n) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hm ih => exact fun x hx => (he m (S m) (hS m) (hmono hm hx)).trans (ih hx)
  choose N hN using hKx
  have hlim : ∀ n, ∀ x ∈ K n, (S (N x)).1 x = (S n).1 x := by
    intro n x hx
    rcases le_total n (N x) with h1 | h1
    · exact hE n (N x) h1 hx
    · exact (hE (N x) n h1 (hN x)).symm
  refine ⟨fun x => (S (N x)).1 x, fun p => ?_⟩
  have hp := hKi _ (hN p)
  have h1 := hS (N p + 1)
  have h2 : p ∉ (S (N p + 1)).2.2 := fun h3 =>
    (h1.2 ▸ (⟨h3, interior_subset hp⟩ : p ∈ (S (N p + 1)).2.2 ∩ K (N p + 1)) : p ∈ (∅ : Set M))
  refine (h1.1.reg p (mem_univ p) h2).congr ?_
  filter_upwards [isOpen_interior.mem_nhds hp] with x hx using hlim _ x (interior_subset hx)

end SurfaceEmbedding.NormalFields
