-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

@[expose] public section

namespace SurfaceEmbed5D.Core

open scoped BigOperators

/-! ### Section 3.1 & Section 5: Finite spanning-tree transfer and open-surface dual-graph clearing -/

/-- Iterative top-down construction of subtree degree sums on a finite rooted tree (`Fin (n + 1)`).
At step `m`, entries `i` with `n < i.val + m` have already stabilized. -/
private def finiteTreeShiftStep (n : ℕ) (parent : Fin (n + 1) → Fin (n + 1))
    (deg : Fin (n + 1) → ℤ) : ℕ → (Fin (n + 1) → ℤ)
  | 0 => fun _ => 0
  | m + 1 =>
      let prev := finiteTreeShiftStep n parent deg m
      fun i =>
        if i = 0 then 0
        else deg i + ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j ≠ 0 ∧ parent j = i), prev j

private lemma finiteTreeShiftStep_zero_val (n : ℕ) (parent : Fin (n + 1) → Fin (n + 1))
    (deg : Fin (n + 1) → ℤ) (m : ℕ) :
    finiteTreeShiftStep n parent deg m 0 = 0 := by
  cases m <;> simp [finiteTreeShiftStep]

private lemma finiteTreeShiftStep_stable (n : ℕ) (parent : Fin (n + 1) → Fin (n + 1))
    (hdec : ∀ i : Fin (n + 1), i ≠ 0 → (parent i).val < i.val)
    (deg : Fin (n + 1) → ℤ) :
    ∀ k : ℕ, ∀ m : ℕ, k ≤ m → ∀ i : Fin (n + 1), n - i.val < k →
      finiteTreeShiftStep n parent deg m i = finiteTreeShiftStep n parent deg k i := by
  intro k
  induction k with
  | zero =>
      intro m _ i hi
      omega
  | succ k ih =>
      intro m hm i hi
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      have hkr : k ≤ r := by omega
      simp only [finiteTreeShiftStep]
      split_ifs with h0
      · rfl
      · congr 1
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj' := (Finset.mem_filter.mp hj).2
        have hlt : i.val < j.val := by
          have := hdec j hj'.1
          rwa [hj'.2] at this
        have hjk : n - j.val < k := by omega
        exact ih r hkr j hjk

/-- Section 3.1: Finite spanning-tree degree transfer.
Given a rooted tree on `Fin (n + 1)` with root `0` and strictly decreasing parent indices
`(parent i).val < i.val` for `i ≠ 0`, defines the subtree-sum shift `shift i` so that every
non-root face ends with degree `0` and the root carries the entire initial sum `∑ i, deg i`. -/
theorem graph_degree_transfer_finite
    (n : ℕ) (parent : Fin (n + 1) → Fin (n + 1))
    (_hroot : parent 0 = 0)
    (hdec : ∀ i : Fin (n + 1), i ≠ 0 → (parent i).val < i.val)
    (deg : Fin (n + 1) → ℤ) :
    ∃ shift : Fin (n + 1) → ℤ,
      shift 0 = 0 ∧
      (∀ i : Fin (n + 1), i ≠ 0 →
        deg i - shift i +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j ≠ 0 ∧ parent j = i), shift j = 0) ∧
      (deg 0 - shift 0 +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j ≠ 0 ∧ parent j = 0), shift j =
        ∑ i : Fin (n + 1), deg i) := by
  let shift : Fin (n + 1) → ℤ := finiteTreeShiftStep n parent deg (n + 1)
  have hshift0 : shift 0 = 0 := finiteTreeShiftStep_zero_val n parent deg (n + 1)
  have hfixed : ∀ i : Fin (n + 1), i ≠ 0 →
      shift i = deg i +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j ≠ 0 ∧ parent j = i), shift j := by
    intro i hi
    have hstep : shift i = deg i +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j ≠ 0 ∧ parent j = i),
          finiteTreeShiftStep n parent deg n j := by
      simp [shift, finiteTreeShiftStep, hi]
    rw [hstep]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := (Finset.mem_filter.mp hj).2
    have hlt : i.val < j.val := by
      have := hdec j hj'.1
      rwa [hj'.2] at this
    have hjn : n - j.val < n := by omega
    exact (finiteTreeShiftStep_stable n parent hdec deg n (n + 1) (Nat.le_succ n) j hjn).symm
  have hnonroot : ∀ i : Fin (n + 1), i ≠ 0 →
      deg i - shift i +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j ≠ 0 ∧ parent j = i), shift j = 0 := by
    intro i hi
    rw [hfixed i hi]
    ring
  -- Global conservation: summing `deg i - shift i + ∑_{parent j = i} shift j` over all `i` equals `∑ i, deg i`.
  have hsum_children :
      ∑ i : Fin (n + 1),
        (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j ≠ 0 ∧ parent j = i), shift j) =
      ∑ j : Fin (n + 1), shift j := by
    have hfib :
        ∑ i : Fin (n + 1),
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j ≠ 0 ∧ parent j = i), shift j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j ≠ 0), shift j := by
      rw [← Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter (fun j : Fin (n + 1) => j ≠ 0))
            (g := parent) (t := Finset.univ)
            (fun j _ => Finset.mem_univ (parent j))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 1
      ext j
      simp
    rw [hfib]
    have huniv : Finset.univ = insert (0 : Fin (n + 1)) (Finset.univ.filter (fun j : Fin (n + 1) => j ≠ 0)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      exact em (j = 0)
    conv_rhs => rw [huniv]
    rw [Finset.sum_insert]
    · simp [hshift0]
    · simp
  have hroot_sum :
      deg 0 - shift 0 +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j ≠ 0 ∧ parent j = 0), shift j =
      ∑ i : Fin (n + 1), deg i := by
    have htotal :
        ∑ i : Fin (n + 1),
          (deg i - shift i +
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j ≠ 0 ∧ parent j = i), shift j) =
        ∑ i : Fin (n + 1), deg i := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_children]
      ring
    have hsingle :
        ∑ i : Fin (n + 1),
          (deg i - shift i +
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j ≠ 0 ∧ parent j = i), shift j) =
        deg 0 - shift 0 +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j ≠ 0 ∧ parent j = 0), shift j := by
      refine Finset.sum_eq_single 0 ?_ ?_
      · intro i _ hi
        exact hnonroot i hi
      · intro h0
        exact absurd (Finset.mem_univ 0) h0
    rw [← hsingle, htotal]
  exact ⟨shift, hshift0, hnonroot, hroot_sum⟩

/-- Iterative bottom-up construction of escaping degree flow on an infinite locally finite
exhaustion. At step `k`, every vertex `v` with `level v < k` has stabilized. -/
private def openGraphShiftStep {V : Type*} (pre : V → Finset V) (deg : V → ℤ) : ℕ → (V → ℤ)
  | 0 => fun _ => 0
  | k + 1 =>
      let prev := openGraphShiftStep pre deg k
      fun v => deg v + ∑ u ∈ pre v, prev u

private lemma openGraphShiftStep_stable {V : Type*}
    (level : V → ℕ) (next : V → V)
    (hinc : ∀ v : V, level v < level (next v))
    (pre : V → Finset V) (hpre : ∀ v u : V, u ∈ pre v ↔ next u = v)
    (deg : V → ℤ) :
    ∀ k : ℕ, ∀ m : ℕ, k ≤ m → ∀ v : V, level v < k →
      openGraphShiftStep pre deg m v = openGraphShiftStep pre deg k v := by
  intro k
  induction k with
  | zero =>
      intro m _ v hv
      omega
  | succ k ih =>
      intro m hm v hv
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      have hkr : k ≤ r := by omega
      simp only [openGraphShiftStep]
      congr 1
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hnext : next u = v := (hpre v u).mp hu
      have hlt : level u < level v := by
        have := hinc u
        rwa [hnext] at this
      exact ih r hkr u (by omega)

/-- Section 5 (Theorem 1.2(1)): On an infinite locally finite directed exhaustion
(`level v < level (next v)` with finite preimages `pre v`), finite edge transfers clear every
vertex degree identically to zero. -/
theorem graph_degree_clearing_open
    {V : Type*} [DecidableEq V]
    (level : V → ℕ) (next : V → V)
    (hinc : ∀ v : V, level v < level (next v))
    (pre : V → Finset V) (hpre : ∀ v u : V, u ∈ pre v ↔ next u = v)
    (deg : V → ℤ) :
    ∃ shift : V → ℤ,
      ∀ v : V, deg v - shift v + ∑ u ∈ pre v, shift u = 0 := by
  let shift : V → ℤ := fun v => openGraphShiftStep pre deg (level v + 1) v
  refine ⟨shift, fun v => ?_⟩
  have hval : shift v = deg v + ∑ u ∈ pre v, shift u := by
    change openGraphShiftStep pre deg (level v + 1) v = _
    simp only [openGraphShiftStep]
    congr 1
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have hnext : next u = v := (hpre v u).mp hu
    have hlt : level u < level v := by
      have := hinc u
      rwa [hnext] at this
    exact openGraphShiftStep_stable level next hinc pre hpre deg (level u + 1) (level v)
      (by omega) u (Nat.lt_succ_self _)
  rw [hval]
  ring

end SurfaceEmbed5D.Core
