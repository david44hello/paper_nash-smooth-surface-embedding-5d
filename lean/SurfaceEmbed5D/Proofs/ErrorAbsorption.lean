-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel

@[expose] public section

namespace SurfaceEmbed5D.Core

open scoped BigOperators

/-! ### Section 2.4: Signed error absorption and metric telescoping (Equations (2.4)–(2.5)) -/

/-- Exact inductive proof of Equations (2.4)–(2.5) from Section 2.4 (Proposition 2.1):
given additive operators `T_k` with `T_k(E_i) = 0` for `k ≤ i` and the update rule
`γ_{j+1} = γ_j + T_j(h - ∑_{i<j} E_i) + E_j`, every partial metric equals
`γ_0 + ∑_{k<j} T_k h + ∑_{i<j} (E_i - ∑_{k<j} T_k E_i)`, and cancels all errors once
`∑_{k<N} T_k` acts as the identity on `h` and all `E_i` (`i < N`). -/
theorem prop_2_1_signed_error_absorption
    {V : Type*} [AddCommGroup V]
    (T : ℕ → (V →+ V)) (γ₀ h : V) (E γ : ℕ → V)
    (h0 : γ 0 = γ₀)
    (hstep : ∀ j : ℕ, γ (j + 1) = γ j + T j (h - ∑ i ∈ Finset.range j, E i) + E j)
    (hdisj : ∀ k i : ℕ, k ≤ i → T k (E i) = 0) :
    (∀ j : ℕ,
      γ j = γ₀ + (∑ k ∈ Finset.range j, T k h) +
        ∑ i ∈ Finset.range j, (E i - ∑ k ∈ Finset.range j, T k (E i))) ∧
    (∀ N : ℕ,
      (∑ k ∈ Finset.range N, T k h = h) →
      (∀ i : ℕ, i < N → ∑ k ∈ Finset.range N, T k (E i) = E i) →
      γ N = γ₀ + h) := by
  have hmain : ∀ j : ℕ,
      γ j = γ₀ + (∑ k ∈ Finset.range j, T k h) +
        ∑ i ∈ Finset.range j, (E i - ∑ k ∈ Finset.range j, T k (E i)) := by
    intro j
    induction j with
    | zero =>
        simp [h0]
    | succ j ih =>
        rw [hstep j, ih]
        rw [map_sub, map_sum]
        rw [Finset.sum_range_succ (fun k => T k h), Finset.sum_range_succ]
        have hlast : ∑ k ∈ Finset.range (j + 1), T k (E j) = 0 := by
          refine Finset.sum_eq_zero (fun k hk => ?_)
          exact hdisj k j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        rw [hlast, sub_zero]
        have hsplit : ∑ i ∈ Finset.range j, (E i - ∑ k ∈ Finset.range (j + 1), T k (E i)) =
            (∑ i ∈ Finset.range j, (E i - ∑ k ∈ Finset.range j, T k (E i))) -
              ∑ i ∈ Finset.range j, T j (E i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_range_succ]
          abel
        rw [hsplit]
        abel
  refine ⟨hmain, ?_⟩
  intro N hsumh hsumE
  rw [hmain N, hsumh]
  have hzero : ∑ i ∈ Finset.range N, (E i - ∑ k ∈ Finset.range N, T k (E i)) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [hsumE i (Finset.mem_range.mp hi), sub_self]
  rw [hzero, add_zero]

end SurfaceEmbed5D.Core
