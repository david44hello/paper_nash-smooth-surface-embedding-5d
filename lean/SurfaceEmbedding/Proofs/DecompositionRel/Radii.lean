-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Generic

@[expose] public section

/-!
# Generic radii and linear parts with prescribed exceptional sets

The choice of the radii and of the linear parts for Lemma 2.4 leaves the freedom to avoid further null sets.
The crossings of two new circles also avoid a given set of curves.
-/

namespace SurfaceEmbedding.DecompositionRel

open Set Topology Filter Metric Manifold MeasureTheory Decomposition
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {ι : Type*} (S : Sys M ι) [Countable ι]

/-- Generic radii outside the null sets `B i`: the circles are transverse without triple points, and no
two of them meet at a point of `O`. -/
theorem exists_radii [T2Space M] {ε : ι → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ (S.tri i).δ)
    {B : ι → Set ℝ} (hB : ∀ i, volume (B i) = 0) {O : Set M}
    (hO : ∀ i x, 0 < x → x < ε i → ((S.tri i).R + x) ^ 2 ∉ B i →
      (O ∩ (S.tri i).circ ((S.tri i).R + x)).Countable) :
    ∃ σ : ι → ℝ, (∀ i, 0 < σ i ∧ σ i < ε i) ∧ (∀ i, S.rad σ i ^ 2 ∉ B i) ∧
      (∀ i j, i ≠ j → (S.tri i).Reg (S.rad σ i) (S.tri j) (S.rad σ j) ∨
        (S.tri j).Reg (S.rad σ j) (S.tri i) (S.rad σ i)) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → S.ci σ i ∩ S.ci σ j ∩ S.ci σ k = ∅) ∧
      ∀ i j, i ≠ j → O ∩ S.ci σ i ∩ S.ci σ j = ∅ := by
  obtain ⟨n, hn⟩ := exists_injective_nat ι
  let P : ι → (ι → ℝ) → ℝ → Prop := fun i σ x => ((0 < x ∧ x < ε i) ∧ ((S.tri i).R + x) ^ 2 ∉ B i) ∧
    (∀ j, n j < n i → 0 < S.rad σ j → S.rad σ j ≤ (S.tri j).R + (S.tri j).δ →
      ((S.tri i).R + x) ^ 2 ∉ (S.tri j).critVals (S.tri i) (S.rad σ j)) ∧
    (∀ j k, n j < n i → n k < n i → (S.ci σ j ∩ S.ci σ k).Finite → ∀ p ∈ S.ci σ j ∩ S.ci σ k,
      ((S.tri i).R + x) ^ 2 ≠ ‖(S.tri i).φ p - (S.tri i).c‖ ^ 2) ∧
    ∀ j, n j < n i → (O ∩ S.ci σ j).Countable → ∀ p ∈ O ∩ S.ci σ j,
      ((S.tri i).R + x) ^ 2 ≠ ‖(S.tri i).φ p - (S.tri i).c‖ ^ 2
  obtain ⟨σ, hσ⟩ := exists_seq_choice n P (by
      rintro i σ σ' x h ⟨h1, h2, h3, h4⟩
      have hr : ∀ j, n j < n i → S.rad σ j = S.rad σ' j := fun j hj => by
        rw [Sys.rad, Sys.rad, h j hj]
      have hc : ∀ j, n j < n i → S.ci σ j = S.ci σ' j := fun j hj => by rw [Sys.ci, Sys.ci, hr j hj]
      refine ⟨h1, fun j hj => ?_, fun j k hj hk => ?_, fun j hj => ?_⟩
      · rw [← hr j hj]
        exact h2 j hj
      · rw [← hc j hj, ← hc k hk]
        exact h3 j k hj hk
      · rw [← hc j hj]
        exact h4 j hj) (by
      intro i σ
      have hN : volume (B i ∪ ((⋃ j ∈ {j | n j < n i ∧ 0 < S.rad σ j ∧
          S.rad σ j ≤ (S.tri j).R + (S.tri j).δ}, (S.tri j).critVals (S.tri i) (S.rad σ j)) ∪
          ((⋃ q ∈ {q : ι × ι | (S.ci σ q.1 ∩ S.ci σ q.2).Finite},
            (fun p => ‖(S.tri i).φ p - (S.tri i).c‖ ^ 2) '' (S.ci σ q.1 ∩ S.ci σ q.2)) ∪
          ⋃ j ∈ {j | (O ∩ S.ci σ j).Countable},
            (fun p => ‖(S.tri i).φ p - (S.tri i).c‖ ^ 2) '' (O ∩ S.ci σ j)))) = 0 := by
        refine measure_union_null (hB i) (measure_union_null ?_ (measure_union_null ?_ ?_))
        · refine (measure_biUnion_null_iff (to_countable _)).2 fun j hj => ?_
          exact Tri.volume_critVals hj.2.1.le hj.2.2
        · refine (measure_biUnion_null_iff (to_countable _)).2 fun q hq => ?_
          exact ((show (S.ci σ q.1 ∩ S.ci σ q.2).Finite from hq).image _).measure_zero _
        · refine (measure_biUnion_null_iff (to_countable _)).2 fun j hj => ?_
          exact ((show (O ∩ S.ci σ j).Countable from hj).image _).measure_zero _
      obtain ⟨x, h1, h2, h3⟩ := exists_radius (S.tri i).R_pos (hε i).1 hN
      simp only [mem_union, not_or] at h3
      obtain ⟨h3, h4, h5, h6⟩ := h3
      refine ⟨x, ⟨⟨h1, h2⟩, h3⟩, fun j hj hp hd hmem => h4 ?_, fun j k hj hk hf p hp heq => h5 ?_,
        fun j hj hf p hp heq => h6 ?_⟩
      · exact mem_biUnion (x := j) ⟨hj, hp, hd⟩ hmem
      · exact mem_biUnion (x := (j, k)) hf ⟨p, hp, heq.symm⟩
      · exact mem_biUnion (x := j) hf ⟨p, hp, heq.symm⟩)
  have hpos : ∀ i, 0 < S.rad σ i := fun i => add_pos (S.tri i).R_pos (hσ i).1.1.1
  have hle : ∀ i, S.rad σ i ≤ (S.tri i).R + (S.tri i).δ := fun i =>
    add_le_add_right ((hσ i).1.1.2.le.trans (hε i).2) _
  have hreg : ∀ i j, n j < n i → (S.tri j).Reg (S.rad σ j) (S.tri i) (S.rad σ i) := fun i j hij =>
    Tri.reg_of_notMem (hle i) ((hσ i).2.1 j hij (hpos j) (hle j))
  have hfin : ∀ i j, i ≠ j → (S.ci σ i ∩ S.ci σ j).Finite := by
    intro i j hij
    rcases lt_or_gt_of_ne (hn.ne hij) with h | h
    · exact (hreg j i h).finite (hpos i) (hle i) (hle j)
    · rw [inter_comm]
      exact (hreg i j h).finite (hpos j) (hle j) (hle i)
  have hlast : ∀ i j k, i ≠ j → n i < n k → n j < n k →
      ∀ p, p ∈ S.ci σ i → p ∈ S.ci σ j → p ∉ S.ci σ k := by
    intro i j k hij hik hjk p hi hj hk
    exact (hσ k).2.2.1 i j hik hjk (hfin i j hij) p ⟨hi, hj⟩
      (congrArg (· ^ 2) ((Tri.mem_circ (hle k)).1 hk).2).symm
  have hlastO : ∀ j k, n j < n k → ∀ p ∈ O, p ∈ S.ci σ j → p ∉ S.ci σ k := by
    intro j k hjk p hp hj hk
    exact (hσ k).2.2.2 j hjk (hO j (σ j) (hσ j).1.1.1 (hσ j).1.1.2 (hσ j).1.2) p ⟨hp, hj⟩
      (congrArg (· ^ 2) ((Tri.mem_circ (hle k)).1 hk).2).symm
  refine ⟨σ, fun i => (hσ i).1.1, fun i => (hσ i).1.2, fun i j hij => ?_, fun i j k hij hik hjk => ?_,
    fun i j hij => ?_⟩
  · rcases lt_or_gt_of_ne (hn.ne hij) with h | h
    · exact Or.inl (hreg j i h)
    · exact Or.inr (hreg i j h)
  · refine eq_empty_iff_forall_notMem.2 ?_
    rintro p ⟨⟨hi, hj⟩, hk⟩
    have h1 := hn.ne hij
    have h2 := hn.ne hik
    have h3 := hn.ne hjk
    rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;>
      rcases lt_or_gt_of_ne h3 with c | c
    · exact hlast i j k hij b c p hi hj hk
    · exact hlast i k j hik a c p hi hk hj
    · omega
    · exact hlast i k j hik a c p hi hk hj
    · exact hlast i j k hij b c p hi hj hk
    · omega
    · exact hlast j k i hjk a b p hj hk hi
    · exact hlast j k i hjk a b p hj hk hi
  · refine eq_empty_iff_forall_notMem.2 ?_
    rintro p ⟨⟨hp, hi⟩, hj⟩
    rcases lt_or_gt_of_ne (hn.ne hij) with h | h
    · exact hlastO i j h p hp hi hj
    · exact hlastO j i h p hp hj hi

/-- Generic linear parts outside the null sets `B i`, for given circles and a countable set of points. -/
theorem exists_linear_parts {ε : ι → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ (S.tri i).δ) {ρ : ι → ℝ}
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ (S.tri i).R + (S.tri i).δ) {X : Set M} (hX : X.Countable)
    {B : ι → Set (E 2)} (hB : ∀ i, volume (B i) = 0) :
    ∃ a : ι → E 2, (∀ i, ‖a i‖ < ε i) ∧ (∀ i, a i ∉ B i) ∧
      (∀ i j, a i ∉ (S.tri j).badLin (S.tri i) (ρ j) ((S.tri i).α (S.dir i))) ∧
      ∀ i j, i ≠ j → ∀ p ∈ X, p ∈ (S.tri i).big → p ∈ (S.tri j).big →
        cross (S.pc i (a i) p) (S.pc j (a j) p) ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_injective_nat ι
  let P : ι → (ι → E 2) → E 2 → Prop := fun i a x => (‖x‖ < ε i ∧ x ∉ B i) ∧
    (∀ j, x ∉ (S.tri j).badLin (S.tri i) (ρ j) ((S.tri i).α (S.dir i))) ∧
    ∀ j, n j < n i → ‖a j‖ < (S.tri j).δ → ∀ p ∈ X, p ∈ (S.tri j).big → p ∈ (S.tri i).big →
      cross (S.pc j (a j) p) (S.pc i x p) ≠ 0
  obtain ⟨a, ha⟩ := exists_seq_choice n P (by
      rintro i a a' x h ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun j hj => ?_⟩
      rw [← h j hj]
      exact h3 j hj) (by
      intro i a
      have hN : volume (B i ∪
          ((⋃ j, (S.tri j).badLin (S.tri i) (ρ j) ((S.tri i).α (S.dir i))) ∪
          ⋃ j ∈ {j | ‖a j‖ < (S.tri j).δ}, ⋃ p ∈ {p ∈ X | p ∈ (S.tri j).big ∧ p ∈ (S.tri i).big},
            {x : E 2 | cross (S.pc j (a j) p) (S.pc i x p) = 0})) = 0 := by
        refine measure_union_null (hB i) (measure_union_null ?_ ?_)
        · exact measure_iUnion_null fun j => Tri.volume_badLin (hρ j).1 (hρ j).2 _
        · refine (measure_biUnion_null_iff (to_countable _)).2 fun j hj => ?_
          refine (measure_biUnion_null_iff (hX.mono fun p hp => hp.1)).2 fun p hp => ?_
          exact Tri.volume_parallel _ ((S.tri i).big_subset hp.2.2) (Tri.cov_ne_zero hj hp.2.1)
      obtain ⟨x, h1, h2⟩ := exists_linear (hε i).1 hN
      simp only [mem_union, not_or] at h2
      obtain ⟨h2, h3, h4⟩ := h2
      refine ⟨x, ⟨h1, h2⟩, fun j hj => h3 (mem_iUnion.2 ⟨j, hj⟩),
        fun j _ hj p hp hp1 hp2 h => h4 ?_⟩
      exact mem_biUnion (x := j) hj (mem_biUnion (x := p) ⟨hp, hp1, hp2⟩ h))
  refine ⟨a, fun i => (ha i).1.1, fun i => (ha i).1.2, fun i => (ha i).2.1,
    fun i j hij p hp hpi hpj => ?_⟩
  rcases lt_or_gt_of_ne (hn.ne hij) with h | h
  · exact (ha j).2.2 i h ((ha i).1.1.trans_le (hε i).2) p hp hpi hpj
  · rw [cross_swap, neg_ne_zero]
    exact (ha i).2.2 j h ((ha j).1.1.trans_le (hε j).2) p hp hpj hpi

end SurfaceEmbedding.DecompositionRel
