-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Generic

@[expose] public section

/-!
# The position conditions for generic parameters
-/

namespace SurfaceEmbedding.Decomposition.Sys

open Set Topology Filter Metric Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  [T2Space M] {ι : Type*} [Countable ι] [LinearOrder ι]

/-- Arbitrarily small parameters satisfy the position conditions. -/
theorem exists_position (S : Sys M ι) {ε : ι → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ (S.tri i).δ) :
    ∃ θ : ι → ℝ × E 2, (∀ i, 0 < (θ i).1 ∧ (θ i).1 < ε i ∧ ‖(θ i).2‖ < ε i) ∧
      ∀ (h0 : ∀ i, 0 < (θ i).1) (h1 : ∀ i, (θ i).1 < (S.tri i).δ)
        (h2 : ∀ i, ‖(θ i).2‖ < (S.tri i).δ),
        Position fun i => (S.tri i).disk (S.dir i) (θ i).1 (θ i).2 (h0 i) (h1 i) (h2 i) := by
  obtain ⟨σ, hσ, hreg, htriple⟩ := S.exists_radii hε
  have hρ : ∀ i, 0 < S.rad σ i ∧ S.rad σ i ≤ (S.tri i).R + (S.tri i).δ := fun i =>
    ⟨add_pos (S.tri i).R_pos (hσ i).1, add_le_add_right ((hσ i).2.le.trans (hε i).2) _⟩
  have htrans : ∀ i j, i ≠ j → ∀ p ∈ S.ci σ i ∩ S.ci σ j, ∀ v : E 2,
      inner ℝ ((S.tri i).φ p - (S.tri i).c) (mfderiv (𝓡 2) (𝓡 2) (S.tri i).φ p v : E 2) = 0 →
      inner ℝ ((S.tri j).φ p - (S.tri j).c) (mfderiv (𝓡 2) (𝓡 2) (S.tri j).φ p v : E 2) = 0 →
      v = 0 := by
    rintro i j hij p ⟨hi, hj⟩ v hvi hvj
    rcases hreg i j hij with h | h
    · exact h.eq_zero (v := v) (hρ i).1 (hρ i).2 (hρ j).2 hi hj hvi hvj
    · exact h.eq_zero (v := v) (hρ j).1 (hρ j).2 (hρ i).2 hj hi hvj hvi
  have hfin : ∀ i j, i ≠ j → (S.ci σ i ∩ S.ci σ j).Finite := by
    intro i j hij
    rcases hreg i j hij with h | h
    · exact h.finite (hρ i).1 (hρ i).2 (hρ j).2
    · rw [inter_comm]
      exact h.finite (hρ j).1 (hρ j).2 (hρ i).2
  set X : Set M := ⋃ q ∈ {q : ι × ι | q.1 ≠ q.2}, S.ci σ q.1 ∩ S.ci σ q.2 with hX
  have hXc : X.Countable := (to_countable _).biUnion fun q hq => (hfin q.1 q.2 hq).countable
  obtain ⟨a, ha, hbad, hcross⟩ := S.exists_linear_parts hε hρ hXc
  refine ⟨fun i => (σ i, a i), fun i => ⟨(hσ i).1, (hσ i).2, ha i⟩, fun h0 h1 h2 => ?_⟩
  set d := fun i => (S.tri i).disk (S.dir i) (σ i) (a i) (h0 i) (h1 i) (h2 i) with hd
  have hbig : ∀ i, (d i).closedDisk ⊆ (S.tri i).big := fun i => Tri.closedDisk_subset_big
  have hsrc : ∀ i, ∀ p ∈ (d i).closedDisk,
      p ∈ ((S.tri i).phaseChart (S.dir i) (a i) (h2 i)).source := fun i p hp => (d i).image_subset hp
  have hcirc : ∀ i, (d i).circle ⊆ (d i).closedDisk := fun i => image_mono sphere_subset_closedBall
  have hdx : ∀ i, ∀ p ∈ (d i).closedDisk, ∀ v : E 2,
      ((d i).dxL p : E 2 →L[ℝ] ℝ) v = ∑ k, S.pc i (a i) p k * v k := fun i p hp v =>
    Tri.dxL_apply (hsrc i p hp) v
  have hcrit : ∀ i j, {p ∈ (d j).circle ∩ (d i).closedDisk | ∃ v : E 2, v ≠ 0 ∧
      (d j).dρ p v = 0 ∧ (d i).dxL p v = 0}.Finite := by
    intro i j
    refine (Tri.finite_critical_disk (hρ j).1 (hρ j).2 (hbad i j)).subset ?_
    rintro p ⟨⟨hp, hp'⟩, v, hv, hv1, hv2⟩
    exact ⟨⟨hp, hbig i hp'⟩, v, hv, (dρ_eq (d j) p v).1 hv1, (hdx i p hp' v).symm.trans hv2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact S.lf.subset hbig
  · intro i j hij p hp v hvi hvj
    exact htrans i j hij p hp v ((dρ_eq (d i) p v).1 hvi) ((dρ_eq (d j) p v).1 hvj)
  · intro i j k hij hjk
    exact htriple i j k hij.ne (hij.trans hjk).ne hjk.ne
  · intro i j _
    exact hcrit i j
  · rintro i j k hij _ hjk p ⟨⟨hj, hk⟩, hi⟩ hzero
    have hpX : p ∈ X := mem_biUnion (x := (j, k)) hjk ⟨hj, hk⟩
    have hj' := hcirc j hj
    have h3 := hcross i j hij.ne p hpX (hbig i hi) (hbig j hj')
    have h4 := CoordDisk.dxL_Y (d j) (hsrc j p hj')
    have h5 := (hdx i p hi ((d j).Y p)).symm.trans hzero
    have h6 := (hdx j p hj' ((d j).Y p)).symm.trans h4.1
    rw [Fin.sum_univ_two] at h5 h6
    apply h4.2
    have e0 : cross (S.pc i (a i) p) (S.pc j (a j) p) * (d j).Y p 0 = 0 := by
      rw [cross]
      linear_combination S.pc j (a j) p 1 * h5 - S.pc i (a i) p 1 * h6
    have e1 : cross (S.pc i (a i) p) (S.pc j (a j) p) * (d j).Y p 1 = 0 := by
      rw [cross]
      linear_combination S.pc i (a i) p 0 * h6 - S.pc j (a j) p 0 * h5
    ext l
    fin_cases l
    · exact (mul_eq_zero.1 e0).resolve_left h3
    · exact (mul_eq_zero.1 e1).resolve_left h3
  · intro i
    refine (hcrit i i).subset ?_
    rintro p ⟨hp, hp'⟩
    have h4 := CoordDisk.dxL_Y (d i) (hsrc i p (hcirc i hp))
    exact ⟨⟨hp, hcirc i hp⟩, _, h4.2, hp', h4.1⟩

end SurfaceEmbedding.Decomposition.Sys
