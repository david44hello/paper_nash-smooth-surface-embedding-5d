-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition
public import SurfaceEmbedding.Proofs.DecompositionRel.Position
public import SurfaceEmbedding.Proofs.DecompositionRel.System

@[expose] public section

/-!
# Lemma 2.4 after a given list

The centres of the disks are taken from the sets of full measure for which almost every circle is in general
position to the coordinates of the given list. Then the radii and the linear parts are chosen as in
Lemma 2.4, with more exceptional sets.
-/

namespace SurfaceEmbedding

open Set Topology Filter Metric Manifold MeasureTheory Decomposition DecompositionRel
open scoped ContDiff Manifold

universe u

/-- Lemma 2.4 on a closed surface for a list that comes after a given list. -/
theorem lemma24Rel : Paper.Lemma24Rel.{u} := by
  intro M _ _ _ _ _ _ ι _ _ d γ h ψ 𝒰 hd hf hγ hγpos hh hhpos hψ hψ0 h𝒰 hcov
  let G : OpenPartialHomeomorph M (E 2) → Set (E 2) := fun φ =>
    {c | ∀ i, volume (badR (nf (d i) φ) (dom (d i) φ) c) = 0}
  have hG : ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, Dense (G φ) := fun φ hφ =>
    Measure.dense_of_ae (μ := (volume : Measure (E 2)))
      (ae_all_iff.2 fun i => ae_good_centre (d i) hφ)
  obtain ⟨N, m, S, hcover, hsub, hcen, hgood⟩ :=
    DecompositionRel.exists_system hγ hγpos hh hhpos hψ hψ0 h𝒰 hcov hG
  have hh' : IsSmoothSym (fun p => ψ p • h p : Ten M) := isSmoothSym_smul hh hψ
  have hne : ∀ i, ((S.tri i).big).Nonempty := fun i =>
    ⟨_, (S.tri i).c, mem_closedBall_self (by linarith [(S.tri i).R_pos, (S.tri i).δ_pos]), rfl⟩
  have hfin : Finite (Idx N m) :=
    Set.finite_univ_iff.1 (S.lf.finite_nonempty_of_compact.subset fun i _ => hne i)
  have : Fintype (Idx N m) := Fintype.ofFinite _
  obtain ⟨ε, hε, hε'⟩ := Sys.exists_perturb hγ hh hh' hgood
  obtain ⟨θ, hθ, hpos⟩ := DecompositionRel.exists_position hd hf S (fun i j => hcen j i) hε
  have h0 : ∀ i, 0 < (θ i).1 := fun i => (hθ i).1
  have h1 : ∀ i, (θ i).1 < (S.tri i).δ := fun i => (hθ i).2.1.trans_le (hε i).2
  have h2 : ∀ i, ‖(θ i).2‖ < (S.tri i).δ := fun i => (hθ i).2.2.trans_le (hε i).2
  have hdec := S.isDecomposition hγ hh' h0 h1 h2 hcover
    (hε' θ fun i => ⟨by rw [abs_of_pos (h0 i)]; exact (hθ i).2.1, (hθ i).2.2⟩) (hpos h0 h1 h2).1
  let e : Fin (Fintype.card (Idx N m)) ≃o Idx N m := Fintype.orderIsoFinOfCardEq _ rfl
  refine ⟨_, _, _, _, isDecomposition_comp hdec e, fun i => ?_, ?_⟩
  · obtain ⟨U, hU, hU'⟩ := hsub (e i)
    exact ⟨U, hU, (Tri.closedDisk_subset_big (h0 := h0 (e i)) (h1 := h1 (e i))).trans hU'⟩
  · rw [concat_comp e]
    exact position_comp (hpos h0 h1 h2).2 _

end SurfaceEmbedding
