-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbed5D.Defs.Geometry
import SurfaceEmbed5D.Proofs.VecMetricHelpers
import Mathlib.Topology.Maps.OpenQuotient

@[expose] public section

namespace SurfaceEmbed5D.Core

/-! ### Section 5: Multi-component disjoint open-balls embedding (Theorem 1.1 existence in `ℝ⁵`) -/

/-- Section 5 (Theorem 1.1 multi-component existence):
Gluing topological embeddings of open partition pieces `C i` into pairwise disjoint open balls
in `ℝ⁵` yields a global topological embedding `F : M → ℝ⁵` (even when compact and noncompact
components coexist). -/
theorem disjoint_open_balls_embedding
    {M ι : Type*} [TopologicalSpace M]
    (C : ι → Set M) (hopen : ∀ i : ι, IsOpen (C i))
    (hpart : ∀ p : M, ∃! i : ι, p ∈ C i)
    (F : M → Vec 5) (c : ι → Vec 5) (r : ι → ℝ)
    (hEmb : ∀ i : ι, Topology.IsEmbedding (fun x : C i => F x.1))
    (hBall : ∀ (i : ι) (x : C i), vecDist (F x.1) (c i) < r i)
    (hDisj : ∀ i j : ι, i ≠ j → ∀ y : Vec 5,
      vecDist y (c i) < r i → ¬ vecDist y (c j) < r j) :
    Topology.IsEmbedding F := by
  have hcont : Continuous F := by
    refine continuous_def.mpr (fun U hU => ?_)
    have hEq : F ⁻¹' U = ⋃ i : ι, (Subtype.val : C i → M) '' ((fun x : C i => F x.1) ⁻¹' U) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Subtype.exists]
      constructor
      · intro hp
        obtain ⟨i, hi, _⟩ := hpart p
        exact ⟨i, p, hi, hp, rfl⟩
      · rintro ⟨i, q, _, hq, rfl⟩
        exact hq
    rw [hEq]
    refine isOpen_iUnion (fun i => ?_)
    have hsub : IsOpen ((fun x : C i => F x.1) ⁻¹' U) := hU.preimage (hEmb i).continuous
    exact (hopen i).isOpenMap_subtype_val _ hsub
  have hinj : Function.Injective F := by
    intro p q hpq
    obtain ⟨i, hi, _⟩ := hpart p
    obtain ⟨j, hj, _⟩ := hpart q
    have hij : i = j := by
      by_contra hne
      have hpB : vecDist (F p) (c i) < r i := hBall i ⟨p, hi⟩
      have hqB : vecDist (F q) (c j) < r j := hBall j ⟨q, hj⟩
      rw [hpq] at hpB
      exact hDisj i j hne (F q) hpB hqB
    subst hij
    have hsub : (⟨p, hi⟩ : C i) = ⟨q, hj⟩ := (hEmb i).injective hpq
    exact congrArg Subtype.val hsub
  refine ⟨?_, hinj⟩
  rw [Topology.isInducing_iff]
  ext U
  simp only [isOpen_induced_iff]
  constructor
  · intro hU
    have hpiece : ∀ i : ι, ∃ V : Set (Vec 5), IsOpen V ∧
        (fun x : C i => F x.1) ⁻¹' V = (Subtype.val : C i → M) ⁻¹' U := by
      intro i
      have hsub : IsOpen ((Subtype.val : C i → M) ⁻¹' U) := hU.preimage continuous_subtype_val
      rw [(hEmb i).isInducing.eq_induced, isOpen_induced_iff] at hsub
      exact hsub
    choose V hVopen hVeq using hpiece
    let W : Set (Vec 5) := ⋃ i : ι, (V i ∩ {y : Vec 5 | vecDist y (c i) < r i})
    refine ⟨W, isOpen_iUnion (fun i => (hVopen i).inter (isOpen_vecDist_ball (c i) (r i))), ?_⟩
    ext p
    simp only [W, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    obtain ⟨i, hi, _⟩ := hpart p
    constructor
    · rintro ⟨j, hjV, hjB⟩
      have hij : i = j := by
        by_contra hne
        exact hDisj i j hne (F p) (hBall i ⟨p, hi⟩) hjB
      subst hij
      have hmem : (⟨p, hi⟩ : C i) ∈ (fun x : C i => F x.1) ⁻¹' V i := hjV
      rw [hVeq i] at hmem
      exact hmem
    · intro hpU
      have hmem : (⟨p, hi⟩ : C i) ∈ (Subtype.val : C i → M) ⁻¹' U := hpU
      rw [← hVeq i] at hmem
      exact ⟨i, hmem, hBall i ⟨p, hi⟩⟩
  · rintro ⟨V, hV, rfl⟩
    exact hV.preimage hcont

end SurfaceEmbed5D.Core
