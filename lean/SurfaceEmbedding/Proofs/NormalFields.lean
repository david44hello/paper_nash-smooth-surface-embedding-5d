-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Steps
public import SurfaceEmbedding.Proofs.NormalFields.Exhaust
public import SurfaceEmbedding.Proofs.NormalFields.Generic

@[expose] public section

/-!
# Unit normal fields

The normal bundle of an immersion of a surface in `ℝ⁴` has a unit section if the surface is open, or
if it is closed and connected and the normal Euler number is zero.
-/

namespace SurfaceEmbedding

open Set Topology Filter Manifold
open scoped ContDiff Manifold

universe u

namespace NormalFields

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
  {F s : M → E 4}

/-- The zeros of a smooth normal field with nondegenerate zeros on a compact surface are finitely
many. -/
theorem finite_zeros [CompactSpace M] (hF : Imm F) (hs : IsNormalOn F s univ)
    (hz : ∀ p, s p = 0 → zeroIndex F s p ≠ 0) : {p | s p = 0}.Finite := by
  have h1 := St.start hF isOpen_univ
    (fun p hp => ⟨hs.1.contMDiffAt univ_mem, hs.2 p hp⟩) fun p _ => hz p
  simpa using h1.finite_inter isCompact_univ subset_rfl

/-- An immersion of a closed surface has a normal Euler number. -/
theorem exists_hasNormalEuler [CompactSpace M] [SecondCountableTopology M] (hF : Imm F) :
    ∃ k, HasNormalEuler F k := by
  obtain ⟨s, hs, hn, hz⟩ := exists_nondegenerate hF
  have h1 : IsNormalOn F s univ := ⟨hs.contMDiffOn, fun p _ => hn p⟩
  exact ⟨_, s, h1, finite_zeros hF h1 hz, hz, rfl⟩

end NormalFields

/-- The normal bundle of an immersion of a closed connected surface with normal Euler number zero has a
unit section. -/
theorem normalOfEulerZero : Paper.NormalOfEulerZero.{u} := by
  intro M _ _ _ _ _ _ _ F hF ⟨s, hs, hfin, hz, hsum⟩
  have h1 := NormalFields.St.start hF isOpen_univ
    (fun p hp => ⟨hs.1.contMDiffAt univ_mem, hs.2 p hp⟩) fun p _ => hz p
  have h2 : {p | p ∈ univ ∧ s p = 0} = {p | s p = 0} := by simp
  rw [h2] at h1
  obtain ⟨s', κ', Z', -, hs', hZ'⟩ := NormalFields.cancel h1 hF isOpen_univ isOpen_univ subset_rfl
    isPreconnected_univ (hfin.subset inter_subset_left)
    (by rw [finsum_mem_univ, ← finsum_mem_def, hsum])
  refine NormalFields.exists_unit fun p => hs'.reg p (mem_univ p) fun hp => ?_
  exact (hZ' hp).2 (mem_univ p)

/-- The normal bundle of an immersion of an open surface has a unit section. -/
theorem normalOfOpen : Paper.NormalOfOpen.{u} := by
  intro M _ _ _ _ _ F hM hF
  obtain ⟨s, hs, hn, hz⟩ := NormalFields.exists_nondegenerate hF
  have h1 := NormalFields.St.start hF isOpen_univ (fun p _ => ⟨hs p, hn p⟩) fun p _ => hz p
  obtain ⟨s', hs'⟩ := NormalFields.exists_reg_of_open hM hF h1
  exact NormalFields.exists_unit hs'

end SurfaceEmbedding
