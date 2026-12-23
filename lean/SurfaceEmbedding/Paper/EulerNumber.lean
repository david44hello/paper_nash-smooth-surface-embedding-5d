-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Tensors

@[expose] public section

/-!
# Two facts about the normal Euler number of an immersed closed connected surface in `ℝ⁴`

Section 3 of the paper uses them. They are proved in `Proofs/EulerEven.lean` and `Proofs/EulerInvariant.lean`.
-/

namespace SurfaceEmbedding

open Set Topology Manifold
open scoped Manifold ContDiff

universe u

/-- **Existence and parity of the normal Euler number.** An immersion of a closed connected surface in `ℝ⁴`
has a normal field with nondegenerate zeros whose number, counted with sign, is even. (The second
Stiefel-Whitney class of the normal bundle is `w₁(M)² + w₂(M) = 0`.) That every such field gives the same
number is classical and is not part of the statement. -/
def NormalEulerEven : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] (F : M → E 4), Imm F →
    ∃ k : ℤ, HasNormalEuler F (2 * k)

/-- **Invariance of the normal Euler number** under a smooth family of immersions: if some normal field of the
first immersion has signed count `k`, then so has some normal field of the last one. -/
def NormalEulerInvariant : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] (H : ℝ → M → E 4) (k : ℤ),
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 4) ∞ (fun z : ℝ × M => H z.1 z.2) →
    (∀ t ∈ Icc (0 : ℝ) 1, Imm (H t)) → HasNormalEuler (H 0) k → HasNormalEuler (H 1) k

end SurfaceEmbedding
