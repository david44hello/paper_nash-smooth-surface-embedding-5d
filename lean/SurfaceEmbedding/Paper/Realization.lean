-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Loops

@[expose] public section

/-!
# The realization theorem for velocity loops

For `q = 2` this is Proposition 7.1 of OpenAI, *Smooth isometric immersions of closed surfaces into Euclidean
four-space*, 23 September 2026. Lemma 2.2 of the paper needs it for every `q ≥ 2`. It is proved in
`Proofs/RealizationCq.lean` from `SmallIncrement` and `ExactCorrection`.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

/-- Every velocity loop over a disk of a closed immersed surface with nowhere-zero second fundamental form, whose
amplitude is smooth, positive on the disk and zero outside, is realized by exact smooth immersions, with
convergence in `C^q` on the exterior. -/
def RealizationAt (q : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M]
    (F : M → E 4) (d : CoordDisk M) (a : M → ℝ) (L : VelocityLoop F d a),
    Imm F → NonzeroOn F univ → ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a → (∀ p ∈ d.carrier, 0 < a p) →
    (∀ p ∉ d.carrier, a p = 0) → ∃ f : ℝ → M → E 4, Realizes F d a L q f

/-- **Realization of a velocity loop**, with convergence in `C²` on the exterior. -/
def VelocityLoopRealization : Prop := RealizationAt.{u} 2

end SurfaceEmbedding
