-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Loops

@[expose] public section

/-!
# The periodic expansion of the metric of a rapidly oscillating map

The statement of [OAI], Lemma 7.2, used in Lemma 2.2. It is proved in `Proofs/Expansion.lean`.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The phase `x / z` on a disk. -/
noncomputable def CoordDisk.phase (d : CoordDisk M) (z : ℝ) (p : M) : ℝ := d.coord p 0 / z

/-- The map `G + ∑ zʲ Uⱼ(G; x / z)`, with `1 ≤ j ≤ m`. -/
noncomputable def fastMap {d : CoordDisk M} {N : Set PosJet} (U : ℕ → JetOp d N (E 4)) (m : ℕ) (z : ℝ)
    (G : M → E 4) (p : M) : E 4 :=
  G p + ∑ j ∈ Finset.Icc 1 m, z ^ j • (U j).ext G (d.phase z) p

/-- **Finite periodic expansion** ([OAI], Lemma 7.2). Let `V` be a velocity loop for an immersion of a closed
surface with nowhere-zero second fundamental form, and let the amplitude `a` be smooth, positive on the disk
and zero outside. For every `n ≥ 2` there are operators `U₁, …, Uₙ`, `A₁, …, Aₙ₋₁` and `Rₙ, …, R₂ₙ`, polynomial
above order two, with coefficients that are periodic in the phase and vanish outside the disk. The `Aᵣ` have
symmetric coefficients and are taken at the phase zero. For smooth `G` with 2-jets in the domain of `V` and
`z > 0` the map `f_z[G] = G + ∑ zʲ Uⱼ(G; x/z)` satisfies
`γ(f_z[G]) = a² dx² + γ(G) + ∑ zʳ Aᵣ(G) + ∑ zʳ Rᵣ(G; x/z)`. The derivative of the first corrector in the phase is
`V - v`, as in the proof of the source. -/
def PeriodicExpansion : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] (F : M → E 4) (d : CoordDisk M) (a : M → ℝ)
    (V : VelocityLoop F d a), Imm F → NonzeroOn F univ → ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a →
    (∀ p ∈ d.carrier, 0 < a p) → (∀ p ∉ d.carrier, a p = 0) → ∀ n : ℕ, 2 ≤ n →
    ∃ (U : ℕ → JetOp d V.N (E 4)) (A R : ℕ → JetOp d V.N (Fin 2 → Fin 2 → ℝ)),
      (∀ r, (A r).IsSym) ∧
      (∀ (G : E 2 → E 4) (x : E 2) (θ : ℝ), (x, jet G x) ∈ V.N →
        HasDerivAt (fun t => (U 1).eval G x t) (V.V (x, jet G x) θ - loopMean (x, jet G x)) θ) ∧
      ∀ G : M → E 4, Smooth G → (∀ p ∈ d.closedDisk, (d.coord p, jet (d.read G) (d.coord p)) ∈ V.N) →
        ∀ z > 0, gam (fastMap U n z G) = (d.sq fun p => a p ^ 2) + pertMetric A (n - 1) z G +
          ∑ r ∈ Finset.Icc n (2 * n), z ^ r • d.toTen ((R r).ext G (d.phase z))

end SurfaceEmbedding
