-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All
public import SurfaceEmbedding.Paper.Steps

@[expose] public section

/-!
# Lemma 4.1, the height lift
-/

namespace SurfaceEmbedding.Paper

open Set Topology Manifold
open scoped Manifold ContDiff

universe u

/-- The map `(h, X)` into `ℝ × ℝ³ = ℝ⁴`. -/
noncomputable def withHeight {M : Type*} (h : M → ℝ) (X : M → E 3) (p : M) : E 4 :=
  WithLp.toLp 2 (Fin.cons (h p) (X p : Fin 3 → ℝ))

/-- Lemma 4.1. A proper Morse function that is bounded below and has distinct critical values is the
first coordinate of a proper smooth embedding in `ℝ⁴`. -/
def Lemma41 : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] (h : M → ℝ), IsMorse h → IsProperMap h → BddBelow (range h) →
    DistinctCriticalValues h → ∃ X : M → E 3, Smooth X ∧ SmEmb (withHeight h X) ∧
      IsProperMap (withHeight h X)

end SurfaceEmbedding.Paper
