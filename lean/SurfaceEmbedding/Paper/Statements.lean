-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Main

@[expose] public section

/-!
# The main theorems

Theorem 1.1, Theorem 1.2 and Corollary 1.3 of the paper. The propositions `Theorem11`, `Theorem12` and
`Corollary13` say clause by clause what they state. Every hypothesis is a named result from the literature, with
its source at the definition. No main argument of the paper is assumed.
-/

namespace SurfaceEmbedding

open Paper
open scoped Manifold ContDiff

universe u

/-- **Theorem 1.1.** Every smooth Riemannian surface embeds smoothly and isometrically in `ℝ⁵`, and no
smaller dimension works for all of them. (1) On a closed surface every distance-nonincreasing map into `ℝᵐ`,
`m ≥ 5`, is a uniform limit of smooth isometric embeddings. (2) On an open surface every proper smooth
strictly short map into `ℝᵐ`, `m ≥ 5`, is approximated by proper smooth isometric embeddings within any
positive continuous function. -/
theorem theorem_1_1 (hInc : SmallIncrement.{u})
    (hCor : ExactCorrection.{u}) (hNormal : NormalCoordinates.{u})
    (hE : HyperbolicExistence) (hU : HyperbolicUniqueness) (hC : HyperbolicContinuation)
    (hMorse : MorseDensity.{u}) (hMassey : MasseyProjectivePlane.{0}) : Theorem11.{u} :=
  theorem11_of_named hInc hCor hNormal hE hU hC hMorse hMassey

/-- **Theorem 1.1, second sentence.** There is a connected closed surface with a smooth metric that has no
smooth isometric embedding in `ℝ⁴` or a smaller space. Only Massey's theorem on the projective plane is
used. -/
theorem theorem_1_1_optimal (hMassey : MasseyProjectivePlane.{0}) : LowerBound :=
  lowerBound hMassey

/-- **Theorem 1.2.** A smooth strictly short embedding of a connected surface in `ℝ⁴` is approximated by
smooth isometric embeddings if the surface is open, or if it is closed and the normal Euler number of the
embedding is zero, or if the curvature is negative somewhere. On closed surfaces they are isotopic to it. -/
theorem theorem_1_2 (hInc : SmallIncrement.{u})
    (hCor : ExactCorrection.{u}) (hNormal : NormalCoordinates.{u})
    (hE : HyperbolicExistence) (hU : HyperbolicUniqueness) (hC : HyperbolicContinuation) :
    Theorem12.{u} :=
  theorem12_of_named hInc hCor hNormal hE hU hC

/-- **Corollary 1.3.** Every connected open surface has a bounded smooth isometric embedding in `ℝ⁴` that
extends to an embedding of its one-point compactification, and a proper one if the metric is complete.
Every connected closed surface other than the projective plane has a smooth isometric embedding in `ℝ⁴`. If
the curvature is negative somewhere, this also holds for the projective plane, and there is an isometric
embedding in every isotopy class of smooth embeddings. -/
theorem corollary_1_3 (hInc : SmallIncrement.{u})
    (hCor : ExactCorrection.{u}) (hNormal : NormalCoordinates.{u})
    (hE : HyperbolicExistence) (hU : HyperbolicUniqueness) (hC : HyperbolicContinuation)
    (hMorse : MorseDensity.{u}) (hHopf : HopfRinow.{u}) (hLip : LipschitzSmoothing.{u})
    (hClass : NonnegativelyCurvedSurfaces.{u}) (hWhitney : WhitneyClosedSurfaces.{u}) : Corollary13.{u} :=
  corollary13_of_named hInc hCor hNormal hE hU hC hMorse hHopf hLip hClass hWhitney

/-- **The classical obstruction in dimension four**, from the abstract and Section 1 of the paper. A metric of
positive curvature on the projective plane has no smooth isometric embedding in `ℝ⁴`. -/
theorem projective_plane_positive_curvature (hMassey : MasseyProjectivePlane.{u}) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] (hM : Nonempty (M ≃ₜ RP2)) (g : Met M) (hK : ∀ p, 0 < gaussK g p) :
    ¬ ∃ f : M → E 4, IsoEmb g f :=
  not_isoEmb_of_positive_curvature hMassey hM hK

end SurfaceEmbedding
