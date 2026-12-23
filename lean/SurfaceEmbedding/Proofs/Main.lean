-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.UniversalAssembly
public import SurfaceEmbedding.Proofs.OpenLimit
public import SurfaceEmbedding.Proofs.PrimitiveStep
public import SurfaceEmbedding.Proofs.PreparedList
public import SurfaceEmbedding.Proofs.Decomposition
public import SurfaceEmbedding.Proofs.Jets
public import SurfaceEmbedding.Proofs.ClosedStarting
public import SurfaceEmbedding.Proofs.ClosedModels
public import SurfaceEmbedding.Proofs.GenericOpen
public import SurfaceEmbedding.Proofs.ShortStart
public import SurfaceEmbedding.Proofs.CoreAssembly
public import SurfaceEmbedding.Proofs.MonotoneModification
public import SurfaceEmbedding.Proofs.FixedInverse
public import SurfaceEmbedding.Proofs.ChartTransfer
public import SurfaceEmbedding.Proofs.LinearPatch
public import SurfaceEmbedding.Proofs.Compression
public import SurfaceEmbedding.Proofs.AngularTests
public import SurfaceEmbedding.Proofs.GenericPosition
public import SurfaceEmbedding.Proofs.AnnulusDisks
public import SurfaceEmbedding.Proofs.LocalCore
public import SurfaceEmbedding.Proofs.CentreNormalDirect
public import SurfaceEmbedding.Proofs.DecompositionRel
public import SurfaceEmbedding.Proofs.CoreJoin
public import SurfaceEmbedding.Proofs.EulerInvariant
public import SurfaceEmbedding.Proofs.NormalFields
public import SurfaceEmbedding.Proofs.LocalNegative
public import SurfaceEmbedding.Proofs.RealizationCq
public import SurfaceEmbedding.Proofs.Expansion
public import SurfaceEmbedding.Proofs.HeightLift
public import SurfaceEmbedding.Proofs.EulerEven

@[expose] public section

/-!
# The three main theorems

The hypotheses are named results from the literature. No main argument of the paper is
assumed.
-/

namespace SurfaceEmbedding

open Paper
open scoped Manifold ContDiff

universe u

/-- Proposition 2.1 from the two results on small increments and exact corrections. -/
theorem proposition21_of_named (hInc : SmallIncrement.{u}) (hCor : ExactCorrection.{u}) : Proposition21.{u} :=
  proposition21 (fun _ hq => lemma22At hq (realizationAt hInc periodicExpansion hCor hq)) lemma24 lemma25

/-- The change of the map near one centre, from Lemma 3.2 and normal coordinates. -/
theorem localCore_of_lemma32 (h32 : Lemma32) (hnc : NormalCoordinates.{u}) : LocalCore.{u} :=
  localCore hnc curvatureInvariance secondFormTransfer monotoneModification
    (linearPatch monotoneModification) h32 compression angularTests (annulusDisks genericPosition)

/-- Proposition 3.1 from the same two results, normal coordinates and Taylor's theorems on
hyperbolic systems. -/
theorem proposition31_of_named (hInc : SmallIncrement.{u})
    (hCor : ExactCorrection.{u}) (hnc : NormalCoordinates.{u})
    (hE : HyperbolicExistence) (hU : HyperbolicUniqueness) (hC : HyperbolicContinuation) :
    Proposition31.{u} :=
  proposition31 curvatureInvariance (localCore_of_lemma32 (lemma32 hE hU hC) hnc) centreNormalDirect
    (coreJoin (lemma23 (lemma22At le_rfl (realizationAt hInc periodicExpansion hCor le_rfl))) lemma24Rel lemma25 fixedInverse) normalEulerEven
    normalEulerInvariant

/-- Theorem 1.1, first sentence with parts (1) and (2). -/
theorem theorem11_embedding (hInc : SmallIncrement.{u}) (hCor : ExactCorrection.{u}) (hnc : NormalCoordinates.{u}) (hE : HyperbolicExistence)
    (hU : HyperbolicUniqueness) (hC : HyperbolicContinuation) (hMorse : MorseDensity.{u})
    (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] : UniversalExistence M ∧ ClosedApproximation M ∧ OpenApproximation M :=
  have h21 := proposition21_of_named hInc hCor
  have h31 := proposition31_of_named hInc hCor hnc hE hU hC
  have h12 := theorem12 h21 h31 normalOfEulerZero normalOfOpen
  ⟨universalExistence (fun M _ _ _ _ _ => closedApproximation h31 proposition44Closed M) h12
      (proposition42Bounded lemma41 hMorse) M,
    closedApproximation h31 proposition44Closed M,
    openApproximation h21 proposition44Open normalOfOpen M⟩

/-- Theorem 1.1. The second sentence (no smaller dimension works) needs only the theorem of Massey. -/
theorem theorem11_of_named (hInc : SmallIncrement.{u}) (hCor : ExactCorrection.{u}) (hnc : NormalCoordinates.{u}) (hE : HyperbolicExistence)
    (hU : HyperbolicUniqueness) (hC : HyperbolicContinuation) (hMorse : MorseDensity.{u})
    (hMassey : MasseyProjectivePlane.{0}) : Theorem11.{u} :=
  ⟨fun M _ _ _ _ _ => theorem11_embedding hInc hCor hnc hE hU hC hMorse M, lowerBound hMassey⟩

/-- Theorem 1.2. -/
theorem theorem12_of_named (hInc : SmallIncrement.{u}) (hCor : ExactCorrection.{u})
    (hnc : NormalCoordinates.{u}) (hE : HyperbolicExistence) (hU : HyperbolicUniqueness)
    (hC : HyperbolicContinuation) : Theorem12.{u} :=
  theorem12 (proposition21_of_named hInc hCor)
    (proposition31_of_named hInc hCor hnc hE hU hC) normalOfEulerZero normalOfOpen

/-- Corollary 1.3. -/
theorem corollary13_of_named (hInc : SmallIncrement.{u}) (hCor : ExactCorrection.{u}) (hnc : NormalCoordinates.{u}) (hE : HyperbolicExistence)
    (hU : HyperbolicUniqueness) (hC : HyperbolicContinuation) (hMorse : MorseDensity.{u})
    (hHopf : HopfRinow.{u}) (hLip : LipschitzSmoothing.{u}) (hClass : NonnegativelyCurvedSurfaces.{u})
    (hWhitney : WhitneyClosedSurfaces.{u}) : Corollary13.{u} :=
  corollary13 (theorem12_of_named hInc hCor hnc hE hU hC) (proposition21_of_named hInc hCor)
    (proposition42 lemma41 hMorse hHopf hLip) (closedStart hClass hWhitney)

end SurfaceEmbedding
