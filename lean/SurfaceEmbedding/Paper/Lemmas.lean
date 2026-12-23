-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Main

@[expose] public section

/-!
# The numbered lemmas and propositions

Each statement of the paper under its printed number. What it says is written out in `Paper/Steps.lean`,
`Paper/Decomposition.lean`, `Paper/Core.lean`, `Paper/LocalNegative.lean`, `Paper/EulerNumber.lean` and
`Paper/Heights.lean`. A hypothesis is always a named result from the literature, stated in `Defs/All.lean`.
-/

namespace SurfaceEmbedding

open Paper

universe u

/-- Lemma 2.2, one primitive addition. -/
theorem lemma_2_2 (hInc : SmallIncrement.{u}) (hCor : ExactCorrection.{u}) : Lemma22.{u} := by
  intro M _ _ _ _ _ _ F n N d P a q U hF hnz hP hdis hn hpos hbd hhess ha hapos hazero hq hU hdU
  exact lemma22At hq (realizationAt hInc periodicExpansion hCor hq) M F n N d P a U
    { imm := hF, nonzero := hnz, finite := hP, disjoint := hdis, normal := hn, position := hpos,
      boundary := hbd, hess_pos := hhess, smooth := ha, pos := hapos, zero := hazero } hU hdU

/-- Lemma 2.3, a finite prepared list. -/
theorem lemma_2_3 (hInc : SmallIncrement.{u}) (hCor : ExactCorrection.{u}) : Lemma23.{u} :=
  lemma23 (lemma22At le_rfl (realizationAt hInc periodicExpansion hCor le_rfl))

/-- Lemma 2.4, the decomposition of a metric error. -/
theorem lemma_2_4 : Lemma24.{u} := lemma24

/-- Lemma 2.4 on a closed surface, after a given finite list of disks that satisfies `Position` and
`FieldsFinite`. -/
theorem lemma_2_4_relative : Lemma24Rel.{u} := lemma24Rel

/-- Lemma 2.5, the preparation of the boundary jets. -/
theorem lemma_2_5 : Lemma25.{u} := lemma25

/-- Proposition 2.1, isometric immersions close to a short one that has a unit normal field, with an embedded
lift. -/
theorem proposition_2_1 (hInc : SmallIncrement.{u}) (hCor : ExactCorrection.{u}) : Proposition21.{u} :=
  proposition21_of_named hInc hCor

/-- Lemma 3.2, a disk with negative curvature and the second fundamental form `κ (v₀² - v₁², ± 2 v₀ v₁)` at its
centre. -/
theorem lemma_3_2 (hE : HyperbolicExistence) (hU : HyperbolicUniqueness)
    (hC : HyperbolicContinuation) : Lemma32 :=
  lemma32 hE hU hC

/-- Proposition 3.1, closed connected surfaces with negative curvature somewhere. -/
theorem proposition_3_1 (hInc : SmallIncrement.{u}) (hCor : ExactCorrection.{u})
    (hNormal : NormalCoordinates.{u}) (hE : HyperbolicExistence) (hU : HyperbolicUniqueness)
    (hC : HyperbolicContinuation) : Proposition31.{u} :=
  proposition31_of_named hInc hCor hNormal hE hU hC

/-- Section 3.1: an immersed closed connected surface in `ℝ⁴` has a normal field with an even signed number of
zeros. -/
theorem section_3_1_parity : NormalEulerEven.{u} := normalEulerEven

/-- Section 3.1: a signed number of zeros of a normal field is kept along a smooth family of immersions of a
closed connected surface. -/
theorem section_3_1_invariance : NormalEulerInvariant.{u} := normalEulerInvariant

/-- Section 3.1: an immersion of a closed connected surface with normal Euler number zero has a unit normal
field. -/
theorem section_3_1_normal : NormalOfEulerZero.{u} := normalOfEulerZero

/-- Section 5: an immersion of an open surface in `ℝ⁴` has a unit normal field. -/
theorem section_5_open_normal : NormalOfOpen.{u} := normalOfOpen

/-- Lemma 4.1, the lift of a proper Morse function that is bounded below and has distinct critical values to an
embedding in `ℝ⁴`. -/
theorem lemma_4_1 : Lemma41.{u} := lemma41

/-- Proposition 4.2, bounded short embeddings of connected open surfaces, and proper ones if the metric is
complete. -/
theorem proposition_4_2 (hMorse : MorseDensity.{u}) (hHopf : HopfRinow.{u})
    (hLip : LipschitzSmoothing.{u}) : Proposition42.{u} :=
  proposition42 lemma41 hMorse hHopf hLip

/-- Lemma 4.3, the curvature of the residual metric. -/
theorem lemma_4_3 : Lemma43 := lemma43

/-- Proposition 4.4 for closed surfaces. -/
theorem proposition_4_4_closed : Proposition44Closed.{u} := proposition44Closed

/-- Proposition 4.4 for open surfaces, with closeness of the maps in the fine `C⁰` topology. -/
theorem proposition_4_4_open : Proposition44Open.{u} := proposition44Open

end SurfaceEmbedding
