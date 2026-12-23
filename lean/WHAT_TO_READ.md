# What to read

This guide explains what the Lean files prove about *Nash's Minimum Dimension to Embed Every Smooth Surface Without Stretching Equals 5* and where to look.

## The short version

1. The main theorems are in `SurfaceEmbedding/Paper/Statements.lean`: `theorem_1_1`, `theorem_1_1_optimal`, `theorem_1_2`, `corollary_1_3` and `projective_plane_positive_curvature`.
2. Their hypotheses are named results from the literature, listed below. No main argument of the paper is assumed. Two short standard steps are part of named results, and some supporting statements are proved in a narrower form that suffices.
3. To trust the result you need to read `Paper/Statements.lean` and `Defs/All.lean`, which has all definitions and all named results that the statements use. Lean checks the rest.

## The named results

Each is a proposition in `Defs/All.lean`, with its source in the comment, and a hypothesis of the theorems that need it.

| Name | What it says | Source | Used for |
| --- | --- | --- | --- |
| `SmallIncrement` | A small positive tensor can be added to the metric of an immersion of a closed surface in $\mathbb{R}^4$ with nowhere-zero second fundamental form, up to a small error, in weighted norms | [OAI], Lemma 2.2 and Proposition 4.1 | 1.1, 1.2, 1.3 |
| `ExactCorrection` | An approximately isometric family of immersions of a closed surface in $\mathbb{R}^4$, with bounds on finitely many derivatives and a lower bound on the second fundamental form, can be corrected exactly, with a small change in $C^q$ | [WPplane], formula (2.3), in the setting of [OAI], Proposition 5.1 | 1.1, 1.2, 1.3 |
| `NormalCoordinates` | Geodesic normal coordinates with the Gauss lemma | do Carmo, *Riemannian Geometry*, Chapter 3 | 1.1, 1.2, 1.3 |
| `HyperbolicExistence`, `HyperbolicUniqueness`, `HyperbolicContinuation` | Symmetric hyperbolic systems on a torus: local solutions, uniqueness, continuation while the $C^1$ norm is bounded | Taylor, *Pseudodifferential Operators and Nonlinear PDE*, Section 5.1 | 1.1, 1.2, 1.3 |
| `MorseDensity` | Morse functions with distinct critical values are dense in the fine $C^1$ topology | Hirsch, *Differential Topology*, Chapter 6; Golubitsky and Guillemin, Chapter II | 1.1, 1.3 |
| `MasseyProjectivePlane` | The normal Euler number of an embedded projective plane in $\mathbb{R}^4$ is 2 or −2 | Massey, Pacific J. Math. 31 (1969) | the bound in 1.1, positive curvature |
| `HopfRinow` | Closed balls in a complete connected surface are compact | textbook | 1.3 |
| `LipschitzSmoothing` | A Lipschitz function is close to a smooth one with nearly the same constant | Azagra, Ferrera, López-Mesas and Rangel (2007), Theorem 1 | 1.3 |
| `NonnegativelyCurvedSurfaces` | A closed connected surface of nonnegative curvature is the sphere, the projective plane, the torus or the Klein bottle | Gauss–Bonnet and the classification of surfaces | 1.3 |
| `WhitneyClosedSurfaces` | Connected closed surfaces embed smoothly in $\mathbb{R}^4$ | Whitney | 1.3 |

[OAI] is OpenAI, *Smooth isometric immersions of closed surfaces into Euclidean four-space*, 23 September 2026. [WPplane] is P. Wu and Q. Peng, *A smooth isometric embedding of the complete hyperbolic plane in Euclidean four-space*, version 2.0.0, 6 December 2026. Both are preprints. The library does not check the results that it takes from them.

Two of these results contain a short standard step that the paper mentions in one sentence. `MorseDensity` includes that the critical values can be made distinct (Section 4.1). `NonnegativelyCurvedSurfaces` includes that a closed surface of negative Euler characteristic has a point of negative curvature, by Gauss–Bonnet (proof of Corollary 1.3).

## The definitions

| File | Content |
| --- | --- |
| `Defs/All.lean` | All definitions and named results that the main statements use, and the propositions `Theorem11`, `Theorem12` and `Corollary13`, which say clause by clause what the theorems state. `RegistryChallenge.lean` has the same text |
| `Defs/Disks.lean`, `Defs/Tensors.lean`, `Defs/Loops.lean` | Further notions for the proofs: coordinate disks, lists of disks in general position, velocity loops |
| `Paper/Steps.lean`, `Paper/Decomposition.lean`, `Paper/LocalNegative.lean`, `Paper/Heights.lean`, `Paper/EulerNumber.lean` | What the numbered lemmas and the statements of Section 3.1 say |
| `Paper/Core.lean`, `Paper/Realization.lean`, `Paper/Expansion.lean` | Statements between the lemmas, all proved, some of them from named results |

Metrics are Mathlib's smooth Riemannian metrics. The Gaussian curvature is computed from Christoffel symbols in a chart, and `curvatureInvariance` in `Proofs/ChartTransfer.lean` proves that the chart does not matter. The normal Euler number is the signed number of zeros of a normal field with nondegenerate zeros. For an immersion of a closed surface all such fields give the same number. This is classical, and the library does not prove it. For closed connected surfaces it proves that some such field has an even count (`Proofs/EulerEven.lean`, with `Proofs/NormalFields.lean`), and that a count of the first immersion of a smooth family of immersions is also a count of the last one (`Proofs/EulerInvariant.lean`). This suffices: Theorem 1.2 asks for a field with count zero, and Massey's theorem speaks about every field.

## The numbered lemmas

`Paper/Lemmas.lean` has every numbered lemma and proposition of the paper under its number. `CLAIM_MAP.tsv` lists them with notes on scope.

| Paper | Files in `Proofs/` |
| --- | --- |
| Lemma 2.2, one primitive addition | `LoopConstruction`, `Expansion`, `CrossingControl`, `ObliqueInjectivity`, `RealizationCq`, `PrimitiveStep` |
| Lemma 2.3, prepared lists | `PreparedList` |
| Lemma 2.4, decomposition of a metric error | `Decomposition`, `DecompositionRel`, `GenericPosition` |
| Lemma 2.5, boundary jets | `Jets` |
| Proposition 2.1 | `ClosedAssembly`, `ClosedExtension`, `OpenStep`, `OpenLimit` |
| Lemma 3.2, prescribed second form | `CodazziSystem`, `LocalNegative` |
| Proposition 3.1 | `LinearPatch`, `Compression`, `AngularTests`, `AnnulusDisks`, `LocalCore`, `CentreNormalDirect`, `CoreJoin`, `CoreAssembly` |
| Lemma 4.1, lift of a Morse function | `HeightLift` |
| Proposition 4.2 | `ShortStart` |
| Lemma 4.3 | `ResidualCurvature` |
| Proposition 4.4 | `ShortSmoothing`, `GenericClosed`, `ClosedStarting`, `GenericOpen` |
| Main theorems | `MeanCurvature`, `ProjectivePlane`, `LowerBound`, `FourAssembly`, `OpenAssembly`, `UniversalAssembly`, `ClosedModels`, `Main` |

## How the main proof goes

1. **Extra coordinates.** For a target of dimension $m \ge 5$ the map is split as $(F, u)$ with $F$ in $\mathbb{R}^4$. If $u$ is kept fixed, $(F, u)$ is isometric for $g$ exactly when $F$ is isometric for $h = g - du \cdot du$. So the metric is corrected in the first four coordinates only.
2. **Residual curvature.** On each component of a closed surface a small bump in one coordinate of $u$ makes the curvature of $h$ negative somewhere (Lemma 4.3 and Proposition 4.4).
3. **Normal fields.** The correction needs a unit normal field on the disks where the metric is changed. An immersion of an open surface has a global unit normal field, and so has an immersion of a connected closed surface with normal Euler number zero. On any other connected closed surface with a region of negative curvature, a normal field is used whose zeros are finitely many points of that region, of index 2 or −2, and near these points the metric is already exact (Lemma 3.2 and Proposition 3.1).
4. **Metric corrections.** The missing part of the metric is a sum of terms $a^2\,dx^2$ on disks. They are added one after the other (Lemmas 2.2 to 2.5 and Proposition 2.1), on open surfaces along an exhaustion.
5. **Injectivity.** Each step moves $F$ very little and keeps $u$. The map $F$ alone may have double points, but $(F, u)$ is an embedding before each step. A projection along suitable planes separates nearby points, and the small displacement separates the others. So $(F, u)$ stays an embedding.

Theorem 1.2 is the case without $u$. Corollary 1.3 starts from short embeddings: explicit ones, ones built from a Morse function, or any given embedding made small by scaling.

## Where the Lean proof differs from the paper

1. **Lemma 2.2.** The velocity loops are given by an explicit formula. The paper takes them from [OAI], where an average is inverted, densities are adjusted and two frames are interpolated. The normal field after the step is found with a partition of unity, since the admissible normals at each point form a convex set. The paper joins two normal fields across a thin collar.
2. **Convergence of every order.** For open surfaces the paper needs convergence in $C^q$ outside the disk for every $q$. This is derived here from the two results on increments and corrections (`RealizationCq`). The finite expansion of the metric of an oscillating map, Lemma 7.2 of [OAI], is proved (`Expansion`).
3. **Lemma 2.4 and Lemma 2.5.** The decomposition uses an ordinary partition of unity, where the paper uses a partition by squares, and the numbers of cycles are fixed before the disks are moved into general position. The boundary jets are prepared by adding large multiples of simple functions along the normal in thin regions. The paper prescribes the second derivatives there. A dimension count replaces jet transversality.
4. **Proposition 2.1 on open surfaces.** The induction carries a corrected starting metric, so the collars where errors occur need not avoid each other, as they do in the paper.
5. **Lemma 3.2.** The hyperbolic system is solved without truncation, and the frame and the position are found together along rays from the centre.
6. **Normal fields (Sections 3.1 and 5).** The paper uses triangulations. Here the zeros of a normal field are moved and cancelled inside small disks. The even count of zeros is found by counting the solutions of $F(p) - F(q) = t w$ modulo 2, not with Stiefel–Whitney classes.
7. **Lemma 4.1.** The lift is built level by level with explicit models at the critical points. The paper uses product coordinates from flows.

None of these changes a statement of the main theorems.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
