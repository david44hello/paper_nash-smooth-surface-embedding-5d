# What to Read: Guide to the Lean 4 Formalization

This guide explains the structure, proved claims, explicit external hypotheses, prior-work attribution, and independent verification of the Lean 4 formalization for *Nash's Minimum Dimension to Embed Every Smooth Surface Without Stretching Equals 5*. For detailed assumption notes and frozen-source clarifications, see [AUDIT_NOTES.md](AUDIT_NOTES.md).

## Overview and attribution

The paper proves that five is the sharp global Euclidean dimension for smooth isometric embeddings of smooth Riemannian surfaces without boundary, together with fine $C^0$ approximation theorems in dimensions $m \ge 5$ and $m = 4$ (starting from smooth strictly short embeddings of connected surfaces in $\mathbb{R}^4$) and sharp topological corollaries for open and closed surfaces.

The construction builds on and explicitly distinguishes three principal lines of prior work from this paper's own assembly:
- **OpenAI (manuscript 333, 2026):** exact primitive metric addition proving smooth isometric *immersions* of closed surfaces into $\mathbb{R}^4$ (allowing self-intersections).
- **K. Kitamura (2026):** local projection injectivity yielding smooth isometric embeddings of closed orientable surfaces in $\mathbb{R}^4$.
- **P. Wu and Q. Peng (2026):** exterior $C^q$ estimates, signed-error cutoff absorption on the hyperbolic plane and punctured/Hadamard surfaces, and the explicit figure-eight Klein bottle lift in $\mathbb{R}^4$ with nowhere-zero fourth-coordinate normal projection.
- **This paper's assembly:** preserves lift embeddedness while keeping fixed extra coordinates $u : M \to \mathbb{R}^k$, handles arbitrary connected open surfaces and nonzero normal Euler classes (localizing the Euler obstruction into disks of negative curvature via a local symmetric hyperbolic PDE construction and angular winding $2\epsilon$), uses one fixed extra coordinate to create negative residual curvature on closed components, and establishes the sharp global dimension five across all smooth surfaces without boundary (including mixed compact and noncompact components).

Additional classical inputs are cited explicitly: Hirsch (differential topology and jet transversality), Golubitsky–Guillemin (multijet transversality), Milnor (Morse theory), Azagra–Ferrera–López-Mesas–Rangel (smooth Lipschitz approximation), Taylor (symmetric hyperbolic PDE), Gromov–Rokhlin and Massey (the $e(\nu) = \pm 2$ normal Euler obstruction for smooth embeddings of $\mathbb{R}P^2$ into $\mathbb{R}^4$), Gauss–Bonnet, Whitney embedding, and the classification of closed surfaces.

Throughout the formalization, smooth *immersions* (`IsImmersion`) and smooth *embeddings* (`IsSmoothEmbedding := IsImmersion ∧ Topology.IsEmbedding`) are kept strictly distinct.

## File layout

- `SurfaceEmbed5D/Defs/Geometry.lean` — Concrete Euclidean vectors, distances, coordinate lifts, crossing form $Q(v,w)$, $2 \times 2$ Codazzi hyperbolic matrix and diagonalizing coordinates, prescribed local second form and angular normal lift, local residual metric $h = g - du^{\mathsf{T}} du$ and $Q^{-1} = I_k - du\,g^{-1}du^{\mathsf{T}}$, $\mathbb{R}^4$ Gauss curvature expression, and the explicit Wu–Peng Klein bottle map.
- `SurfaceEmbed5D/Defs/SurfaceModel.lean` — Smooth Riemannian surface interface `SurfaceTheory`, connecting compactness (`CompactSpace`), Hausdorffness (`T2Space`), topological embeddings (`Topology.IsEmbedding`), proper maps (`IsProperMap`), and one-point compactifications (`OnePoint`) directly to Mathlib.
- `SurfaceEmbed5D/Defs/Inputs.lean` — Six explicitly named external and manifold-analysis hypothesis structures (`AssemblyInputs`, `NegativeCurvInputs`, `OpenNormalInputs`, `ShortStartInputs`, `ClassicalSurfaceInputs`, `HighDimInputs`) bundled as `PaperInputs`. Zero custom axioms appear anywhere in the repository.
- `SurfaceEmbed5D/Paper/Statements.lean` — All 34 mapped declarations (delegating via private imports to `Proofs/`).
- `SurfaceEmbed5D/Proofs/` — Complete proofs of all 17 paper deductions (`MainTheorems.lean`) and all 17 unconditional concrete Mathlib proofs (`ResidualCurvature.lean`, `CodazziWinding.lean`, `GaussObstruction.lean`, `KleinBottle.lean`, `ErrorAbsorption.lean`, `LimitEmbedding.lean`, `GraphDegree.lean`, `ShortStartAnalysis.lean`, `DisjointBalls.lean`, `VecMetricHelpers.lean`, `ModelWitness.lean`).
- `CLAIM_MAP.tsv`, `AUDIT.md`, `AUDIT_NOTES.md`, `PrintAxioms.lean` — Machine-checked claim map, 34-target axiom audit, detailed scope notes, and 11-headline `#print axioms` quick check.
- `../comparator/` — Independent `Challenge.lean` specification and `comparator.json` checking all 34 declarations against Lean's three standard kernel axioms.

## What Lean proves

### 1. All headline results and paper deductions (17 declarations, `PROVED GIVEN` explicit named inputs)

All 17 surface-level declarations use only Lean's three standard kernel axioms together with the explicit named hypothesis bundles in `Defs/Inputs.lean` (no Section 1 result is assumed; see [AUDIT_NOTES.md](AUDIT_NOTES.md) for the exact scope of each input bundle):

- **Theorem 1.1 (all four parts):**
  - `theorem_1_1_existence_R5`: existence of a smooth isometric embedding in $\mathbb{R}^5$ for every smooth Riemannian surface without boundary (including arbitrary countable mixed compact/noncompact components).
  - `theorem_1_1_lower_bound`: no dimension $m \le 4$ suffices for all connected closed surfaces (round $\mathbb{R}P^2$ obstruction via Gauss equation + Massey; leaves nonnegative curvature with curvature zeros on $\mathbb{R}P^2$ unclassified).
  - `theorem_1_1_part1_closed_approx`: uniform approximation of any distance-nonincreasing map from a closed surface into $\mathbb{R}^{4 + k}$ ($k \ge 1$) by smooth isometric embeddings.
  - `theorem_1_1_part2_open_approx`: fine $C^0$ approximation of any proper smooth strictly short map from an open surface into $\mathbb{R}^{4 + k}$ ($k \ge 1$) by proper smooth isometric embeddings (properness deduced unconditionally via `proper_of_uniform_close_concrete`).
- **Theorem 1.2 (all three parts, starting from a smooth strictly short embedding $f_0 : M \to \mathbb{R}^4$ of a connected surface):**
  - `theorem_1_2_part1_open`: fine $C^0$ approximation in $\mathbb{R}^4$ when $M$ is open.
  - `theorem_1_2_part2_euler_zero`: fine $C^0$ approximation and smooth isotopy to $f_0$ in $\mathbb{R}^4$ when $M$ is closed and $e(f_0) = 0$.
  - `theorem_1_2_part3_neg_curv`: fine $C^0$ approximation in $\mathbb{R}^4$ (smoothly isotopic to $f_0$ when closed) when $K_g(p) < 0$ at some $p \in M$.
- **Corollary 1.3 (all four parts):**
  - `corollary_1_3_open_bounded_onepoint`: bounded smooth isometric embedding of any connected open surface into $\mathbb{R}^4$ extending to a topological embedding of its one-point compactification (deduced directly from `ShortStartInputs.bounded_short_start`'s $(h, b, aX)$ data using the $b(h)/2$ margin, Theorem 1.2(1), compactness of `OnePoint M`, and unconditional one-point extension).
  - `corollary_1_3_open_complete_proper`: proper smooth isometric embedding of any complete connected open surface into $\mathbb{R}^4$ (deduced directly from `ShortStartInputs.proper_short_start`, Theorem 1.2(1), and unconditional properness stability).
  - `corollary_1_3_closed_non_RP2`: smooth isometric embedding in $\mathbb{R}^4$ of every connected closed surface other than $\mathbb{R}P^2$.
  - `corollary_1_3_neg_curv_every_isotopy`: on any connected closed surface with $K_g(p) < 0$ somewhere (including $\mathbb{R}P^2$), existence in every smooth isotopy class of embeddings in $\mathbb{R}^4$.
- **Supporting deductions:** `lemma_2_3_prepared` (induction on disk count $n$ given `AssemblyInputs.primitive_step` and `prepared_zero`), `prop_2_1_assembly_closed` (compact positive minimum + Lemma 2.3), `prop_2_1_assembly_open` (iterative exhaustion + dyadic fine-$C^0$ tolerance bound $< \eta$ given `open_prepare`, `open_step`, `open_limit`), `prop_3_1_negative` ($e = 0$ vs. $e \ne 0$ split), `prop_4_2_shortstart` (bounded one-point clause deduced from `(h, b, aX)`; complete-case proper starting embedding supplied directly), and `prop_4_4_generic` (derives strict residual shortness $\gamma(F) < g - du \cdot du$ from the supplied generic approximants on connected closed surfaces and open surfaces in the fine-$C^0$ `FineClose` sense).

### 2. Unconditional concrete mathematical core (17 declarations, `PROVED` from Mathlib and Lean's three standard axioms alone)

- **Lemma 4.3 matrix/graph algebra & Proposition 4.4 quadratic bump (`Proofs/ResidualCurvature.lean`):** local-coordinate positive definiteness of $Q^{-1} = I_k - du\,g^{-1}du^{\mathsf{T}}$ and $Q$ with $Q_{ii} > 0$ (`lemma_4_3_Q_posDef`); pseudo-Riemannian graph tangent metric, normal orthogonality, normal inner product $-Q^{-1}$, normal projection $N(QU)$, and the algebraic curvature-shift identity (`lemma_4_3_residual_curvature_identity`, distinct from the manifold Gauss equation); and the quadratic $t$-bump forcing $K_h \det h < 0$ for large $t$ (`prop_4_4_quadratic_neg_curv`).
- **Lemma 3.2 & Section 3.3 (`Proofs/CodazziWinding.lean`):** fourth-coordinate $w = \epsilon \kappa x y$ Hessian determinant $-\kappa^2$ and $K_b = -\kappa^2 < 0$ (`lemma_3_2_fourth_coord_curvature`); distinct real Codazzi characteristic speeds $(P \mp \sqrt{D})/L$, exact left eigenvectors, and global invertibility of the diagonalizing map (`lemma_3_2_codazzi_diagonalization`); and $B_I(T(\theta), T(\theta)) = -\kappa(\cos 2\theta, \epsilon \sin 2\theta)$ with constant norm $\kappa$, continuous angle lift $\pi + 2\epsilon\theta$ of winding number $2\epsilon$, and $Q(T,T) = \kappa^2$ (`lemma_3_2_local_winding_and_Q`).
- **Gauss obstruction & crossing form (`Proofs/GaussObstruction.lean`):** exact $\mathbb{R}^4$ Gauss identity $K = |\tfrac{1}{2}(B_{11}+B_{22})|^2 - |\tfrac{1}{2}(B_{11}-B_{22})|^2 - |B_{12}|^2$ implying $K > 0 \implies H \ne 0$ (`gauss_equation_pos_curv_mean_ne_zero`); and prescribed-jet crossing form $Q(v,w) = \gamma(v,v)\gamma(w,w) > 0$ (`lemma_2_5_crossing_Q_pos`).
- **Explicit Klein bottle formulas (`Proofs/KleinBottle.lean`):** $3 + a > 1$ everywhere and exact quotient deck-relation well-definedness and injectivity (`klein_bottle_well_defined_and_injective`); verified `HasDerivAt` for scalar `kleinA`, `kleinB`, nonvanishing cross product of `kleinMap3_u/v`, and linear independence of $e_4$ from `kleinMap_u/v` (`klein_bottle_immersion_and_normal`).
- **Exhaustion cancellation & limit embedding (`Proofs/ErrorAbsorption.lean`, `Proofs/LimitEmbedding.lean`):** inductive telescoping and exact signed-error cancellation (2.4)–(2.5) (`prop_2_1_signed_error_absorption`); and metric-space limit embedding with monotone exhaustion, uniform geometric tail $\le 2 \cdot 2^{-(a+3)}$, $\Delta_r/2$ separation, and topological embedding (`prop_2_1_limit_embedding`).
- **Graph degree transfer (`Proofs/GraphDegree.lean`):** finite spanning-tree transfer concentrating total degree at the root (`graph_degree_transfer_finite`), and infinite locally finite exhaustion clearing every vertex degree to zero by vertex-finite edge transfers (`graph_degree_clearing_open`).
- **Properness, one-point compactification, and disjoint open-ball gluing (`Proofs/ShortStartAnalysis.lean`, `Proofs/DisjointBalls.lean`):** properness stability under uniform error $< 1$, one-point compactification extension of continuous injections avoiding $0$ and tending to $0$ along `cocompact` (deducing Hausdorffness from the injection), and the $|f - (b \circ h, aX)| < b(h)/2$ bound (`short_start_proper_and_onepoint`); and global topological embedding from open-partition embeddings into pairwise disjoint open balls in $\mathbb{R}^5$ (`disjoint_open_balls_embedding`).
- **Interface consistency (`Proofs/ModelWitness.lean`):** concrete finite-carrier model witnessing joint consistency of `SurfaceTheory` and `PaperInputs` (`surface_theory_nonvacuous`).

## Verification summary

All code and comparator verification ran on Lean `v4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) with pinned Mathlib `56a005855e`. Every `.lean` source file and every `comparator/` file is byte-identical between the verified code commit and this release.

- **Clean build and audit:** `./scripts/check.sh` on a fresh checkout passed in `25.27s` (peak RSS `3.09 GB`; slowest single module `KleinBottle.lean` `1.77 GB`, well below 5 GB) with empty `git status`, `34/34` standard-only `#print axioms` reports (`propext`, `Classical.choice`, `Quot.sound`), and passing `PrintAxioms.lean` (`11` headline checks).
- **Native module replay (17 library modules: empty root `SurfaceEmbed5D` + 16 leaf modules):**
  - Native `leanchecker` (`sha256: 12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6`): **16/16 leaf modules passed** (peak RSS `2.69 GB`).
  - Separate native `leanchecker-paranoid` (`sha256: ca74d1e9a856149ed05acb600d8931a574dd9f465745beeaf93e3de7b7cbe274`): **16/16 leaf modules passed** (peak RSS `2.58 GB`).
- **Declaration inventory and all-module export (seven checker runs):**
  - Split-file `.olean` + `.olean.server` + `.olean.private` inventory enumerated `487` safe entries representing `483` distinct names across all `17` modules (`vecInner.eq_1` and `vecNormSq.eq_1` appear three times each; `0` missing; `2` `unsafe`/`partial` compiler helpers `_unsafe_rec` in `Proofs/GraphDegree.lean` are excluded by both native replay and export, and safe declarations cannot depend on them).
  - All-module export (`34,912` declaration records, `487/487` safe entries / `483/483` distinct names present, `missing=0`, SHA-256 `e1052b334fbbdc69ab1a30b3e82b5fe1b3e1fc15445b57bc91a46939a53d7a4c`) passed all seven checker runs:
    1. `leanchecker --from-export` (`12c38901`) — accepted
    2. `leanchecker-paranoid --from-export` (`ca74d1e9`) — accepted
    3. `lean4lean --import` (`baaec030`) — `34,909` declarations checked
    4. bundled `nanoda_bin` (`cbf13950`) — `36,626` declarations checked (reported an axiom-printing error with zero typechecking errors)
    5. standalone `nanoda 0.4.32` (`9b5b5be4`) — `36,626` declarations checked (reported an axiom-printing error with zero typechecking errors)
    6. `con-leche` (`23a32522`) — `34,912` declarations accepted (`--verified`)
    7. `con-ron` (`60f4ca9f`) — `34,912` declarations accepted (`--verified`)
- **Lake Comparator (all 34 targeted declarations across 2, 7, and 2 checker invocations, distinct from the `34,912`-record all-module export):**
  - Standard `lake comparator` (`2` invocations: bundled `nanoda_bin` + Lean default kernel): **passed** (`Your solution is okay!`).
  - `lake comparator --paranoid` (`7` invocations: bundled `nanoda_bin` twice, `leanchecker-paranoid --silent --from-export`, `lean4lean` [`29,322` records], `con-leche` and `con-ron` [`29,325` records each], and Lean default kernel): **passed** (`Your solution is okay!`).
  - Standalone `nanoda 0.4.32` (`2` invocations: `9b5b5be4`, configured via `external_kernels.nanoda` with `enable_nanoda: false`, + Lean default kernel): **passed** (`Your solution is okay!`).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
