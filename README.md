# Nash's Minimum Dimension to Embed Every Smooth Surface Without Stretching Equals 5

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/PRQHV.DYASZ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25548884  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25439183

## Abstract

We prove that five is the least Euclidean dimension in which every smooth Riemannian surface without boundary admits a smooth isometric embedding. In every dimension at least five, every distance-nonincreasing map of a closed Riemannian surface to Euclidean space is a uniform limit of smooth isometric embeddings. On an open surface, for every proper smooth strictly short map into Euclidean space of dimension at least five and every positive continuous error tolerance, we obtain a proper smooth isometric embedding whose pointwise error is smaller than that tolerance. In four dimensions, for every smooth strictly short embedding of a connected surface and every positive continuous error tolerance, we obtain a smooth isometric embedding within that pointwise tolerance when the surface is open, the normal Euler number is zero, or the Gaussian curvature is negative somewhere; on closed surfaces we preserve the smooth isotopy class. Every connected open surface admits a bounded smooth isometric embedding into four dimensions extending to a topological embedding of its one-point compactification, and if complete also admits a proper smooth isometric embedding there. Every smooth metric on every connected closed surface other than the real projective plane embeds smoothly and isometrically in four dimensions. On the real projective plane, negative curvature somewhere suffices, whereas positive curvature everywhere gives the classical obstruction forcing the sharp universal dimension five; the nonnegative case with curvature zeros remains unclassified. Our proof combines the exact metric corrections from the four-dimensional immersion theorem with a localization of the normal Euler obstruction in disks of negative curvature and an injectivity-preserving construction that keeps additional coordinates fixed.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/tree/v3/lean (5 compared theorems checked with lake comparator using nanoda 0.4.32; Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000186&version=1). All 3 main results (Theorems 1.1 and 1.2, Corollary 1.3) and the RP^2 positive-curvature obstruction (22 audited declarations in total) are proved using only Lean's three standard axioms (no main argument of this paper is assumed) from 12 named results of the literature passed as theorem inputs (not formalized in Lean, and not custom Lean axioms): SmallIncrement (OpenAI, 2026), ExactCorrection (Wu–Peng, 2026) (2026 preprints not checked in Lean), NormalCoordinates, HyperbolicExistence/Uniqueness/Continuation (Taylor), MorseDensity (Hirsch; Golubitsky–Guillemin, including distinct critical values), HopfRinow, LipschitzSmoothing (Azagra–Ferrera–López-Mesas–Rangel), NonnegativelyCurvedSurfaces (Gauss–Bonnet and surface classification), WhitneyClosedSurfaces, and MasseyProjectivePlane (Massey, 1969; the lower bound in Theorem 1.1 and the positive-curvature obstruction use only Massey's theorem). Supporting results (Lemmas 2.2–2.5, 3.2, Proposition 4.4 on open surfaces, and Section 3.1 normal Euler number) are formalized in narrower forms that suffice; independence of the signed count from the normal field is not formalized (not needed for the main theorems), and nonnegative curvature with zeros on RP^2 remains unclassified.

## Contents

- `paper/nash_smooth_surface_embedding_5d_v3.pdf`: the paper (v3, 17 pages).
- `paper/nash_smooth_surface_embedding_5d_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 05:16:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980881** (`2026-12-20 05:29:26 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/blob/main/timestamps/v2/SHA256SUMS.txt) (35 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:10:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980924** (`2026-12-20 12:34:03 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/blob/main/timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:36:03 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
