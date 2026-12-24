# Every Surface Except the Projective Plane Embeds Smoothly in Four Dimensions Without Stretching or Shrinking

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/PRQHV.DYASZ  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25607909  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25439183  
**Hexagon Math:** https://hexagonmath.org/2612.06404

## Abstract

Can every smooth Riemannian surface be embedded smoothly and isometrically in Euclidean four-space? We prove that the answer is yes for every connected surface, compact or not, other than the projective plane, and that four is the least such dimension. It is yes for the projective plane as well if the curvature is negative somewhere. By a theorem of Gromov and Rokhlin it is no if the curvature is positive everywhere. Together with a recent theorem of OpenAI on closed surfaces, this also answers a question of Gromov from 2000: every smooth Riemannian surface has a smooth isometric immersion in four-space. In dimension five and higher every Riemannian surface embeds, and every distance-nonincreasing map of a closed surface is a uniform limit of such embeddings. We start from an embedding that shortens all paths, and we add the missing length in steps that create no self-intersection. The steps need a unit normal field. Where the topology forbids one, we leave it undefined at finitely many points of negative curvature.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/tree/main/lean (5 compared theorems checked with lake comparator using nanoda 0.4.32). Theorems 1.1 and 1.2, Corollary 1.3 and the RP^2 positive-curvature obstruction (22 audited declarations in total) are proved using only Lean's three standard axioms (no main argument in their proofs is assumed) from 12 named results of the literature passed as theorem inputs (not formalized in Lean, and not custom Lean axioms): SmallIncrement (OpenAI, 2026), ExactCorrection (Wu–Peng, 2026) (2026 preprints not checked in Lean), NormalCoordinates, HyperbolicExistence/Uniqueness/Continuation (Taylor), MorseDensity (Hirsch; Golubitsky–Guillemin, including distinct critical values), HopfRinow, LipschitzSmoothing (Azagra–Ferrera–López-Mesas–Rangel), NonnegativelyCurvedSurfaces (Gauss–Bonnet and surface classification), WhitneyClosedSurfaces, and MasseyProjectivePlane (Massey, 1969; the lower bound in Theorem 1.1 and the positive-curvature obstruction use only Massey's theorem). Supporting results (Lemmas 2.2–2.5, 3.2, Proposition 4.4 on open surfaces, and Section 3.1 normal Euler number) are formalized in narrower forms that suffice; independence of the signed count from the normal field is not formalized (not needed for the main theorems). Theorem A of the paper is contained in Corollary 1.3. Propositions 5.1 (several components) and 6.1, 6.2 and 6.3 (projective planes with flat points) are new in version 4 and are not proved in Lean. Two statements of the abstract are not formalized either: that four is the least dimension for the surfaces that embed there (it follows from a theorem of Nadirashvili and Yuan), and the answer to Gromov's question on immersions (it combines Theorem A with the theorem of OpenAI on closed surfaces). Other documents in lean/ still carry the title of version 3; their theorem numbers are those of version 4, too.

Theorem numbers as in version 4 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000186&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_nash-smooth-surface-embedding-5d/

## Contents

- `paper/nash_smooth_surface_embedding_5d_v4.pdf`: the paper (v4, 26 pages).
- `paper/nash_smooth_surface_embedding_5d_v4.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 05:16:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980881** (`2026-12-20 05:29:26 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/blob/main/timestamps/v2/SHA256SUMS.txt) (35 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:10:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980924** (`2026-12-20 12:34:03 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/blob/main/timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:36:03 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 18:00:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981465** (`2026-12-24 19:41:33 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
