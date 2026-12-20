# Nash's Minimum Dimension to Embed Every Smooth Surface Without Stretching Equals 5

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 20, 2026 UTC; mathematics unchanged since `v1`; Lean 4 formalization added)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25448778](https://doi.org/10.5281/zenodo.25448778) · [Zenodo (`v1`): 10.5281/zenodo.25439184](https://doi.org/10.5281/zenodo.25439184) · [Latest version (Zenodo): 10.5281/zenodo.25439183](https://doi.org/10.5281/zenodo.25439183)  
**GitHub release tags:** [`v2`](https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/tree/v2) · [`v1`](https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/tree/v1) · **Lean 4 formalization:** [lean/](lean/) ([guide](lean/WHAT_TO_READ.md)) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/tree/main/timestamps)

[Read the v2 paper](paper/nash_smooth_surface_embedding_5d_v2.pdf) · [v2 LaTeX source](paper/nash_smooth_surface_embedding_5d_v2.tex)

## Summary

We prove that five is the least Euclidean dimension in which every smooth Riemannian surface without boundary admits a smooth isometric embedding. In every dimension at least five, every distance-nonincreasing map of a closed Riemannian surface to Euclidean space is a uniform limit of smooth isometric embeddings. On an open surface, for every proper smooth strictly short map into Euclidean space of dimension at least five and every positive continuous error tolerance, we obtain a proper smooth isometric embedding whose pointwise error is smaller than that tolerance. In four dimensions, for every smooth strictly short embedding of a connected surface and every positive continuous error tolerance, we obtain a smooth isometric embedding within that pointwise tolerance when the surface is open, the normal Euler number is zero, or the Gaussian curvature is negative somewhere; on closed surfaces we preserve the smooth isotopy class. Every connected open surface admits a bounded smooth isometric embedding into four dimensions extending to a topological embedding of its one-point compactification, and if complete also admits a proper smooth isometric embedding there. Every smooth metric on every connected closed surface other than the real projective plane embeds smoothly and isometrically in four dimensions. On the real projective plane, negative curvature somewhere suffices, whereas positive curvature everywhere gives the classical obstruction forcing the sharp universal dimension five; the nonnegative case with curvature zeros remains unclassified. Our proof combines the exact metric corrections from the four-dimensional immersion theorem with a localization of the normal Euler obstruction in disks of negative curvature and an injectivity-preserving construction that keeps additional coordinates fixed. To the extent permitted by Mathlib, these results are verified in Lean.

## Contents

- `paper/nash_smooth_surface_embedding_5d_v2.pdf` — Version v2 preprint (17 pages, US Letter)
- `paper/nash_smooth_surface_embedding_5d_v2.tex` — Standalone LaTeX source (`amsart`) for version v2
- `lean/` — Lean 4.35.0 formalization, claim map, audit scripts, and [verification guide](lean/WHAT_TO_READ.md)
- `comparator/` — Independent `lake comparator` challenge file and configuration
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)
- `LICENSE` — Apache License 2.0 (applies to `lean/` and `comparator/`)
- `NOTICE` — Rights notice

## Rights

- `paper/nash_smooth_surface_embedding_5d_v2.pdf` and `paper/nash_smooth_surface_embedding_5d_v2.tex`: All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 05:16:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980881** (`2026-12-20 05:29:26 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (35 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:10:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980924** (`2026-12-20 12:34:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
