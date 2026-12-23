# Lean 4 formalization: Nash's Minimum Dimension to Embed Every Smooth Surface Without Stretching Equals 5

This folder proves the three main theorems of the paper. The statements are about smooth surfaces, Riemannian metrics and isometric embeddings as Mathlib defines them.

- **Theorem 1.1** (five is the least dimension, with approximation on closed and open surfaces): proved from named results.
- **Theorem 1.2** (approximation in dimension four): proved from named results.
- **Corollary 1.3** (surfaces that embed in dimension four): proved from named results.

The named results are theorems from the literature that Mathlib does not contain. They are hypotheses of the theorems. No main argument of the paper is assumed. Two short standard steps are part of named results, and some supporting statements are proved in a narrower form that suffices. All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the five compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
