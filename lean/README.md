# Lean 4 formalization: Every Surface Except the Projective Plane Embeds Smoothly in Four Dimensions Without Stretching or Shrinking

<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-22-000186](https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000186&version=1).**

All three main theorems of the paper are proved, given 12 cited theorems from the literature.

| Check | What it tells you | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the five theorems that are proved are exactly the ones stated in [RegistryChallenge.lean](RegistryChallenge.lean), with only Lean's three standard axioms | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again ([public log](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51110067122)) | registered December 22, 2026 |
<!-- LIVE-LINKS-END -->

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_nash-smooth-surface-embedding-5d/

Theorem numbers as in version 4 of the paper. Theorem A of the paper is contained in Corollary 1.3. Propositions 5.1, 6.1, 6.2 and 6.3 are new in version 4. They are not proved in Lean. Two statements of the abstract are not formalized: that four is the least dimension for the surfaces that embed there (it follows from a theorem of Nadirashvili and Yuan), and the answer to Gromov's question on immersions (it combines Theorem A with the theorem of OpenAI on closed surfaces). Two of the 12 cited theorems come from preprints of 2026, by OpenAI and by Wu and Peng. This library does not check them.

## What is proved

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
