# Lean 4 Formalization: Smooth Isometric Embeddings of Surfaces in Five Dimensions

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d).

This folder formalizes all parts of Theorems 1.1 and 1.2 (approximating smooth strictly short embeddings of connected surfaces in four dimensions) and Corollary 1.3, together with Propositions 2.1, 3.1, 4.2, and 4.4 (connected closed and open `C^0` residual-shortness consequences), Lemma 2.3, and concrete Mathlib proofs of the local-coordinate matrix and graph algebra of Lemma 4.3, the quadratic negative-curvature bump of Proposition 4.4, the fourth-coordinate curvature shift and Codazzi hyperbolic diagonalization and normal winding of Lemma 3.2, the Gauss equation positive-curvature obstruction, the prescribed-jet crossing form of Lemma 2.5, the explicit Klein bottle embedding and normal projection formulas of Corollary 1.3, the signed error absorption and limit-embedding theorems of Proposition 2.1, the finite and open graph degree-transfer lemmas, properness stability and one-point compactification extension of Proposition 4.2, disjoint open-ball gluing, and interface consistency. The formalization distinguishes the prior closed-surface immersion theorem (OpenAI manuscript 333), closed orientable embeddings (Kitamura), and exterior/punctured/Hadamard/Klein-bottle constructions (Wu–Peng) from this paper's fixed-extra-coordinate, open-surface, negative-curvature Euler-localization, and five-dimensional embedding assembly.

All 34 mapped declarations use only Lean's three standard kernel axioms (zero custom axioms): the 17 surface-level deductions take explicit named external and manifold-analysis hypotheses (`SurfaceTheory` and `PaperInputs`), while the 17 concrete algebraic, topological, and combinatorial theorems are proved from Mathlib and Lean's three standard axioms alone.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the complete claim breakdown, explicit assumptions, attribution to prior work, and verification details.

## How to verify

Install Lean 4 via `elan` (matching `lean-toolchain`) and run from the `lean/` directory:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 34 distinct declarations across 34 mapped rows (5 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
