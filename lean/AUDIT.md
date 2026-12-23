# Kernel axiom audit

Lean reported dependencies for 22 distinct declarations in 22 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SurfaceEmbedding.corollary_1_3` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.lemma_2_2` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.lemma_2_3` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.lemma_2_4` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.lemma_2_4_relative` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.lemma_2_5` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.lemma_3_2` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.lemma_4_1` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.lemma_4_3` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.projective_plane_positive_curvature` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.proposition_2_1` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.proposition_3_1` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.proposition_4_2` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.proposition_4_4_closed` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.proposition_4_4_open` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.section_3_1_invariance` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.section_3_1_normal` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.section_3_1_parity` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.section_5_open_normal` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.theorem_1_1_optimal` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbedding.theorem_1_2` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
