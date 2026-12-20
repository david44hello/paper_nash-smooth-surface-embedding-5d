# Kernel axiom audit

Lean reported dependencies for 34 distinct declarations in 34 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 5.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SurfaceEmbed5D.corollary_1_3_closed_non_RP2` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.corollary_1_3_neg_curv_every_isotopy` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.corollary_1_3_open_bounded_onepoint` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.corollary_1_3_open_complete_proper` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.disjoint_open_balls_embedding` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.gauss_equation_pos_curv_mean_ne_zero` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.graph_degree_clearing_open` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.graph_degree_transfer_finite` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.klein_bottle_immersion_and_normal` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.klein_bottle_well_defined_and_injective` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.lemma_2_3_prepared` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.lemma_2_5_crossing_Q_pos` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.lemma_3_2_codazzi_diagonalization` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.lemma_3_2_fourth_coord_curvature` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.lemma_3_2_local_winding_and_Q` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.lemma_4_3_Q_posDef` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.lemma_4_3_residual_curvature_identity` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.prop_2_1_assembly_closed` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.prop_2_1_assembly_open` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.prop_2_1_limit_embedding` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.prop_2_1_signed_error_absorption` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.prop_3_1_negative` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.prop_4_2_shortstart` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.prop_4_4_generic` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.prop_4_4_quadratic_neg_curv` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.short_start_proper_and_onepoint` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.surface_theory_nonvacuous` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.theorem_1_1_existence_R5` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.theorem_1_1_lower_bound` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.theorem_1_1_part1_closed_approx` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.theorem_1_1_part2_open_approx` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.theorem_1_2_part1_open` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.theorem_1_2_part2_euler_zero` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SurfaceEmbed5D.theorem_1_2_part3_neg_curv` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
