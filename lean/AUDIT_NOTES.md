# Notes on scope

## Assumptions

Each main theorem has the named results it uses as hypotheses. They are listed with their sources in [WHAT_TO_READ.md](WHAT_TO_READ.md). No file declares an axiom. The second sentence of Theorem 1.1 and the statement on positive curvature use only Massey's theorem.

`SmallIncrement` and `ExactCorrection` are results of two preprints. The Lean statements are about families with a parameter that tends to zero, and they ask for bounds in every chart on compact sets. On a closed surface this is the same as bounds in one finite atlas. Both results concern closed surfaces and immersions. Embeddings, open surfaces and isotopies are not part of them.

## Conventions

- A surface is Hausdorff and second countable, and it has no boundary. It may have several components. The empty surface is allowed.
- A surface is open if no connected component is compact.
- `Short` means smooth and strictly short. `Nonexp` means that distances do not increase, for the Riemannian distance of Mathlib. This distance is infinite between different components.
- `IsoEmb` means smooth, isometric and a topological embedding.
- An isotopy is a smooth map on the product with the real line whose maps for times in $[0,1]$ are smooth embeddings.
- Complete means that Cauchy sequences for the Riemannian distance converge.

## Where a numbered lemma says less than the paper

The main theorems say what the paper says. These supporting statements are slightly narrower in Lean, and this suffices for the main theorems.

- **Lemma 2.4** treats closed surfaces and nonempty open surfaces, not surfaces with components of both kinds. The Hessian of the coordinate is shown to be positive in the direction $\partial_y$.
- **Lemma 2.5** asks that the second fundamental form is nonzero near the excluded set $P$, also when nothing else is kept fixed. It does not record that the new normal field comes from the old one by successive projections.
- **The normal Euler number in Section 3.1.** The library does not prove that all normal fields with nondegenerate zeros have the same signed count. For immersions of closed connected surfaces, `section_3_1_parity` gives one field with an even count, and `section_3_1_invariance` carries a count along a smooth family of immersions.
- **Lemma 3.2** is stated in coordinates, with the centre and the frame normalized. It gives an injective isometric immersion of an open disk. This is an embedding on every smaller closed disk.
- **Proposition 4.4 for open surfaces** has the new map close to the old one in the fine $C^0$ topology. The paper has the fine $C^1$ topology.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
