# Lake Comparator Configuration

This directory provides the independent `Challenge.lean` specification and `comparator.json` target list for checking `SurfaceEmbed5D` with `lake comparator` (standard, `--paranoid`, and standalone NanoDa 0.4.32).

Every compared declaration uses only Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).

To run the comparison from a staged checkout combining `lean/` and `comparator/`:

```bash
lake comparator
lake comparator --paranoid
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
