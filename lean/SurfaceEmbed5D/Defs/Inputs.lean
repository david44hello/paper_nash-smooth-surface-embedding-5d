-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbed5D.Defs.SurfaceModel

@[expose] public section

namespace SurfaceEmbed5D

/-! ### Explicit named external and analytic input bundles (zero custom axioms)

Every outside published/preprint theorem and unformalized manifold-analysis construction
enters as an explicit named structure hypothesis. No headline theorem or proposition of the
paper is assumed: every proposition, corollary, and theorem of the paper is deduced from
the lower-level geometric and analytic inputs documented below. -/

/-- Section 2.1–2.3 analytic inputs for Proposition 2.1 (Assembly with fixed extra coordinates).
Separates:
- `PrimitiveStep` (Lemma 2.2, adapting OpenAI [OAI] Sections 3–8, Wu–Peng [WPplane] Sections 2.1–2.2
  exterior `C^q` estimates, and Kitamura [Kitamura] Sections 3–4 / Wu–Peng [WP] Lemma 2.1 local
  projection injectivity),
- `PreparedChain` (Lemma 2.3 input: finite prepared metric decomposition steps),
- `Decomposition` (Lemma 2.4, adapting Wu–Peng [WP] Lemma 3.1 and OpenAI [OAI] Lemma 9.2),
- `JetPreparation` (Lemma 2.5, Hirsch jet transversality [Hirsch Ch. 3 Thm 2.8, Ch. 2 Thm 1.4]),
- `OpenExhaustionStep` (auxiliary closed-surface doubling + cutoff step for open surfaces). -/
structure AssemblyInputs (T : SurfaceTheory) where
  /-- Abstract prepared finite disk-list state for a closed surface at step `n` remaining. -/
  PreparedState : ∀ {S : T.Surface} {k : ℕ},
    T.Metric S → (T.Carrier S → Vec 4) → (T.Carrier S → Vec k) → ℕ → Prop
  /-- Zero remaining disks means the induced metric already equals the target metric `g`,
  `F` is an immersion, and `(F, u)` is an embedded lift. -/
  prepared_zero : ∀ {S : T.Surface} {k : ℕ} {g : T.Metric S}
    {F : T.Carrier S → Vec 4} {u : T.Carrier S → Vec k},
    PreparedState g F u 0 →
      T.IsImmersion F ∧ T.pullbackMetric F = g ∧ T.IsEmbeddedLift F u
  /-- Single primitive addition (Lemma 2.2, adapting [OAI] §§3–8, [WPplane] §§2.1–2.2,
  [Kitamura] §§3–4, [WP] Lemma 2.1): reduces the remaining disk count from `n + 1` to `n`
  with arbitrarily small uniform `C^0` error `δ > 0`, preserving lift embeddedness and
  producing a fixed-`u` lift isotopy. -/
  primitive_step : ∀ {S : T.Surface} {k : ℕ} {g : T.Metric S}
    {F : T.Carrier S → Vec 4} {u : T.Carrier S → Vec k} {n : ℕ},
    T.isClosed S → PreparedState g F u (n + 1) →
    ∀ δ : ℝ, 0 < δ →
      ∃ F' : T.Carrier S → Vec 4,
        PreparedState g F' u n ∧ UniformClose F' F δ ∧ T.LiftIsotopicFixedU F F' u
  /-- Closed-surface decomposition + jet preparation (Lemmas 2.4 & 2.5, adapting [WP] Lemma 3.1,
  [OAI] Lemma 9.2, and [Hirsch] Ch. 2 Thm 1.4, Ch. 3 Thm 2.8): given `γ(F) < g`, embedded lift
  `(F, u)`, and a smooth unit normal to `F`, perturbs `F` within any `δ > 0` by a fixed-`u` lift
  isotopy to a prepared state with finitely many disks. -/
  closed_prepare : ∀ {S : T.Surface} {k : ℕ} {g : T.Metric S}
    {F : T.Carrier S → Vec 4} {u : T.Carrier S → Vec k},
    T.isClosed S → T.IsImmersion F → T.metricLt (T.pullbackMetric F) g →
    T.IsEmbeddedLift F u → T.HasSmoothUnitNormal F →
    ∀ δ : ℝ, 0 < δ →
      ∃ (F₀ : T.Carrier S → Vec 4) (n : ℕ),
        PreparedState g F₀ u n ∧ UniformClose F₀ F δ ∧ T.LiftIsotopicFixedU F F₀ u
  /-- Abstract open-surface exhaustion state after `j` compactly supported metric corrections
  (Section 2.4): tracks the current immersion `F_j` with embedded lift `(F_j, u)`, nowhere-zero
  second form, unit normal, and pending locally finite disk decomposition with signed collar
  errors `E_i` (`i < j`). -/
  OpenStepState : ∀ {S : T.Surface} {k : ℕ},
    T.Metric S → (T.Carrier S → Vec 4) → (T.Carrier S → Vec k) → ℕ → Prop
  /-- Open-surface decomposition and jet preparation (Lemmas 2.4–2.5 on open `S`): perturbs
  `F` within `η / 2` to an initial exhaustion state `F₀` with `OpenStepState g F₀ u 0`. -/
  open_prepare : ∀ {S : T.Surface} {k : ℕ} {g : T.Metric S}
    {F : T.Carrier S → Vec 4} {u : T.Carrier S → Vec k} {η : T.Carrier S → ℝ},
    T.isOpen S → T.IsImmersion F → T.metricLt (T.pullbackMetric F) g →
    T.IsEmbeddedLift F u → T.HasSmoothUnitNormal F → T.IsPositiveTolerance η →
      ∃ F₀ : T.Carrier S → Vec 4,
        OpenStepState g F₀ u 0 ∧ FineClose F₀ F (fun p => η p / 2)
  /-- Step-to-step transition relation `OpenStepRel g F_j F_{j+1} u j` recording that `F_{j+1}`
  is produced from `F_j` by the `j`-th compactly supported metric correction + cutoff `χ_j`
  respecting the `Δ_m` separation and exterior `C^{j+2}` bounds of Section 2.4. -/
  OpenStepRel : ∀ {S : T.Surface} {k : ℕ},
    T.Metric S → (T.Carrier S → Vec 4) → (T.Carrier S → Vec 4) → (T.Carrier S → Vec k) → ℕ → Prop
  /-- Single open-surface exhaustion step (Section 2.4, adapting [WP] Section 5 signed-error
  cutoff absorption, auxiliary closed-surface doubling, and Lemma 2.2): advances step `j` to
  `j + 1` via `OpenStepRel` with pointwise displacement `< 2^{-(j + 3)} η(p)`. -/
  open_step : ∀ {S : T.Surface} {k : ℕ} {g : T.Metric S}
    {F_j : T.Carrier S → Vec 4} {u : T.Carrier S → Vec k} {η : T.Carrier S → ℝ} (j : ℕ),
    T.isOpen S → OpenStepState g F_j u j → T.IsPositiveTolerance η →
      ∃ F_next : T.Carrier S → Vec 4,
        OpenStepState g F_next u (j + 1) ∧
        OpenStepRel g F_j F_next u j ∧
        FineClose F_next F_j (fun p => (1 / 2 : ℝ) ^ (j + 3) * η p)
  /-- Smooth exhaustion limit (Section 2.4 "Taking the limit"): any sequence of exhaustion states
  `F_j` linked by `OpenStepRel` and satisfying the dyadic step bounds converges pointwise to a
  smooth immersion `f` with `γ(f) = g` and embedded lift `(f, u)`. (The algebraic error-absorption
  identity (2.4)–(2.5) and the quantitative `Δ_m` limit-embedding theorem are proved
  unconditionally in `Proofs/ErrorAbsorption` and `Proofs/LimitEmbedding`.) -/
  open_limit : ∀ {S : T.Surface} {k : ℕ} {g : T.Metric S}
    (F : ℕ → T.Carrier S → Vec 4) {u : T.Carrier S → Vec k} {η : T.Carrier S → ℝ},
    T.isOpen S → T.IsPositiveTolerance η →
    (∀ j : ℕ, OpenStepState g (F j) u j) →
    (∀ j : ℕ, OpenStepRel g (F j) (F (j + 1)) u j) →
    (∀ j : ℕ, FineClose (F (j + 1)) (F j) (fun p => (1 / 2 : ℝ) ^ (j + 3) * η p)) →
      ∃ f : T.Carrier S → Vec 4,
        T.IsImmersion f ∧ T.pullbackMetric f = g ∧ T.IsEmbeddedLift f u ∧
        ∀ p : T.Carrier S, Filter.Tendsto (fun j => F j p) Filter.atTop (nhds (f p))

/-- Section 3 inputs for Proposition 3.1 (Placing the normal Euler class in negative curvature).
Separates:
- `euler_even`: `2 ∣ e(F)` (Stiefel–Whitney `w₂(ν) = w₁(TM)² + w₂(TM) = 0`),
- `euler_zero_has_normal`: extension criterion at `e(F) = 0` gives a global smooth unit normal,
- `negative_core_prepare`: when `e(F) ≠ 0` and `K_g(p) < 0` somewhere, constructs the
  `|e|/2` local disks of Lemma 3.2 (Taylor symmetric hyperbolic PDE [Taylor §5.1 Thm 5.1.B,
  Props 5.1.C–E] + Gauss–Weingarten integration, with winding `2 ε` verified unconditionally
  in `Proofs/CodazziWinding`), absorbs the overlap error, and joins the fixed and second lists
  into a `PreparedState` with finitely many disks avoiding the centers. -/
structure NegativeCurvInputs (T : SurfaceTheory) (A : AssemblyInputs T) where
  /-- Normal Euler number of any immersion of a closed connected surface into `ℝ^4` is even. -/
  euler_even : ∀ {S : T.Surface} {F : T.Carrier S → Vec 4},
    T.isClosed S → T.isConnected S → T.IsImmersion F → Even (T.normalEuler F)
  /-- Extension criterion (Section 3.1): a closed connected immersion into `ℝ^4` with
  `e(F) = 0` admits a global smooth unit normal. (Finite spanning-tree degree transfer is
  proved unconditionally in `Proofs/GraphDegree`.) -/
  euler_zero_has_normal : ∀ {S : T.Surface} {F : T.Carrier S → Vec 4},
    T.isClosed S → T.isConnected S → T.IsImmersion F → T.normalEuler F = 0 →
      T.HasSmoothUnitNormal F
  /-- Local negative-curvature core + overlap-annulus list joining (Sections 3.2–3.4):
  for a closed connected surface with `γ(F) < g`, embedded lift `(F, u)`, `K_g < 0` somewhere,
  and `e(F) = 2 * m ≠ 0`, perturbs `F` within any `δ > 0` by a fixed-`u` lift isotopy into a
  `PreparedState` with finitely many disks avoiding the `|m|` centers. -/
  negative_core_prepare : ∀ {S : T.Surface} {k : ℕ} {g : T.Metric S}
    {F : T.Carrier S → Vec 4} {u : T.Carrier S → Vec k},
    T.isClosed S → T.isConnected S → T.IsImmersion F →
    T.metricLt (T.pullbackMetric F) g → T.IsEmbeddedLift F u →
    T.HasNegCurvSomewhere g → T.normalEuler F ≠ 0 →
    ∀ δ : ℝ, 0 < δ →
      ∃ (F₀ : T.Carrier S → Vec 4) (n : ℕ),
        A.PreparedState g F₀ u n ∧ UniformClose F₀ F δ ∧ T.LiftIsotopicFixedU F F₀ u

/-- Section 5 normal-bundle input for open surfaces: every immersion of an open surface into
`ℝ^4` admits a smooth unit normal (proved geometrically via locally finite triangulation and
infinite dual-graph exhaustion; the graph degree-clearing theorem is proved unconditionally
in `Proofs/GraphDegree`). -/
structure OpenNormalInputs (T : SurfaceTheory) where
  open_has_unit_normal : ∀ {S : T.Surface} {F : T.Carrier S → Vec 4},
    T.isOpen S → T.IsImmersion F → T.HasSmoothUnitNormal F

/-- Section 4.1 inputs for Proposition 4.2 (Short starting maps on open surfaces):
Lemma 4.1 (Morse height lift via [Milnor] Lemma 2.2, Theorem 3.1), Morse density / multijet
transversality ([Hirsch] Ch. 6 Thm 1.2, [GG] Ch. II Thm 4.13), and Lipschitz smoothing
([AFLR] Theorem 1 in the complete case). Exposes the explicit `(h, b, aX)` construction of
Proposition 4.2 so that boundedness, one-point compactification extension under `|f - f₀| < b(h)/2`,
and properness stability under `|f - f₀| < 1` are all proved unconditionally in Lean via
`Proofs/ShortStartAnalysis` rather than assumed. -/
structure ShortStartInputs (T : SurfaceTheory) where
  /-- Explicit Proposition 4.2 bounded construction: yields a proper Morse exhaustion `h ≥ 1`,
  a continuous positive tail `b : ℝ → (0, ∞)` with `b(t) → 0`, and scaled level embeddings
  `aX : S → ℝ³` with `aX → 0` along `cocompact S`, such that `f₀ = (b ∘ h, aX) : S → ℝ⁴` is a
  smooth strictly short embedding. (Both `IsBoundedMap` and `ExtendsToOnePointEmbedding` for `f₀`
  and for every fine approximation within `b(h)/2` are proved in Lean.) -/
  bounded_short_start : ∀ (S : T.Surface) (g : T.Metric S),
    T.isConnected S → T.isOpen S →
      ∃ (h : T.Carrier S → ℝ) (b : ℝ → ℝ) (aX : T.Carrier S → Vec 3),
        @IsProperMap (T.Carrier S) ℝ (T.topSpace S) inferInstance h ∧
        (∀ p : T.Carrier S, 1 ≤ h p) ∧
        Continuous b ∧ (∀ t : ℝ, 0 < b t) ∧
        Filter.Tendsto b Filter.atTop (nhds 0) ∧
        @Filter.Tendsto (T.Carrier S) (Vec 3) aX (@Filter.cocompact (T.Carrier S) (T.topSpace S)) (nhds 0) ∧
        T.IsSmoothEmbedding (fun p => Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p)) ∧
        T.IsStrictlyShort g (fun p => Fin.cons (α := fun _ => ℝ) (b (h p)) (aX p))
  /-- Supplied proper smooth strictly short starting embedding `(h, a(h) X)` on a complete
  connected open surface (Proposition 4.2 second clause, using [AFLR] Theorem 1 + Lemma 4.1).
  Stability of properness under uniform distance `< 1` is proved unconditionally in Lean. -/
  proper_short_start : ∀ (S : T.Surface) (g : T.Metric S),
    T.isConnected S → T.isOpen S → T.isComplete g →
      ∃ f₀ : T.Carrier S → Vec 4,
        T.IsSmoothEmbedding f₀ ∧ T.IsStrictlyShort g f₀ ∧ T.IsProperVecMap f₀

/-- Classical surface-topology and Riemannian inputs used in Corollary 1.3 and the lower bound
of Theorem 1.1 (Section 5). -/
structure ClassicalSurfaceInputs (T : SurfaceTheory) where
  /-- Classification of connected closed surfaces: every connected closed surface is either
  `ℝP²`, has negative Euler characteristic (`χ < 0`), or is one of `S²`, `T²`, Klein bottle. -/
  closed_surface_classification : ∀ S : T.Surface,
    T.isClosed S → T.isConnected S →
      T.isRP2 S ∨ T.eulerChar S < 0 ∨ T.isSphere S ∨ T.isTorus S ∨ T.isKleinBottle S
  /-- Gauss–Bonnet: a closed connected surface with `χ(S) < 0` has `K_g(p) < 0` somewhere. -/
  gauss_bonnet_neg_curv : ∀ {S : T.Surface} (g : T.Metric S),
    T.isClosed S → T.isConnected S → T.eulerChar S < 0 → T.HasNegCurvSomewhere g
  /-- Whitney embedding theorem: every closed connected surface admits a smooth embedding into
  `ℝ^4`. -/
  whitney_embed_R4 : ∀ S : T.Surface,
    T.isClosed S → T.isConnected S → ∃ f₀ : T.Carrier S → Vec 4, T.IsSmoothEmbedding f₀
  /-- Scaling a smooth embedding of a closed surface by a sufficiently small positive constant
  produces a strictly short smooth embedding in the same smooth isotopy class. -/
  scale_short_isotopic : ∀ {S : T.Surface} (g : T.Metric S) (f₀ : T.Carrier S → Vec 4),
    T.isClosed S → T.IsSmoothEmbedding f₀ →
      ∃ f₁ : T.Carrier S → Vec 4,
        T.IsSmoothEmbedding f₁ ∧ T.IsStrictlyShort g f₁ ∧
        T.SmoothIsotopic f₀ f₁ ∧ T.normalEuler f₁ = T.normalEuler f₀
  /-- Standard embeddings of `S²` and `T²` in `ℝ³ ⊂ ℝ⁴` have normal Euler number `0`. -/
  sphere_euler_zero_embed : ∀ S : T.Surface,
    T.isClosed S → T.isConnected S → T.isSphere S →
      ∃ f₀ : T.Carrier S → Vec 4, T.IsSmoothEmbedding f₀ ∧ T.normalEuler f₀ = 0
  torus_euler_zero_embed : ∀ S : T.Surface,
    T.isClosed S → T.isConnected S → T.isTorus S →
      ∃ f₀ : T.Carrier S → Vec 4, T.IsSmoothEmbedding f₀ ∧ T.normalEuler f₀ = 0
  /-- Explicit Wu–Peng Lemma 4.2 Klein bottle embedding in `ℝ⁴` has normal Euler number `0`
  (its quotient well-definedness, injectivity, 3D immersion, and nowhere-zero 4th-coordinate
  normal projection are proved unconditionally in `Proofs/KleinBottle`). -/
  klein_euler_zero_embed : ∀ S : T.Surface,
    T.isClosed S → T.isConnected S → T.isKleinBottle S →
      ∃ f₀ : T.Carrier S → Vec 4, T.IsSmoothEmbedding f₀ ∧ T.normalEuler f₀ = 0
  /-- Existence of the round real projective plane `(ℝP², g_round)` with strictly positive
  Gaussian curvature everywhere. -/
  round_RP2 : ∃ (S : T.Surface) (g : T.Metric S),
    T.isClosed S ∧ T.isConnected S ∧ T.isRP2 S ∧ T.HasPosCurvEverywhere g
  /-- Gauss equation positive-curvature normal (Section 5; the algebraic identity
  `K = |H|² - |½(B₁₁ - B₂₂)|² - |B₁₂|²` and `K > 0 → H ≠ 0` are proved unconditionally in
  `Proofs/GaussObstruction`): a smooth isometric immersion of a closed connected surface with
  `K_g > 0` everywhere into `ℝ^4` has nowhere-zero mean curvature normal, hence `e(f) = 0`. -/
  pos_curv_implies_euler_zero : ∀ {S : T.Surface} {g : T.Metric S} {f : T.Carrier S → Vec 4},
    T.isClosed S → T.isConnected S → T.HasPosCurvEverywhere g →
    T.IsIsometricImmersion g f → T.normalEuler f = 0
  /-- Massey's theorem ([Massey 1969, pp. 144, 153]): every smooth embedding of `ℝP²` into `ℝ^4`
  has normal Euler number `±2` (in particular nonzero). -/
  massey_RP2_euler_pm2 : ∀ {S : T.Surface} {f : T.Carrier S → Vec 4},
    T.isClosed S → T.isConnected S → T.isRP2 S → T.IsSmoothEmbedding f →
      T.normalEuler f = 2 ∨ T.normalEuler f = -2

/-- Section 4.2 & Section 5 inputs for Proposition 4.4 and Theorem 1.1 (`m = 4 + k ≥ 5`). -/
structure HighDimInputs (T : SurfaceTheory) where
  /-- Proposition 4.4 (closed case, adapting mollification + [GG Ch. II §4, Thm 5.4] +
  Lemma 4.3 quadratic `t`-bump proved unconditionally in `Proofs/ResidualCurvature`):
  for `k ≥ 1`, any distance-nonincreasing map `f₀ : (S, g) → ℝ^{4 + k}` on a closed connected
  surface can be uniformly approximated within any `ε > 0` by a smooth strictly short embedding
  `(F, u)` with `F` immersive and `K_{g - du·du} < 0` somewhere. -/
  generic_closed_connected : ∀ {S : T.Surface} {k : ℕ}, 1 ≤ k →
    ∀ (g : T.Metric S) (f₀ : T.Carrier S → Vec (4 + k)),
    T.isClosed S → T.isConnected S → T.IsDistNonincreasing g f₀ →
    ∀ ε : ℝ, 0 < ε →
      ∃ (F : T.Carrier S → Vec 4) (u : T.Carrier S → Vec k),
        T.IsImmersion F ∧ T.IsSmoothMap u ∧ T.IsEmbeddedLift F u ∧
        T.IsStrictlyShort g (liftMap F u) ∧
        T.HasNegCurvSomewhere (T.residualMetric g u) ∧
        UniformClose (liftMap F u) f₀ ε
  /-- Multi-component closed gluing (Section 5 Proof of Theorem 1.1(1)):
  a closed surface has finitely many compact connected components; because `m = 4 + k ≥ 5 > 2 + 2`,
  after approximating each component within `ε / 2` by a smooth isometric embedding, arbitrarily
  small independent rigid translations in `ℝ^{4 + k}` (each `< ε / 2`, preserving isometry)
  separate the finitely many compact images pairwise while staying within `ε` of `f₀`
  (equivalently, global generic preparation separates components first before componentwise
  correction within `< 1/3` of minimum separation). -/
  closed_components_assemble : ∀ {S : T.Surface} {k : ℕ}, 1 ≤ k →
    ∀ (g : T.Metric S) (f₀ : T.Carrier S → Vec (4 + k)) (ε : ℝ),
    T.isClosed S → T.IsDistNonincreasing g f₀ → 0 < ε →
    (∀ (C : T.Surface) (gC : T.Metric C) (fC : T.Carrier C → Vec (4 + k)) (δ : ℝ),
      T.isClosed C → T.isConnected C → T.IsDistNonincreasing gC fC → 0 < δ →
        ∃ f' : T.Carrier C → Vec (4 + k),
          T.IsIsometricEmbedding gC f' ∧ UniformClose f' fC δ) →
      ∃ f : T.Carrier S → Vec (4 + k),
        T.IsIsometricEmbedding g f ∧ UniformClose f f₀ ε
  /-- Proposition 4.4 (open case, adapting [GG Ch. II §4, Thm 5.4]):
  for `k ≥ 1`, any proper smooth strictly short map `f₀ : (S, g) → ℝ^{4 + k}` on an open
  surface can be finely approximated within `η` (as a `C^0` consequence of fine `C^1`
  genericity) by a proper smooth strictly short embedding `(F, u)` with `F` immersive. -/
  generic_open : ∀ {S : T.Surface} {k : ℕ}, 1 ≤ k →
    ∀ (g : T.Metric S) (f₀ : T.Carrier S → Vec (4 + k)) (η : T.Carrier S → ℝ),
    T.isOpen S → T.IsSmoothMap f₀ → T.IsStrictlyShort g f₀ → T.IsProperVecMap f₀ →
    T.IsPositiveTolerance η →
      ∃ (F : T.Carrier S → Vec 4) (u : T.Carrier S → Vec k),
        T.IsImmersion F ∧ T.IsSmoothMap u ∧ T.IsEmbeddedLift F u ∧
        T.IsStrictlyShort g (liftMap F u) ∧ T.IsProperVecMap (liftMap F u) ∧
        FineClose (liftMap F u) f₀ η
  /-- Constant map on a closed connected surface is distance-nonincreasing. -/
  const_dist_nonincreasing : ∀ {S : T.Surface} {k : ℕ} (g : T.Metric S),
    T.isClosed S → T.IsDistNonincreasing g (fun _ : T.Carrier S => (0 : Vec (4 + k)))
  /-- Multi-component `ℝ^5` existence assembly (Section 5 Proof of Theorem 1.1; the topological
  disjoint open-ball gluing theorem is proved unconditionally in `Proofs/DisjointBalls`):
  if every connected closed surface admits a smooth isometric embedding into `ℝ^5` and every
  connected open surface admits a *bounded* smooth isometric embedding into `ℝ^5` (scaling each
  into disjoint locally finite open balls), then every smooth second-countable surface without
  boundary (including mixed compact and noncompact components) admits a smooth isometric
  embedding into `ℝ^5`. -/
  countable_components_embed_R5 : ∀ (S : T.Surface) (g : T.Metric S),
    (∀ (C : T.Surface) (gC : T.Metric C), T.isConnected C → T.isClosed C →
      ∃ f : T.Carrier C → Vec 5, T.IsIsometricEmbedding gC f) →
    (∀ (C : T.Surface) (gC : T.Metric C), T.isConnected C → T.isOpen C →
      ∃ f : T.Carrier C → Vec 5, T.IsIsometricEmbedding gC f ∧ IsBoundedMap f) →
      ∃ f : T.Carrier S → Vec 5, T.IsIsometricEmbedding g f

/-- Bundled external and manifold-analysis inputs for the smooth isometric surface embedding
formalization. -/
structure PaperInputs (T : SurfaceTheory) where
  assembly : AssemblyInputs T
  negCurv : NegativeCurvInputs T assembly
  openNormal : OpenNormalInputs T
  shortStart : ShortStartInputs T
  classical : ClassicalSurfaceInputs T
  highDim : HighDimInputs T

end SurfaceEmbed5D
