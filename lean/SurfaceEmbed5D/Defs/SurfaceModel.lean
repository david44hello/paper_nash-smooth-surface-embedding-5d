-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbed5D.Defs.Geometry
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

namespace SurfaceEmbed5D

/-! ### Abstract smooth Riemannian surface interface (Definitions trust surface)

Mathlib 4.35.0 does not yet provide a full Riemannian-surface, second-fundamental-form,
or normal-Euler-class library. `SurfaceTheory` packages the geometric primitives used across
Sections 1–5 while tying topological embeddings (`Topology.IsEmbedding`), compactness
(`CompactSpace`), proper maps (`IsProperMap`), one-point compactifications (`OnePoint`),
and Euclidean distances (`vecDist`) directly to Mathlib's concrete definitions.

Crucially, immersions (`IsImmersion`) and embeddings (`IsSmoothEmbedding`) are kept strictly
distinct: an immersion into `ℝ^4` may have self-intersections, whereas an embedding requires
`Topology.IsEmbedding` (injective homeomorphism onto its image). This preserves the paper's
distinction between the earlier four-dimensional immersion theorem and the paper's embedding
results. -/

/-- Abstract smooth Riemannian surface framework used to state Theorems 1.1–1.2,
Corollary 1.3, and Propositions/Lemmas 2.1–4.4. -/
structure SurfaceTheory where
  /-- Type of smooth, second-countable surfaces without boundary. -/
  Surface : Type
  /-- Underlying point set of a surface. -/
  Carrier : Surface → Type
  /-- Manifold topology on each surface. -/
  topSpace : ∀ S : Surface, TopologicalSpace (Carrier S)
  /-- Smooth surfaces are Hausdorff (`T2Space`). -/
  t2Space : ∀ S : Surface, @T2Space (Carrier S) (topSpace S)
  /-- Every surface is closed (compact) or not; `isClosed S` means compact. -/
  isClosed : Surface → Prop
  /-- `isOpen S` means every connected component of `S` is noncompact. -/
  isOpen : Surface → Prop
  /-- Connectedness of a surface. -/
  isConnected : Surface → Prop
  /-- Closed surfaces are compact in their manifold topology. -/
  closed_compact : ∀ S : Surface, isClosed S → @CompactSpace (Carrier S) (topSpace S)
  /-- Nonempty closed surfaces are not open (no connected component is both closed and open). -/
  connected_closed_or_open : ∀ S : Surface, isConnected S → isClosed S ∨ isOpen S
  /-- Smooth Riemannian metrics on `S`. -/
  Metric : Surface → Type
  /-- Strict positive-definite ordering `g₁ < g₂` (`g₂ - g₁` positive definite). -/
  metricLt : ∀ {S : Surface}, Metric S → Metric S → Prop
  /-- Completeness of a Riemannian metric. -/
  isComplete : ∀ {S : Surface}, Metric S → Prop
  /-- Gaussian curvature function `K_g : S → ℝ`. -/
  gaussCurv : ∀ {S : Surface}, Metric S → Carrier S → ℝ
  /-- Smooth maps `f : S → ℝ^m`. -/
  IsSmoothMap : ∀ {S : Surface} {m : ℕ}, (Carrier S → Vec m) → Prop
  /-- Constant maps into `ℝ^m` are smooth. -/
  isSmoothMap_const : ∀ {S : Surface} {m : ℕ} (c : Vec m),
    IsSmoothMap (fun _ : Carrier S => c)
  /-- Smooth maps are continuous. -/
  smooth_continuous : ∀ {S : Surface} {m : ℕ} {f : Carrier S → Vec m},
    IsSmoothMap f → @Continuous (Carrier S) (Vec m) (topSpace S) inferInstance f
  /-- Smooth immersions (differential has rank 2 everywhere; self-intersections allowed). -/
  IsImmersion : ∀ {S : Surface} {m : ℕ}, (Carrier S → Vec m) → Prop
  /-- Every immersion is smooth. -/
  immersion_smooth : ∀ {S : Surface} {m : ℕ} {f : Carrier S → Vec m},
    IsImmersion f → IsSmoothMap f
  /-- Pullback metric `f^* δ_m` of an immersion `f : S → ℝ^m` (totalized off immersions;
  only used when `IsImmersion f` holds). -/
  pullbackMetric : ∀ {S : Surface} {m : ℕ}, (Carrier S → Vec m) → Metric S
  /-- Strict shortness `g - f^* δ_m > 0` for a smooth map `f : S → ℝ^m`. -/
  IsStrictlyShort : ∀ {S : Surface} {m : ℕ}, Metric S → (Carrier S → Vec m) → Prop
  /-- For an immersion `F : S → ℝ^4`, `γ(F) < g` agrees with strict shortness. -/
  strictlyShort_iff_metricLt_immersion :
    ∀ {S : Surface} {g : Metric S} {F : Carrier S → Vec 4},
      IsImmersion F → (IsStrictlyShort g F ↔ metricLt (pullbackMetric F) g)
  /-- Distance-nonincreasing maps `f : (S, g) → ℝ^m` (not necessarily smooth or injective). -/
  IsDistNonincreasing : ∀ {S : Surface} {m : ℕ}, Metric S → (Carrier S → Vec m) → Prop
  /-- Existence of a global smooth unit normal section to an immersion `F : S → ℝ^4`. -/
  HasSmoothUnitNormal : ∀ {S : Surface}, (Carrier S → Vec 4) → Prop
  /-- Normal Euler number `e(F) ∈ ℤ` of an immersion `F : S → ℝ^4` of a closed connected surface. -/
  normalEuler : ∀ {S : Surface}, (Carrier S → Vec 4) → ℤ
  /-- Smooth isotopy relation between smooth embeddings `f₀, f₁ : S → ℝ^m` (totalized off
  embeddings; reflexivity holds trivially by equality). -/
  SmoothIsotopic : ∀ {S : Surface} {m : ℕ}, (Carrier S → Vec m) → (Carrier S → Vec m) → Prop
  smoothIsotopic_refl : ∀ {S : Surface} {m : ℕ} (f : Carrier S → Vec m),
    SmoothIsotopic f f
  smoothIsotopic_trans : ∀ {S : Surface} {m : ℕ} {f₀ f₁ f₂ : Carrier S → Vec m},
    SmoothIsotopic f₀ f₁ → SmoothIsotopic f₁ f₂ → SmoothIsotopic f₀ f₂
  /-- Smooth isotopy of lifted embeddings `(F_t, u)` keeping the extra coordinates `u` fixed
  (totalized off embedded lifts). -/
  LiftIsotopicFixedU : ∀ {S : Surface} {k : ℕ},
    (Carrier S → Vec 4) → (Carrier S → Vec 4) → (Carrier S → Vec k) → Prop
  liftIsotopic_refl : ∀ {S : Surface} {k : ℕ} (F : Carrier S → Vec 4) (u : Carrier S → Vec k),
    LiftIsotopicFixedU F F u
  liftIsotopic_trans : ∀ {S : Surface} {k : ℕ} {F₀ F₁ F₂ : Carrier S → Vec 4}
    {u : Carrier S → Vec k},
    LiftIsotopicFixedU F₀ F₁ u → LiftIsotopicFixedU F₁ F₂ u → LiftIsotopicFixedU F₀ F₂ u
  /-- A fixed-`u` lift isotopy induces a smooth isotopy of the lifted embeddings `(F, u)`. -/
  liftIsotopic_to_smoothIsotopic : ∀ {S : Surface} {k : ℕ} {F₀ F₁ : Carrier S → Vec 4}
    {u : Carrier S → Vec k},
    LiftIsotopicFixedU F₀ F₁ u → SmoothIsotopic (liftMap F₀ u) (liftMap F₁ u)
  /-- Residual metric `g - du · du` (totalized into `Metric S`; geometrically meaningful when
  `du · du < g`, i.e., `u` is constant or part of a strictly short lift `(F₀, u)` for `g`). -/
  residualMetric : ∀ {S : Surface} {k : ℕ}, Metric S → (Carrier S → Vec k) → Metric S
  /-- Constant extra coordinates have zero differential, so `g - d(const)·d(const) = g`. -/
  residualMetric_const : ∀ {S : Surface} {k : ℕ} (g : Metric S) (c : Vec k),
    residualMetric g (fun _ : Carrier S => c) = g
  /-- Strict shortness of `(F, u)` for `g` implies `γ(F) < g - du · du`. -/
  short_lift_residual : ∀ {S : Surface} {k : ℕ} {g : Metric S}
    {F : Carrier S → Vec 4} {u : Carrier S → Vec k},
    IsImmersion F → IsStrictlyShort g (liftMap F u) →
      metricLt (pullbackMetric F) (residualMetric g u)
  /-- Guarded residual pullback rule: when `u` is smooth and has a valid residual metric `g - du · du`
  (either `u` is constant or some immersive `F₀` makes `(F₀, u)` strictly short for `g`), an
  immersion `F'` with `γ(F') = g - du · du` yields `(F', u)` with pullback metric `g`. -/
  pullback_lift_of_residual : ∀ {S : Surface} {k : ℕ} {g : Metric S}
    {F' : Carrier S → Vec 4} {u : Carrier S → Vec k},
    IsImmersion F' → IsSmoothMap u →
    ((∃ F₀ : Carrier S → Vec 4, IsImmersion F₀ ∧ IsStrictlyShort g (liftMap F₀ u)) ∨
     (∃ c : Vec k, u = fun _ => c)) →
    pullbackMetric F' = residualMetric g u →
      pullbackMetric (liftMap F' u) = g
  /-- Lifting `(F', u)` where `F'` is an immersion and `u` is smooth is an immersion. -/
  immersion_lift : ∀ {S : Surface} {k : ℕ} {F' : Carrier S → Vec 4} {u : Carrier S → Vec k},
    IsImmersion F' → IsSmoothMap u → IsImmersion (liftMap F' u)
  /-- Padding an immersion `S → ℝ^m` (`m ≤ 4`) with zeros gives an isometric immersion in `ℝ^4`. -/
  pad_to_R4 : ∀ {S : Surface} {m : ℕ}, m ≤ 4 → ∀ {g : Metric S}
    (f : Carrier S → Vec m),
    IsImmersion f → @Topology.IsEmbedding (Carrier S) (Vec m) (topSpace S) inferInstance f →
    pullbackMetric f = g →
      ∃ f4 : Carrier S → Vec 4,
        IsImmersion f4 ∧ @Topology.IsEmbedding (Carrier S) (Vec 4) (topSpace S) inferInstance f4 ∧
        pullbackMetric f4 = g
  /-- Distinguished closed surface predicates (classification of closed surfaces). -/
  isRP2 : Surface → Prop
  isSphere : Surface → Prop
  isTorus : Surface → Prop
  isKleinBottle : Surface → Prop
  /-- Euler characteristic of a closed surface. -/
  eulerChar : Surface → ℤ

namespace SurfaceTheory

variable (T : SurfaceTheory)

/-- Smooth embedding: an immersion that is also a topological embedding (homeomorphism onto its
image, using Mathlib's `Topology.IsEmbedding`). Strictly stronger than `IsImmersion`. -/
def IsSmoothEmbedding {S : T.Surface} {m : ℕ} (f : T.Carrier S → Vec m) : Prop :=
  T.IsImmersion f ∧ @Topology.IsEmbedding (T.Carrier S) (Vec m) (T.topSpace S) inferInstance f

/-- Smooth isometric immersion (`f^* δ_m = g`, self-intersections permitted — OAI scope). -/
def IsIsometricImmersion {S : T.Surface} {m : ℕ} (g : T.Metric S)
    (f : T.Carrier S → Vec m) : Prop :=
  T.IsImmersion f ∧ T.pullbackMetric f = g

/-- Smooth isometric embedding (`f^* δ_m = g` and `Topology.IsEmbedding f` — this paper's
embedding scope). -/
def IsIsometricEmbedding {S : T.Surface} {m : ℕ} (g : T.Metric S)
    (f : T.Carrier S → Vec m) : Prop :=
  T.IsSmoothEmbedding f ∧ T.pullbackMetric f = g

/-- Proper map into `ℝ^m` (using Mathlib's `IsProperMap`). -/
def IsProperVecMap {S : T.Surface} {m : ℕ} (f : T.Carrier S → Vec m) : Prop :=
  @IsProperMap (T.Carrier S) (Vec m) (T.topSpace S) inferInstance f

/-- Continuous positive error tolerance `η : S → (0, ∞)`. -/
def IsPositiveTolerance {S : T.Surface} (η : T.Carrier S → ℝ) : Prop :=
  @Continuous (T.Carrier S) ℝ (T.topSpace S) inferInstance η ∧ ∀ p, 0 < η p

/-- Negative Gaussian curvature at some point `p ∈ S`. -/
def HasNegCurvSomewhere {S : T.Surface} (g : T.Metric S) : Prop :=
  ∃ p : T.Carrier S, T.gaussCurv g p < 0

/-- Strictly positive Gaussian curvature everywhere on `S`. -/
def HasPosCurvEverywhere {S : T.Surface} (g : T.Metric S) : Prop :=
  ∀ p : T.Carrier S, 0 < T.gaussCurv g p

/-- Bounded smooth isometric embedding in `ℝ^4` extending to a topological embedding of the
one-point compactification `OnePoint (Carrier S)`. -/
def IsBoundedOnePointIsoEmbed {S : T.Surface} (g : T.Metric S)
    (f : T.Carrier S → Vec 4) : Prop :=
  T.IsIsometricEmbedding g f ∧ IsBoundedMap f ∧
    @ExtendsToOnePointEmbedding (T.Carrier S) (T.topSpace S) f

/-- Lift `(F, u)` is a smooth embedding. -/
def IsEmbeddedLift {S : T.Surface} {k : ℕ}
    (F : T.Carrier S → Vec 4) (u : T.Carrier S → Vec k) : Prop :=
  T.IsSmoothEmbedding (liftMap F u)

/-- `liftMap F zeroExtra` equals `F` (since `4 + 0 = 4` and `Fin.append` with `Vec 0` is `F`). -/
theorem liftMap_zeroExtra_eq {S : T.Surface} (F : T.Carrier S → Vec 4) :
    liftMap F (zeroExtra : T.Carrier S → Vec 0) = F := by
  funext p i
  simp only [liftMap, Fin.append, Fin.addCases]
  split_ifs with h
  · rfl
  · exact absurd i.isLt h

end SurfaceTheory

end SurfaceEmbed5D
