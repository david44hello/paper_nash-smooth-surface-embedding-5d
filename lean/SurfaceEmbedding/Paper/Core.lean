-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All
public import SurfaceEmbedding.Paper.EulerNumber
public import SurfaceEmbedding.Paper.Decomposition
public import SurfaceEmbedding.Paper.LocalNegative

@[expose] public section

/-!
# The intermediate results for Proposition 3.1

The proof changes the map near finitely many centres with negative curvature. Around each centre there is a
small disk on which the metric is exact in the middle and has a prescribed deficit on an annulus. A finite
list of fixed disks lies in the annulus. Then a second list of disks takes care of the rest of the deficit.

Every statement is a proposition over real surfaces, or over the plane.
-/

namespace SurfaceEmbedding.Paper

open Set Topology Manifold Filter Asymptotics
open scoped Manifold ContDiff

universe u

section PlaneObjects

/-- The rotated vector `(-y, x)`. At `x ≠ 0` it spans the angular direction. -/
noncomputable def rot (x : E 2) : E 2 := WithLp.toLp 2 ![-x 1, x 0]

/-- The plane as the first two coordinates of `ℝ⁴`. -/
noncomputable def incl (v : E 2) : E 4 := WithLp.toLp 2 ![v 0, v 1, 0, 0]

/-- The projection of `ℝ⁴` to the first two coordinates. -/
noncomputable def firstTwo (y : E 4) : E 2 := WithLp.toLp 2 ![y 0, y 1]

/-- The vector `v` makes a small angle, measured by `θ`, with the angular direction at `x`. -/
def NearAngular (θ : ℝ) (x v : E 2) : Prop := |inner ℝ v x| ≤ θ * ‖v‖ * ‖x‖

end PlaneObjects

section CurvatureAndLift

/-- The Gaussian curvature may be computed in every chart. -/
def CurvatureInvariance : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] (g : Met M),
    ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, ∀ p ∈ φ.source, gaussK g p = curvLocal (metMat g φ) (φ p)

/-- The second fundamental form may be computed in every chart. If `F` is `y + A Φ` in the chart `φ`, with a
linear isometry `A` of `ℝ⁴` and an immersion `Φ`, then `B_F` is `A B_Φ` on the coordinate vectors. -/
def SecondFormTransfer : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] (F : M → E 4)
    (φ : OpenPartialHomeomorph M (E 2)) (B : Set (E 2)) (Φ : E 2 → E 4) (A : E 4 ≃ₗᵢ[ℝ] E 4) (y : E 4),
    φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M → IsOpen B → B ⊆ φ.target → ContDiffOn ℝ ∞ Φ B →
    (∀ x ∈ B, Function.Injective (fderiv ℝ Φ x)) → (∀ x ∈ B, F (φ.symm x) = y + A (Φ x)) →
    ∀ q ∈ φ.symm '' B, ∀ v w : E 2, secondForm F q v w =
      A (secondForm Φ (φ q) (mfderiv (𝓡 2) (𝓡 2) φ q v) (mfderiv (𝓡 2) (𝓡 2) φ q w))

/-- A change of the map inside a convex coordinate ball keeps the lift embedded, if a fixed linear
projection of the derivative has positive symmetric part on the ball before and after the change, and if the
change is small. The bound `ε` is chosen before the new map. -/
def MonotoneModification : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] (F : M → E 4) (k : ℕ) (u : M → E k)
    (φ : OpenPartialHomeomorph M (E 2)) (A : E 4 →L[ℝ] E 2) (ρ ρ' : ℝ), Smooth u → LiftEmb u F →
    φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M → 0 < ρ' → ρ' < ρ → Metric.closedBall 0 ρ ⊆ φ.target →
    (∀ x ∈ Metric.ball (0 : E 2) ρ, ∀ v : E 2, v ≠ 0 →
      0 < inner ℝ v (A (fderiv ℝ (F ∘ φ.symm) x v))) →
    ∃ ε > 0, ∀ F' : M → E 4, Smooth F' → (∀ q ∉ φ.symm '' Metric.closedBall 0 ρ', F' q = F q) →
      (∀ q, dist (F' q) (F q) < ε) →
      (∀ x ∈ Metric.ball (0 : E 2) ρ, ∀ v : E 2, v ≠ 0 →
        0 < inner ℝ v (A (fderiv ℝ (F' ∘ φ.symm) x v))) →
      LiftEmb u F' ∧ LiftIsotopic u F F'

end CurvatureAndLift

section Local

/-- The map can be made equal to a contracted linear isometry near a centre, in normal coordinates. It stays
strictly short on the coordinate ball. The matrix of the frame has determinant one. -/
def LinearPatch : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] (g : Met M) (F : M → E 4) (k : ℕ) (u : M → E k)
    (φ : OpenPartialHomeomorph M (E 2)) (p : M) (R : ℝ), Smooth u → LiftEmb u F →
    IsNormalChart g φ p R →
    (∀ q ∈ φ.symm '' Metric.ball 0 R, ∀ v : TangentSpace (𝓡 2) q, v ≠ 0 →
      gam F q v v < g.inner q v v) →
    ∀ ε > 0, ∃ (F' : M → E 4) (σ r : ℝ) (A : E 4 ≃ₗᵢ[ℝ] E 4), 0 < σ ∧ σ < 1 ∧ 0 < r ∧ r < R ∧
      LinearMap.det (A.toLinearEquiv : E 4 →ₗ[ℝ] E 4) = 1 ∧ LiftEmb u F' ∧ LiftIsotopic u F F' ∧
      (∀ q, dist (F' q) (F q) < ε) ∧ (∀ q ∉ φ.symm '' Metric.closedBall 0 (R / 2), F' q = F q) ∧
      (∀ q ∈ φ.symm '' Metric.ball 0 R, ∀ v : TangentSpace (𝓡 2) q, v ≠ 0 →
        gam F' q v v < g.inner q v v) ∧
      ∀ x ∈ Metric.closedBall (0 : E 2) r, F' (φ.symm x) = F p + A (incl (σ • x))

/-- The radial compression, in normal coordinates. Let `J δ` be a smooth family of maps that starts at `I`,
with the standard first derivative at the centre, and that induces the metric `(1 - δ) G` off the ball of
radius `b₀`. For small `δ > 0` a map `Φ` equals `J δ` on this ball and `x ↦ (σ x, 0)` off a larger small ball,
it is strictly short between the two spheres, and its first two components have a derivative with positive
symmetric part. The radii are chosen before the family `J`. -/
def Compression : Prop :=
  ∀ (R r σ ρ : ℝ) (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (I : E 2 → E 4), IsNormalMat R G → 0 < σ →
    σ < 1 → 0 < r → r ≤ R → 0 < ρ → ContDiffOn ℝ ∞ I (Metric.ball 0 r) → I 0 = 0 →
    (∀ v, fderiv ℝ I 0 v = incl v) →
    ∃ b₀ b₁ : ℝ, 0 < b₀ ∧ b₀ < b₁ ∧ b₁ < r ∧ b₁ < ρ ∧
      ∀ (δ₀ : ℝ) (J : ℝ → E 2 → E 4), 0 < δ₀ →
        ContDiffOn ℝ ∞ (fun z : ℝ × E 2 => J z.1 z.2) (Ioo (-δ₀) δ₀ ×ˢ Metric.ball 0 r) →
        (∀ x ∈ Metric.ball (0 : E 2) r, J 0 x = I x) →
        (∀ δ ∈ Ioo (-δ₀) δ₀, J δ 0 = 0 ∧ ∀ v, fderiv ℝ (J δ) 0 v = incl v) →
        (∀ δ ∈ Ioo (-δ₀) δ₀, ∀ x ∈ Metric.ball (0 : E 2) r, b₀ ≤ ‖x‖ →
          inducedMat (J δ) x = (1 - δ) • G x) →
        ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∃ Φ : E 2 → E 4, ContDiff ℝ ∞ Φ ∧
          (∀ x ∈ Metric.closedBall (0 : E 2) b₀, Φ x = J δ x) ∧
          (∀ x, b₁ ≤ ‖x‖ → Φ x = incl (σ • x)) ∧
          (∀ x, b₀ ≤ ‖x‖ → ‖x‖ ≤ b₁ → (G x - inducedMat Φ x).PosDef) ∧
          (∀ x, ‖Φ x‖ ≤ 2 * ‖x‖) ∧
          ∀ x v : E 2, v ≠ 0 → 0 < inner ℝ v (firstTwo (fderiv ℝ Φ x v))

/-- The tests for the second fundamental form near the centre of a map with the prescribed quadratic form.
On a small ball the normal field `B(rot x, rot x)` has the only zero `x = 0`. It has the leading part
`κ (y² - x², -2 s x y)`. For two directions close to the angular one the pure vectors pair positively with
this field, and the crossing test holds. The radius and the angle are chosen before the family `J`. The tests
hold for all small parameters of a family that starts at `I` and keeps its value and its first two derivatives
at the centre. -/
def AngularTests : Prop :=
  ∀ (r κ s : ℝ) (I : E 2 → E 4), 0 < r → 0 < κ → (s = 1 ∨ s = -1) →
    ContDiffOn ℝ ∞ I (Metric.ball 0 r) → CenterJet κ s I →
    ∃ a > 0, a < r ∧ ∃ θ > 0, ∀ (δ₀ : ℝ) (J : ℝ → E 2 → E 4), 0 < δ₀ →
      ContDiffOn ℝ ∞ (fun z : ℝ × E 2 => J z.1 z.2) (Ioo (-δ₀) δ₀ ×ˢ Metric.ball 0 r) →
      (∀ x ∈ Metric.ball (0 : E 2) r, J 0 x = I x) → (∀ δ ∈ Ioo (-δ₀) δ₀, CenterJet κ s (J δ)) →
      ∃ δ₁ > 0, δ₁ ≤ δ₀ ∧ ∀ δ ∈ Ioo 0 δ₁,
        (∀ x ∈ Metric.ball (0 : E 2) a, Function.Injective (fderiv ℝ (J δ) x) ∧
          ∃ v w : E 2, secondForm (J δ) x v w ≠ 0) ∧
        (∀ x ∈ Metric.ball (0 : E 2) a, x ≠ 0 → secondForm (J δ) x (rot x) (rot x) ≠ 0 ∧
          ∀ v w : E 2, v ≠ 0 → w ≠ 0 → NearAngular θ x v → NearAngular θ x w →
            0 < inner ℝ (secondForm (J δ) x v v) (secondForm (J δ) x (rot x) (rot x)) ∧
              0 < crossTest (J δ) x v w) ∧
        (fun x : E 2 => secondForm (J δ) x (rot x) (rot x) -
          WithLp.toLp 2 ![0, 0, κ * (x 1 ^ 2 - x 0 ^ 2), -(2 * κ * s * (x 0 * x 1))]) =o[𝓝 0]
            fun x => ‖x‖ ^ 2

end Local

section Lists

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- On each later circle in the closed disk `i` the coordinate `x_i` has a nonzero derivative along the
field of the later disk, except at finitely many points. -/
def FieldsFinite {ι : Type} [LinearOrder ι] (d : ι → CoordDisk M) : Prop :=
  ∀ i j, i < j → {p ∈ (d j).circle ∩ (d i).closedDisk | (d i).dxL p ((d j).Y p) = 0}.Finite

/-- Two lists of disks, the first before the second. -/
def concat {ι κ : Type} (d : ι → CoordDisk M) (d' : κ → CoordDisk M) : ι ⊕ₗ κ → CoordDisk M :=
  fun i => Sum.elim d d' (ofLex i)

/-- `d` is the disk of radius `ρ` around `c` in the chart `φ`. With `w = x - c` its first coordinate is the
phase `α·w + L |w|² / 2`, and its second coordinate is the linear function `β₀ w₁ - β₁ w₀`. -/
structure IsPhaseDisk (φ : OpenPartialHomeomorph M (E 2)) (c α β : E 2) (L ρ : ℝ) (d : CoordDisk M) :
    Prop where
  round : d.round = φ
  center : d.center = c
  radius : d.radius = ρ
  source : d.coord.source ⊆ φ.source
  coord : ∀ p ∈ d.coord.source, d.coord p = WithLp.toLp 2
    ![α 0 * (φ p 0 - c 0) + α 1 * (φ p 1 - c 1) +
        L / 2 * ((φ p 0 - c 0) ^ 2 + (φ p 1 - c 1) ^ 2),
      β 0 * (φ p 1 - c 1) - β 1 * (φ p 0 - c 0)]

/-- General position. Arbitrarily small changes of the centres, the radii and the linear parts of finitely
many disks with quadratic phases give a list in the required position, together with a given finite list that
comes first and is already in this position. The phases have no critical points on their disks. -/
def GenericPosition : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] (ι : Type) [Fintype ι] [LinearOrder ι] (d : ι → CoordDisk M) (N : ℕ)
    (φ : Fin N → OpenPartialHomeomorph M (E 2)) (c α : Fin N → E 2) (L ρ : Fin N → ℝ),
    Position d → FieldsFinite d →
    (∀ i, φ i ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M ∧ 0 < ρ i ∧ 0 ≤ L i ∧ L i * ρ i < ‖α i‖ ∧
      Metric.closedBall (c i) (ρ i) ⊆ (φ i).target) →
    ∀ ε > 0, ∃ (c' α' : Fin N → E 2) (ρ' : Fin N → ℝ) (d' : Fin N → CoordDisk M),
      (∀ i, dist (c' i) (c i) < ε ∧ dist (α' i) (α i) < ε ∧ |ρ' i - ρ i| < ε ∧
        IsPhaseDisk (φ i) (c' i) (α' i) (α i) (L i) (ρ' i) (d' i)) ∧
      Position (concat d d') ∧ FieldsFinite (concat d d')

/-- Lemma 2.4 on a closed surface, for a list that comes after a given finite list which satisfies `Position` and
`FieldsFinite`. The position conditions hold for both lists together. -/
def Lemma24Rel : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] (ι : Type) [Fintype ι] [LinearOrder ι]
    (d : ι → CoordDisk M) (γ h : Ten M) (ψ : M → ℝ) (𝒰 : Set (Set M)), Position d → FieldsFinite d →
    IsSmoothSym γ → IsPos γ → IsSmoothSym h → IsPos h → ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ψ → (∀ p, 0 ≤ ψ p) →
    (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    ∃ (N : ℕ) (d' : Fin N → CoordDisk M) (b : Fin N → M → ℝ)
      (lam : Fin N → E 2 → Matrix (Fin 2) (Fin 2) ℝ),
      IsDecomposition γ h (fun p => ψ p • h p) d' b lam ∧ (∀ i, ∃ U ∈ 𝒰, (d' i).closedDisk ⊆ U) ∧
        Position (concat d d')

/-- A finite list of fixed disks with bump functions. At each point of `U` the squares `dx_i²` of the disks
that contain the point span the symmetric forms. -/
structure FixedList {ι : Type} [Fintype ι] [LinearOrder ι] (d : ι → CoordDisk M) (b : ι → M → ℝ)
    (U : Set M) : Prop where
  position : Position d
  fields : FieldsFinite d
  smooth_b : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (b i)
  pos_b : ∀ i, ∀ p ∈ (d i).carrier, 0 < b i p
  zero_b : ∀ i, ∀ p ∉ (d i).carrier, b i p = 0
  spanning : ∀ p ∈ U, ∀ T : TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
    (∀ v w, T v w = T w v) → ∃ c : ι → ℝ, (∀ i, p ∉ (d i).carrier → c i = 0) ∧
      T = ∑ i, c i • ((d i).dxL p).smulRight ((d i).dxL p)

/-- A smooth right inverse for the fixed list on a compact part `K` of `U`: every symmetric tensor is the sum
of the terms `b_i² μ_i(T) dx_i²` on `K`. The linear forms `μ_i` have the same shape as in Lemma 2.4. -/
def FixedInverse : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] (ι : Type) [Fintype ι] [LinearOrder ι] (d : ι → CoordDisk M)
    (b : ι → M → ℝ) (U K : Set M), FixedList d b U → IsOpen U → IsCompact K → K ⊆ U →
    ∃ μ : ι → E 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i, ∃ O : Set (E 2), IsOpen O ∧ (d i).coord '' (d i).closedDisk ⊆ O ∧
        ∀ j k, ContDiffOn ℝ ∞ (fun x => μ i x j k) O) ∧
      ∀ T : Ten M, (∀ p v w, T p v w = T p w v) → ∀ q ∈ K,
        T q = (∑ i, diskOp (d i) (b i) (μ i) T) q

/-- The fixed disks in a small annulus around a centre, in normal coordinates. The Hessians of the
phases are positive and their fields are almost angular. (In the proof all phases are small changes of `r² / 2`.) The function `ψ` vanishes
inside, is one outside, and becomes positive inside `U`. -/
def AnnulusDisks : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] (g : Met M) (φ : OpenPartialHomeomorph M (E 2)) (p : M)
    (R a θ : ℝ), IsNormalChart g φ p R → 0 < a → a ≤ R → 0 < θ →
    ∃ (r₀ r₁ : ℝ) (N : ℕ) (d : Fin N → CoordDisk M) (b : Fin N → M → ℝ) (ψ : M → ℝ) (U : Set M),
      0 < r₀ ∧ r₀ < r₁ ∧ r₁ < a ∧ FixedList d b U ∧
      (∀ i, (d i).closedDisk ⊆ φ.symm '' {x | r₀ < ‖x‖ ∧ ‖x‖ < r₁}) ∧
      (∀ i, ∀ q ∈ (d i).closedDisk, 0 < (d i).hess (fun q => g.inner q) q ∧
        NearAngular θ (φ q) (mfderiv (𝓡 2) (𝓡 2) φ q ((d i).Y q))) ∧
      IsOpen U ∧ U ⊆ φ.symm '' {x | r₀ < ‖x‖ ∧ ‖x‖ < r₁} ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ψ ∧
      (∀ q, 0 ≤ ψ q) ∧ (∀ q ∈ φ.symm '' Metric.closedBall 0 r₀, ψ q = 0) ∧
      (∀ q ∉ φ.symm '' Metric.ball 0 r₁, ψ q = 1) ∧
      closure {q | ψ q ≠ 0} ⊆ {q | ψ q ≠ 0} ∪ U

end Lists

section Centres

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The field `τ` has at `p` a zero of second order, and its leading part is the quadratic field
`κ (y² - x², -2 s x y)` in a normal frame that is paired with the coordinates by the orientation
of `ℝ⁴`. It is used for smooth normal fields and `s = 1` or `s = -1`. Then a small change gives two simple
zeros of index `s`. -/
def QuadZero (F τ : M → E 4) (p : M) (s : ℝ) : Prop :=
  ∃ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, p ∈ φ.source ∧ φ p = 0 ∧ ∃ κ > (0 : ℝ), ∃ ν₁ ν₂ : E 4,
    ν₁ ∈ normalSpace F p ∧ ν₂ ∈ normalSpace F p ∧ ‖ν₁‖ = 1 ∧ ‖ν₂‖ = 1 ∧ inner ℝ ν₁ ν₂ = 0 ∧
    0 < Matrix.det (Matrix.of fun i j : Fin 4 =>
      (![fderiv ℝ (F ∘ φ.symm) 0 (e 0), fderiv ℝ (F ∘ φ.symm) 0 (e 1), ν₁, ν₂] i) j) ∧
    (fun x : E 2 => τ (φ.symm x) -
      κ • ((x 1 ^ 2 - x 0 ^ 2) • ν₁ - (2 * s * (x 0 * x 1)) • ν₂)) =o[𝓝 0] fun x => ‖x‖ ^ 2

variable [IsManifold (𝓡 2) ∞ M]

/-- The situation around one centre `p` after the change of the map, on the open set `W`. The fixed disks and
the overlap set `U` lie in the disk `D`. On `W` the deficit is the sum of the fixed tensors and `ψ h`. On `D`
the field `τ` has the only zero `p`, and the pure vectors of the fixed disks on their circles pair
positively with `τ`. -/
structure CoreAt (g : Met M) (F : M → E 4) (s : ℝ) (p : M) (W : Set M) (D : CoordDisk M) {N : ℕ}
    (d : Fin N → CoordDisk M) (b : Fin N → M → ℝ) (ψ : M → ℝ) (h : Ten M) (U V : Set M)
    (τ : M → E 4) : Prop where
  center : p ∈ D.carrier
  disk_subset : D.closedDisk ⊆ W
  list : FixedList d b U
  list_subset : ∀ i, (d i).closedDisk ⊆ D.carrier
  center_list : ∀ i, p ∉ (d i).closedDisk
  isOpen_U : IsOpen U
  U_subset : U ⊆ D.carrier
  center_U : p ∉ U
  smooth_ψ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ψ
  nonneg_ψ : ∀ q, 0 ≤ ψ q
  center_ψ : ψ p = 0
  one_ψ : ∀ q ∉ D.carrier, ψ q = 1
  overlap : closure {q | ψ q ≠ 0} ⊆ {q | ψ q ≠ 0} ∪ U
  smooth_h : IsSmoothSym h
  pos_h : ∀ q ∈ W, ∀ v : TangentSpace (𝓡 2) q, v ≠ 0 → 0 < h q v v
  metric : ∀ q ∈ W, g.inner q = (gam F + ∑ i, (d i).sq fun q => b i q ^ 2) q + ψ q • h q
  hess : ∀ i, ∀ q ∈ (d i).closedDisk,
    0 < (d i).hess (gam F + ∑ j with j < i, (d j).sq fun q => b j q ^ 2) q
  isOpen_V : IsOpen V
  disk_subset_V : D.closedDisk ⊆ V
  V_subset : V ⊆ W
  normal : IsNormalOn F τ V
  ne_zero : ∀ q ∈ V, q ≠ p → τ q ≠ 0
  quad : QuadZero F τ p s
  nonzero : NonzeroOn F D.carrier
  pairing : ∀ i, ∀ q ∈ (d i).circle, 0 < inner ℝ (secondForm F q ((d i).Y q) ((d i).Y q)) (τ q)
  cross : ∀ i j, i ≠ j → ∀ q ∈ (d i).circle ∩ (d j).circle,
    0 < crossTest F q ((d i).Y q) ((d j).Y q)

/-- The situation on the whole surface before the second list is chosen. The normal `n` is defined off the
finite set `P` of centres. On the open set `O` the conditions (2.1) and (2.2) hold for the fixed disks,
with positive pairings on all arcs. Off `O` the function `ψ` is positive or the point lies in the overlap
set `U`. -/
structure IsCore (g : Met M) (F n : M → E 4) (P : Set M) {ι : Type} [Fintype ι] [LinearOrder ι]
    (d : ι → CoordDisk M) (b : ι → M → ℝ) (ψ : M → ℝ) (h : Ten M) (U O : Set M) : Prop where
  finite : P.Finite
  list : FixedList d b U
  disjoint : ∀ i, Disjoint P (d i).closedDisk
  isOpen_U : IsOpen U
  smooth_ψ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ψ
  nonneg_ψ : ∀ q, 0 ≤ ψ q
  overlap : closure {q | ψ q ≠ 0} ⊆ {q | ψ q ≠ 0} ∪ U
  centers_ψ : ∀ p ∈ P, ψ p = 0
  centers_U : ∀ p ∈ P, p ∉ U
  smooth_h : IsSmoothSym h
  pos_h : IsPos h
  metric : ∀ q, g.inner q = (gam F + ∑ i, (d i).sq fun q => b i q ^ 2) q + ψ q • h q
  hess : ∀ i, ∀ q ∈ (d i).closedDisk,
    0 < (d i).hess (gam F + ∑ j with j < i, (d j).sq fun q => b j q ^ 2) q
  normal : IsUnitNormalOn F n Pᶜ
  isOpen_O : IsOpen O
  cover : ∀ q, ψ q = 0 → q ∉ U → q ∈ O
  nonzero : NonzeroOn F O
  boundary : BoundaryOn F n d O
  pairing : ∀ i, ∀ q ∈ (d i).circle ∩ O,
    0 < inner ℝ (secondForm F q ((d i).Y q) ((d i).Y q)) (n q)

end Centres

section Steps

/-- The change of the map near one centre with negative curvature. The map is strictly short on `W`, changes
only on a closed set `K` inside `W`, and gets the data of `CoreAt` with index `s = ± 1`. -/
def LocalCore : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] (g : Met M) (F : M → E 4) (k : ℕ) (u : M → E k)
    (s : ℝ) (p : M) (W : Set M), Smooth u → LiftEmb u F → IsOpen W → p ∈ W →
    (∀ q ∈ W, ∀ v : TangentSpace (𝓡 2) q, v ≠ 0 → gam F q v v < g.inner q v v) →
    gaussK g p < 0 → (s = 1 ∨ s = -1) →
    ∀ ε > 0, ∃ F' : M → E 4, LiftEmb u F' ∧ LiftIsotopic u F F' ∧ (∀ q, dist (F' q) (F q) < ε) ∧
      (∃ K ⊆ W, IsClosed K ∧ ∀ q ∉ K, F' q = F q) ∧
      ∃ (D : CoordDisk M) (N : ℕ) (d : Fin N → CoordDisk M) (b : Fin N → M → ℝ) (ψ : M → ℝ)
        (h : Ten M) (U V : Set M) (τ : M → E 4), CoreAt g F' s p W D d b ψ h U V τ

/-- The index criterion for the centres. If the normal Euler number is `2 s m` and there are `m` centres with
quadratic zeros of sign `s`, then the directions of the given fields on the disks extend to a unit normal off
the centres. -/
def CentreNormal : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] (F : M → E 4) (s : ℤ) (m : ℕ)
    (c : Fin m → M) (D : Fin m → CoordDisk M) (V : Fin m → Set M) (τ : Fin m → M → E 4), Imm F →
    (s = 1 ∨ s = -1) → HasNormalEuler F (2 * s * m) →
    (∀ i j, i ≠ j → Disjoint (D i).closedDisk (D j).closedDisk) →
    (∀ i, c i ∈ (D i).carrier ∧ IsOpen (V i) ∧ (D i).closedDisk ⊆ V i ∧ IsNormalOn F (τ i) (V i) ∧
      (∀ q ∈ V i, q ≠ c i → τ i q ≠ 0) ∧ QuadZero F (τ i) (c i) s) →
    ∃ n : M → E 4, IsUnitNormalOn F n (range c)ᶜ ∧
      ∀ i, ∀ q ∈ (D i).closedDisk, q ≠ c i → n q = ‖τ i q‖⁻¹ • τ i q

/-- The second list, the correction of the coefficients, the preparation of the boundary jets and the exact
corrections, from the situation of `IsCore`. -/
def CoreJoin : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] (g : Met M) (F n : M → E 4) (k : ℕ) (u : M → E k)
    (P : Set M) (ι : Type) [Fintype ι] [LinearOrder ι] (d : ι → CoordDisk M) (b : ι → M → ℝ)
    (ψ : M → ℝ) (h : Ten M) (U O : Set M), Smooth u → LiftEmb u F → IsCore g F n P d b ψ h U O →
    ∀ ε > 0, ∃ f : M → E 4, LiftEmb u f ∧ Iso g f ∧ (∀ q, dist (f q) (F q) < ε) ∧ LiftIsotopic u F f

end Steps

end SurfaceEmbedding.Paper
