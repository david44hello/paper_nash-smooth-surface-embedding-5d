-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import Mathlib.LinearAlgebra.FreeModule.Determinant
public import Mathlib.Order.Sigma
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Tactic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Smooth isometric embeddings of surfaces in dimensions four and five

The compared statements of *Nash's Minimum Dimension to Embed Every Smooth Surface Without Stretching Equals 5*
by Dave Goel: Theorems 1.1 and 1.2, Corollary 1.3, and the classical obstruction for the projective plane. The
file imports Mathlib only.

* First come the definitions: Riemannian surfaces, isometric embeddings, the Gaussian curvature, the normal Euler
  number and isotopy.
* Then come twelve named results from the literature, with their sources. They are not proved here or in the
  library. Each is a proposition that the theorems take as a hypothesis.
* Then come the propositions that say what the theorems state, and five theorems with open proofs. The library
  `SurfaceEmbedding` proves them.
-/

@[expose] public section

/-!
# Riemannian surfaces and their maps into Euclidean space

A surface is a Hausdorff, second countable smooth manifold `M` modelled on `ℝ²`, without boundary.
All notions below are the usual ones, written with the derivative `mfderiv` of Mathlib and, for
quantities with second derivatives, in the preferred chart at the point.
-/

namespace SurfaceEmbedding

open Set Topology Bundle Manifold
open scoped Manifold ContDiff ENNReal

/-- Euclidean space of dimension `n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The standard basis vectors of `ℝ²`. -/
noncomputable def e (i : Fin 2) : E 2 := EuclideanSpace.single i 1

section Metric

/-- Smooth Riemannian metrics on `M`. -/
abbrev Met (M : Type*) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] :=
  ContMDiffRiemannianMetric (𝓡 2) ∞ (E 2) (fun p : M => TangentSpace (𝓡 2) p)

/-- `M` is open: no connected component is compact. -/
def IsOpenSurface (M : Type*) [TopologicalSpace M] : Prop :=
  ∀ p : M, ¬ IsCompact (connectedComponent p)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- Smooth maps into Euclidean space. -/
def Smooth {n : ℕ} (f : M → E n) : Prop := ContMDiff (𝓡 2) (𝓡 n) ∞ f

/-- The derivative of a map into Euclidean space. -/
noncomputable def dmap {n : ℕ} (f : M → E n) (p : M) : TangentSpace (𝓡 2) p →L[ℝ] E n :=
  mfderiv (𝓡 2) (𝓡 n) f p

/-- Smooth immersions into Euclidean space. -/
def Imm {n : ℕ} (f : M → E n) : Prop := Smooth f ∧ ∀ p, Function.Injective (dmap f p)

/-- Smooth embeddings into Euclidean space. -/
def SmEmb {n : ℕ} (f : M → E n) : Prop := Imm f ∧ IsEmbedding f

/-- Two maps are joined by a smooth isotopy of embeddings. -/
def Isotopic {n : ℕ} (f₀ f₁ : M → E n) : Prop :=
  ∃ H : ℝ → M → E n,
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ (fun z : ℝ × M => H z.1 z.2) ∧
    H 0 = f₀ ∧ H 1 = f₁ ∧ ∀ t ∈ Icc (0 : ℝ) 1, SmEmb (H t)

variable [IsManifold (𝓡 2) ∞ M]

/-- Smooth strictly short maps: the metric minus the pullback of the Euclidean metric is positive definite. -/
def Short {n : ℕ} (g : Met M) (f : M → E n) : Prop :=
  Smooth f ∧ ∀ (p : M) (v : TangentSpace (𝓡 2) p), v ≠ 0 →
    inner ℝ (dmap f p v) (dmap f p v) < g.inner p v v

/-- Smooth isometric maps: the pullback of the Euclidean metric is the given metric. -/
def Iso {n : ℕ} (g : Met M) (f : M → E n) : Prop :=
  Smooth f ∧ ∀ (p : M) (v w : TangentSpace (𝓡 2) p),
    inner ℝ (dmap f p v) (dmap f p w) = g.inner p v w

/-- Smooth isometric embeddings. -/
def IsoEmb {n : ℕ} (g : Met M) (f : M → E n) : Prop := Iso g f ∧ IsEmbedding f

/-- The Riemannian distance of `g`. It is infinite between different components. -/
noncomputable def rdist (g : Met M) (p q : M) : ℝ≥0∞ :=
  letI : RiemannianBundle (fun p : M => TangentSpace (𝓡 2) p) := ⟨g.toRiemannianMetric⟩
  Manifold.riemannianEDist (𝓡 2) p q

/-- Distance-nonincreasing maps. -/
def Nonexp {n : ℕ} (g : Met M) (f : M → E n) : Prop := ∀ p q, edist (f p) (f q) ≤ rdist g p q

/-- Completeness of the Riemannian distance. -/
def IsComplete (g : Met M) : Prop :=
  ∀ a : ℕ → M, (∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, rdist g (a i) (a j) < ε) →
    ∃ p, Filter.Tendsto a Filter.atTop (𝓝 p)

end Metric

section Curvature

/-- Partial derivatives of functions on `ℝ²`. -/
noncomputable def pd (i : Fin 2) (φ : E 2 → ℝ) (x : E 2) : ℝ := fderiv ℝ φ x (e i)

/-- Christoffel symbols `Γᵏᵢⱼ` of the metric with matrix `G`. -/
noncomputable def christoffel (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (k i j : Fin 2) (x : E 2) : ℝ :=
  (1 / 2) * ∑ l, (G x)⁻¹ k l *
    (pd i (fun y => G y j l) x + pd j (fun y => G y i l) x - pd l (fun y => G y i j) x)

/-- Gaussian curvature `⟨R(∂₀, ∂₁)∂₁, ∂₀⟩ / det G` of the metric with matrix `G`. -/
noncomputable def curvLocal (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (x : E 2) : ℝ :=
  (∑ l, (pd 0 (christoffel G l 1 1) x - pd 1 (christoffel G l 0 1) x +
    ∑ m, (christoffel G m 1 1 x * christoffel G l 0 m x -
      christoffel G m 0 1 x * christoffel G l 1 m x)) * G x l 0) / (G x).det

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The coordinate field `∂ᵢ` of a chart, at the point with coordinates `x`. -/
noncomputable def coordVec (φ : OpenPartialHomeomorph M (E 2)) (i : Fin 2) (x : E 2) :
    TangentSpace (𝓡 2) (φ.symm x) :=
  mfderiv (𝓡 2) (𝓡 2) φ.symm x (e i)

variable [IsManifold (𝓡 2) ∞ M]

/-- The matrix of `g` in a chart. -/
noncomputable def metMat (g : Met M) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  .of fun i j => g.inner (φ.symm x) (coordVec φ i x) (coordVec φ j x)

/-- Gaussian curvature of `g`. -/
noncomputable def gaussK (g : Met M) (p : M) : ℝ :=
  curvLocal (metMat g (chartAt (E 2) p)) (chartAt (E 2) p p)

end Curvature

section SecondForm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The orthogonal complement of the image of the derivative. For an immersion it is the normal plane. -/
noncomputable def normalSpace (F : M → E 4) (p : M) : Submodule ℝ (E 4) :=
  (LinearMap.range (dmap F p).toLinearMap)ᗮ

/-- The second fundamental form, as a bilinear form on the coordinate vectors of a chart `φ`:
the normal part of the second derivative. -/
noncomputable def secondFormIn (F : M → E 4) (φ : OpenPartialHomeomorph M (E 2)) (p : M)
    (v w : E 2) : E 4 :=
  (normalSpace F p).starProjection (fderiv ℝ (fderiv ℝ (F ∘ φ.symm)) (φ p) v w)

/-- The second fundamental form `B_F`, in the preferred chart at the point. -/
noncomputable def secondForm (F : M → E 4) (p : M) (v w : E 2) : E 4 :=
  secondFormIn F (chartAt (E 2) p) p v w

/-- A smooth field on `U` that is orthogonal to the image of the derivative of `F`. For an immersion and an open
set `U` it is a smooth section of the normal bundle over `U`. -/
def IsNormalOn (F s : M → E 4) (U : Set M) : Prop :=
  ContMDiffOn (𝓡 2) (𝓡 4) ∞ s U ∧
    ∀ p ∈ U, ∀ v : TangentSpace (𝓡 2) p, inner ℝ (dmap F p v) (s p) = 0

/-- The local index of a normal field of an immersion at a nondegenerate zero. There the derivative of `s` takes
values in the normal plane, so this determinant is a positive multiple of the usual index determinant with
the tangent and normal orientations paired by the orientation of `ℝ⁴`. A change of the tangent basis
multiplies it by a square, so no orientation of `M` is needed. At a degenerate zero the value is `0`. -/
noncomputable def zeroIndex (F s : M → E 4) (p : M) : ℤ :=
  SignType.sign (Matrix.det (Matrix.of fun i j : Fin 4 =>
    (![dmap F p (e 0), dmap F p (e 1), dmap s p (e 0), dmap s p (e 1)] i) j))

/-- `k` is a normal Euler number of `F`: some normal field with nondegenerate zeros has `k` zeros, counted
with sign. For an immersion of a closed surface all such fields give the same number. This is a classical
fact, which is not proved here. -/
def HasNormalEuler (F : M → E 4) (k : ℤ) : Prop :=
  ∃ s, IsNormalOn F s univ ∧ {p | s p = 0}.Finite ∧ (∀ p, s p = 0 → zeroIndex F s p ≠ 0) ∧
    ∑ᶠ p ∈ {p | s p = 0}, zeroIndex F s p = k

end SecondForm

end SurfaceEmbedding

/-!
# Coordinate disks, jets and convergence with derivatives
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

/-- Partial derivatives of vector-valued functions on `ℝ²`. -/
noncomputable def pdv {n : ℕ} (i : Fin 2) (f : E 2 → E n) (x : E 2) : E n := fderiv ℝ f x (e i)

/-- The derivatives `(G₀, G₁, G₀₀, G₀₁, G₁₁)` of first and second order of a map on `ℝ²`. -/
noncomputable def jet (G : E 2 → E 4) (x : E 2) : Fin 5 → E 4 :=
  ![pdv 0 G x, pdv 1 G x, pdv 0 (pdv 0 G) x, pdv 0 (pdv 1 G) x, pdv 1 (pdv 1 G) x]

section

variable (M : Type*) [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- An open disk with compact closure and smooth boundary circle, together with coordinates
`(x, y)` on a neighbourhood of its closure. The disk is round in the chart `round`. The coordinates
`(x, y)` are the chart `coord`. -/
structure CoordDisk where
  round : OpenPartialHomeomorph M (E 2)
  coord : OpenPartialHomeomorph M (E 2)
  round_mem : round ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M
  coord_mem : coord ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M
  center : E 2
  radius : ℝ
  radius_pos : 0 < radius
  closedBall_subset : Metric.closedBall center radius ⊆ round.target
  image_subset : round.symm '' Metric.closedBall center radius ⊆ coord.source

end

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

namespace CoordDisk

/-- The open disk. -/
def carrier (d : CoordDisk M) : Set M := d.round.symm '' Metric.ball d.center d.radius

/-- The closed disk. -/
def closedDisk (d : CoordDisk M) : Set M := d.round.symm '' Metric.closedBall d.center d.radius

/-- A map read in the coordinates `(x, y)`. -/
noncomputable def read {n : ℕ} (d : CoordDisk M) (f : M → E n) : E 2 → E n := f ∘ d.coord.symm

end CoordDisk

/-- `f z → F` with all derivatives up to order `q`, uniformly on the part of `S` in every compact
subset of every chart, as `z ↓ 0`. For smooth maps of a compact `M` this is convergence in `C^q(S)`. It is
used only for smooth maps. -/
def TendstoCq {n : ℕ} (q : ℕ) (f : ℝ → M → E n) (F : M → E n) (S : Set M) : Prop :=
  ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, ∀ K ⊆ φ.target, IsCompact K → ∀ k ≤ q,
    TendstoUniformlyOn
      (fun z x => iteratedFDeriv ℝ k (fun y => f z (φ.symm y) - F (φ.symm y)) x) 0 (𝓝[>] 0)
      (K ∩ φ.symm ⁻¹' S)

/-- A 2-jet with its position. -/
abbrev PosJet := E 2 × (Fin 5 → E 4)

end SurfaceEmbedding

/-!
# Symmetric tensors and the second fundamental form
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Bundle
open scoped Manifold ContDiff

section Tensors

/-- Bilinear forms on the tangent spaces. -/
abbrev Ten (M : Type*) [TopologicalSpace M] [ChartedSpace (E 2) M] :=
  ∀ p : M, TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The matrix of a tensor in a chart. -/
noncomputable def tenMat (T : Ten M) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  .of fun i j => T (φ.symm x) (coordVec φ i x) (coordVec φ j x)

/-- Smooth symmetric tensors: symmetric, with smooth entries in every chart. -/
def IsSmoothSym (T : Ten M) : Prop :=
  (∀ p v w, T p v w = T p w v) ∧
    ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, ∀ i j, ContDiffOn ℝ ∞ (fun x => tenMat T φ x i j) φ.target

/-- Positive definite tensors. -/
def IsPos (T : Ten M) : Prop := ∀ p, ∀ v : TangentSpace (𝓡 2) p, v ≠ 0 → 0 < T p v v

/-- The bilinear form `(v, w) ↦ ⟨A v, A w⟩` of a linear map. -/
noncomputable def pullInner {n : ℕ} (A : E 2 →L[ℝ] E n) : E 2 →L[ℝ] E 2 →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp A A

/-- The pullback `γ(F)` of the Euclidean metric by a map. For an immersion it is the induced metric. -/
noncomputable def gam {n : ℕ} (F : M → E n) : Ten M := fun p => pullInner (dmap F p)

end Tensors

section SecondForm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The second form is nowhere the zero tensor on `S`. -/
def NonzeroOn (F : M → E 4) (S : Set M) : Prop := ∀ p ∈ S, ∃ v w, secondForm F p v w ≠ 0

end SecondForm

end SurfaceEmbedding

/-!
# The projective plane and Massey's theorem on normal Euler numbers

Source: W. S. Massey, *Proof of a conjecture of Whitney*, Pacific J. Math. 31 (1969), 143-156. For a
closed connected nonorientable surface of Euler characteristic `χ`, smoothly embedded in `ℝ⁴`, the
normal Euler number is one of `2χ - 4, 2χ, 2χ + 4, …, 4 - 2χ`. For the projective plane `χ = 1`, and
the list is `-2, 2`. This case is stated here as a proposition.
-/

namespace SurfaceEmbedding

open Set Topology Manifold
open scoped Manifold ContDiff

/-- Antipodal points of the sphere. -/
def antipodal : Setoid (Metric.sphere (0 : E 3) 1) where
  r x y := x = y ∨ x = -y
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr (by rw [h, neg_neg]))
      trans := fun h k => h.elim (fun h => h ▸ k)
        (fun h => k.elim (fun k => Or.inr (h.trans (congrArg _ k)))
          (fun k => Or.inl (h.trans ((congrArg _ k).trans (neg_neg _))))) }

/-- The real projective plane, as a topological space. -/
abbrev RP2 : Type := Quotient antipodal

universe u

/-- **Massey's theorem for the projective plane.** The normal Euler number of a smooth embedding of
the projective plane in `ℝ⁴` is `2` or `-2`. -/
def MasseyProjectivePlane : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M], Nonempty (M ≃ₜ RP2) →
    ∀ (f : M → E 4), SmEmb f → ∀ k : ℤ, HasNormalEuler f k → k = 2 ∨ k = -2

end SurfaceEmbedding

/-!
# Textbook facts on surfaces, as named outside inputs

The Gauss-Bonnet theorem with the classification of closed surfaces, Whitney's embedding theorem for
closed surfaces, the theorem of Hopf and Rinow, the density of Morse functions and the smooth
approximation of Lipschitz functions. Each is a proposition, which the theorems take as a hypothesis.
-/

namespace SurfaceEmbedding

open Set Topology Manifold
open scoped Manifold ContDiff ENNReal

universe u

section Models

variable (M : Type*) [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- `M` is a smooth quotient of the plane by the relation `R`. -/
def IsPlaneQuotient (R : E 2 → E 2 → Prop) : Prop :=
  ∃ π : E 2 → M, ContMDiff (𝓡 2) (𝓡 2) ∞ π ∧ Function.Surjective π ∧
    (∀ x, Function.Bijective (mfderiv (𝓡 2) (𝓡 2) π x)) ∧ ∀ x y, π x = π y ↔ R x y

/-- `M` is a torus: the plane modulo `(u, v) ∼ (u + 2π, v) ∼ (u, v + 2π)`. -/
def IsTorus : Prop :=
  IsPlaneQuotient M fun x y => ∃ m n : ℤ, y 0 = x 0 + 2 * Real.pi * m ∧ y 1 = x 1 + 2 * Real.pi * n

/-- `M` is a Klein bottle: the plane modulo `(u, v) ∼ (u + 2π, -v) ∼ (u, v + 2π)`. -/
def IsKleinBottle : Prop :=
  IsPlaneQuotient M fun x y =>
    ∃ m n : ℤ, y 0 = x 0 + 2 * Real.pi * m ∧ y 1 = (-1) ^ m * x 1 + 2 * Real.pi * n

end Models

/-- **Gauss-Bonnet with the classification of closed surfaces.** A closed connected surface with a metric
of nonnegative curvature has nonnegative Euler characteristic, so it is the sphere, the projective plane,
the torus or the Klein bottle. (Lee, *Introduction to Riemannian Manifolds*, Chapter 9; Hirsch, *Differential
Topology*, Chapter 9.) -/
def NonnegativelyCurvedSurfaces : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] (g : Met M),
    (∀ p, 0 ≤ gaussK g p) →
    Nonempty (Diffeomorph (𝓡 2) (𝓡 2) M (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) ∞) ∨
      Nonempty (M ≃ₜ RP2) ∨ IsTorus M ∨ IsKleinBottle M

/-- **Whitney's embedding theorem** for connected closed surfaces: they embed smoothly in `ℝ⁴`. (Whitney, *The
self-intersections of a smooth n-manifold in 2n-space*, Ann. of Math. 45 (1944).) -/
def WhitneyClosedSurfaces : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M], ∃ f : M → E 4, SmEmb f

section Functions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The derivative of a real function. -/
noncomputable def dfun (h : M → ℝ) (p : M) : TangentSpace (𝓡 2) p →L[ℝ] ℝ :=
  mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h p

/-- Morse functions: at each critical point the second derivative in the preferred chart is
nondegenerate. -/
def IsMorse (h : M → ℝ) : Prop :=
  ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h ∧ ∀ p, dfun h p = 0 →
    Function.Injective (fderiv ℝ (fderiv ℝ (h ∘ (chartAt (E 2) p).symm)) (chartAt (E 2) p p))

/-- Different critical points have different values. -/
def DistinctCriticalValues (h : M → ℝ) : Prop :=
  ∀ p q, dfun h p = 0 → dfun h q = 0 → h p = h q → p = q

end Functions

/-- **Density of Morse functions with distinct critical values** in the fine `C¹` topology (Hirsch,
*Differential Topology*, Chapter 6, Theorem 1.2; Golubitsky-Guillemin, Chapter II, Proposition 6.13). -/
def MorseDensity : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] (g : Met M) (h₀ : M → ℝ) (ε : M → ℝ),
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h₀ → Continuous ε → (∀ p, 0 < ε p) →
    ∃ h : M → ℝ, IsMorse h ∧ DistinctCriticalValues h ∧ (∀ p, |h p - h₀ p| < ε p) ∧
      ∀ (p : M) (v : TangentSpace (𝓡 2) p), |dfun h p v - dfun h₀ p v| ≤ ε p * √(g.inner p v v)

/-- **Hopf-Rinow**: in a complete connected surface closed balls are compact. (Hopf and Rinow, Comment. Math.
Helv. 3 (1931).) -/
def HopfRinow : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] (g : Met M), IsComplete g →
    ∀ (o : M) (R : ℝ), IsCompact {p | rdist g o p ≤ ENNReal.ofReal R}

/-- **Smooth approximation of Lipschitz functions** (Azagra, Ferrera, López-Mesas, Rangel, Theorem 1, for
surfaces and a constant error): a Lipschitz function with constant `L` is within `ε` of a smooth one with
constant `L + r`. -/
def LipschitzSmoothing : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] (g : Met M) (f : M → ℝ) (L ε r : ℝ), 0 ≤ L → 0 < ε → 0 < r →
    (∀ p q, edist (f p) (f q) ≤ ENNReal.ofReal L * rdist g p q) →
    ∃ h : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h ∧ (∀ p, |h p - f p| < ε) ∧
      ∀ p q, edist (h p) (h q) ≤ ENNReal.ofReal (L + r) * rdist g p q

end SurfaceEmbedding

/-!
# Symmetric hyperbolic systems on a torus, as named outside inputs

Source: M. E. Taylor, *Pseudodifferential Operators and Nonlinear PDE*, Section 5.1: Theorem 5.1.B
(existence), Proposition 5.1.C (uniqueness), Propositions 5.1.D and 5.1.E (regularity, and continuation as
long as the `C¹` norm stays bounded). The source works in Sobolev spaces `Hˢ` for every `s > n/2 + 1`. For
smooth data all `s` may be used, and the statements below are the results for smooth functions. Each is
a proposition, which the theorems take as a hypothesis.
-/

namespace SurfaceEmbedding

open Set
open scoped ContDiff

/-- Functions on `ℝⁿ` with period one in each coordinate. -/
def UnitPeriodic {n : ℕ} {X : Type*} (f : E n → X) : Prop :=
  ∀ (x : E n) (i : Fin n), f (x + EuclideanSpace.single i 1) = f x

/-- A symmetric hyperbolic system `∂ₜu = ∑ⱼ Aⱼ(t, x, u) ∂ⱼu + g(t, x, u)` on the torus, for functions with
values in `ℝᴷ`, with smooth coefficients. -/
structure HyperbolicSystem (n K : ℕ) where
  A : Fin n → ℝ → E n → E K → E K →L[ℝ] E K
  g : ℝ → E n → E K → E K
  smooth_A : ∀ j, ContDiff ℝ ∞ fun q : ℝ × E n × E K => A j q.1 q.2.1 q.2.2
  smooth_g : ContDiff ℝ ∞ fun q : ℝ × E n × E K => g q.1 q.2.1 q.2.2
  periodic_A : ∀ j t v, UnitPeriodic fun x => A j t x v
  periodic_g : ∀ t v, UnitPeriodic fun x => g t x v
  symm : ∀ j t x v (y z : E K), inner ℝ (A j t x v y) z = inner ℝ y (A j t x v z)

/-- `u` is a smooth solution for the times in the set `J`. In the three results below `J` is an open interval. -/
structure HyperbolicSystem.IsSolution {n K : ℕ} (S : HyperbolicSystem n K) (J : Set ℝ)
    (u : ℝ → E n → E K) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun q : ℝ × E n => u q.1 q.2) (J ×ˢ univ)
  periodic : ∀ t ∈ J, UnitPeriodic (u t)
  equation : ∀ t ∈ J, ∀ x, deriv (fun s => u s x) t =
    ∑ j, S.A j t x (u t x) (fderiv ℝ (u t) x (EuclideanSpace.single j 1)) + S.g t x (u t x)

/-- **Local existence** for smooth data. -/
def HyperbolicExistence : Prop :=
  ∀ (n K : ℕ) (S : HyperbolicSystem n K) (f : E n → E K), ContDiff ℝ ∞ f → UnitPeriodic f →
    ∃ T > 0, ∃ u, S.IsSolution (Ioo (-T) T) u ∧ u 0 = f

/-- **Uniqueness** of smooth solutions with the same data. -/
def HyperbolicUniqueness : Prop :=
  ∀ (n K : ℕ) (S : HyperbolicSystem n K) (a b : ℝ) (u v : ℝ → E n → E K), a < 0 → 0 < b →
    S.IsSolution (Ioo a b) u → S.IsSolution (Ioo a b) v → u 0 = v 0 → ∀ t ∈ Ioo a b, u t = v t

/-- **Continuation**, forward and backward in time: a smooth solution with bounded values and bounded first
space derivatives extends to a larger time interval. -/
def HyperbolicContinuation : Prop :=
  ∀ (n K : ℕ) (S : HyperbolicSystem n K) (a b C : ℝ) (u : ℝ → E n → E K), a < 0 → 0 < b →
    S.IsSolution (Ioo a b) u → (∀ t ∈ Ioo a b, ∀ x, ‖u t x‖ ≤ C ∧ ‖fderiv ℝ (u t) x‖ ≤ C) →
    ∃ a' < a, ∃ b' > b, ∃ v, S.IsSolution (Ioo a' b') v ∧ ∀ t ∈ Ioo a b, v t = u t

end SurfaceEmbedding

/-!
# Normal coordinates, as a named outside input

Geodesic normal coordinates with the Gauss lemma (do Carmo, *Riemannian Geometry*, Chapter 3). The result is
a proposition, which the theorems take as a hypothesis.
-/

namespace SurfaceEmbedding

open Set Topology Manifold
open scoped Manifold ContDiff

universe u

section NormalCoordinates

/-- The metric matrix `G` is written in normal coordinates on the ball of radius `R`: it is the identity at
the centre, and `G(x) x = x` (Gauss lemma). For `R > 0` the second condition implies that the first derivatives
of `G` vanish at the centre. -/
structure IsNormalMat (R : ℝ) (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (Metric.ball 0 R)
  posDef : ∀ x ∈ Metric.ball (0 : E 2) R, (G x).PosDef
  center : G 0 = 1
  radial : ∀ x ∈ Metric.ball (0 : E 2) R, ∀ i, ∑ j, G x i j * x j = x i

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

/-- `φ` is a chart with normal coordinates of `g` around `p`, on the closed ball of radius `R`. -/
structure IsNormalChart (g : Met M) (φ : OpenPartialHomeomorph M (E 2)) (p : M) (R : ℝ) : Prop where
  mem : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M
  source : p ∈ φ.source
  center : φ p = 0
  pos : 0 < R
  closedBall_subset : Metric.closedBall 0 R ⊆ φ.target
  mat : IsNormalMat R (metMat g φ)

end NormalCoordinates

/-- **Normal coordinates** exist around every point. -/
def NormalCoordinates : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] (g : Met M) (p : M), ∃ φ R, IsNormalChart g φ p R

end SurfaceEmbedding

/-!
# Small increments and exact corrections, as named outside inputs

Sources, both preprints:

* [OAI] OpenAI, *Smooth isometric immersions of closed surfaces into Euclidean four-space*,
  23 September 2026: Lemma 2.2 with Proposition 4.1 (small increment).
* [WPplane] P. Wu, Q. Peng, *A smooth isometric embedding of the complete hyperbolic plane in Euclidean
  four-space*, version 2.0.0, 6 December 2026: formula (2.3) with the hypotheses of Section 2.1 (exact
  correction in a prescribed norm).

Each is a proposition, which the theorems take as a hypothesis.

The sources state estimates with constants that depend only on finitely many weighted bounds of the data.
Here the data are families with a parameter `z ↓ 0`, and the constants and the thresholds may depend on the
family. This is a consequence of the uniform statements. The sources use the norms of one finite atlas.
Here a bound is required in every chart, on every compact subset of its target. On a closed surface this
is the same for smooth maps, by the chain rule, since all scales are at most one.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

section Bounds

/-- The derivatives of order `k ≤ m` of `u z` are `O(b k z)`, uniformly on `K`, as `z ↓ 0`. -/
def DerivBound {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (m : ℕ∞) (b : ℕ → ℝ → ℝ) (K : Set V) (u : ℝ → V → X) : Prop :=
  ∀ k : ℕ, (k : ℕ∞) ≤ m → ∃ C : ℝ, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ K,
    ‖iteratedFDeriv ℝ k (u z) x‖ ≤ C * b k z

/-- The weights of the relation `u = O_s(b)`: the derivatives of order `k` are `O(b s⁻ᵏ)`. -/
noncomputable def wt (s b : ℝ → ℝ) (k : ℕ) (z : ℝ) : ℝ := b z / s z ^ k

/-- The weights of the relation `j²u = O_s(1)`: the derivatives of order `k ≤ 2` are bounded, and those of
order `k ≥ 2` are `O(s²⁻ᵏ)`. -/
noncomputable def jetWt (s : ℝ → ℝ) (k : ℕ) (z : ℝ) : ℝ := 1 / s z ^ (k - 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- Bounds for the derivatives of a family of maps, in every chart on every compact set. -/
def MapBound {n : ℕ} (m : ℕ∞) (b : ℕ → ℝ → ℝ) (f : ℝ → M → E n) : Prop :=
  ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, ∀ K ⊆ φ.target, IsCompact K →
    DerivBound m b K fun z x => f z (φ.symm x)

/-- Bounds for the derivatives of a family of tensors, in every chart on every compact set. -/
def TenBound (m : ℕ∞) (b : ℕ → ℝ → ℝ) (T : ℝ → Ten M) : Prop :=
  ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, ∀ K ⊆ φ.target, IsCompact K → ∀ i j,
    DerivBound m b K fun z x => tenMat (T z) φ x i j

/-- Uniform convergence of a family of tensors, in every chart on every compact set. -/
def TenTendsto (H : ℝ → Ten M) (h : Ten M) : Prop :=
  ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, ∀ K ⊆ φ.target, IsCompact K → ∀ i j,
    TendstoUniformlyOn (fun z x => tenMat (H z) φ x i j - tenMat h φ x i j) 0 (𝓝[>] 0) K

end Bounds

section Operators

/-- Iterated partial derivatives in the directions of a word. -/
noncomputable def pdvs {n : ℕ} : List (Fin 2) → (E 2 → E n) → E 2 → E n
  | [], G => G
  | i :: l, G => pdv i (pdvs l G)

/-- A factor `∂^α Gᵏ` with `|α| > 2`. -/
structure JetFactor where
  word : List (Fin 2)
  two_lt : 2 < word.length
  comp : Fin 4

/-- The value of a factor at a point. -/
noncomputable def JetFactor.eval (h : JetFactor) (G : E 2 → E 4) (x : E 2) : ℝ :=
  pdvs h.word G x h.comp

/-- A term `c(x, j²G, θ) ∏ ∂^α Gᵏ` with `|α| > 2` in every factor. -/
structure JetTerm (X : Type*) where
  coeff : PosJet → ℝ → X
  factors : List JetFactor

/-- The value of a term at a point and a phase. -/
noncomputable def JetTerm.eval {X : Type*} [AddCommGroup X] [Module ℝ X] (t : JetTerm X)
    (G : E 2 → E 4) (x : E 2) (θ : ℝ) : X :=
  (t.factors.map fun h => h.eval G x).prod • t.coeff (x, jet G x) θ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- A differential operator that is polynomial above order two, in the coordinates of the disk `d`. Its
coefficients are smooth on the set `N` of positions and 2-jets, periodic in the phase, and vanish at
the positions off the disk. -/
structure JetOp (d : CoordDisk M) (N : Set PosJet) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] where
  terms : List (JetTerm X)
  smooth : ∀ t ∈ terms, ContDiffOn ℝ ∞ (fun w : PosJet × ℝ => t.coeff w.1 w.2) (N ×ˢ univ)
  periodic : ∀ t ∈ terms, ∀ j ∈ N, Function.Periodic (t.coeff j) (2 * Real.pi)
  support : ∀ t ∈ terms, ∀ j ∈ N, d.coord.symm j.1 ∉ d.carrier → ∀ θ, t.coeff j θ = 0

namespace JetOp

variable {d : CoordDisk M} {N : Set PosJet} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The value of an operator at a point and a phase. -/
noncomputable def eval (A : JetOp d N X) (G : E 2 → E 4) (x : E 2) (θ : ℝ) : X :=
  (A.terms.map fun t => t.eval G x θ).sum

open Classical in
/-- The value of an operator on a map of the surface, with the phase `θ`, extended by zero. -/
noncomputable def ext (A : JetOp d N X) (G : M → E 4) (θ : M → ℝ) (p : M) : X :=
  if p ∈ d.closedDisk then A.eval (d.read G) (d.coord p) (θ p) else 0

/-- Operators with values in the symmetric matrices. -/
def IsSym (A : JetOp d N (Fin 2 → Fin 2 → ℝ)) : Prop :=
  ∀ t ∈ A.terms, ∀ j ∈ N, ∀ θ i k, t.coeff j θ i k = t.coeff j θ k i

end JetOp

/-- The differentials of the two coordinates of a disk. -/
noncomputable def CoordDisk.dL (d : CoordDisk M) (i : Fin 2) (p : M) : TangentSpace (𝓡 2) p →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (mfderiv (𝓡 2) (𝓡 2) d.coord p)

/-- The tensor `∑ mᵢⱼ dxᵢ dxⱼ` in the coordinates of a disk. -/
noncomputable def CoordDisk.toTen (d : CoordDisk M) (m : M → Fin 2 → Fin 2 → ℝ) : Ten M := fun p =>
  ∑ i, ∑ j, m p i j • (d.dL i p).smulRight (d.dL j p)

/-- The perturbed metric map `γ(G) + ∑ εʳ Aᵣ(G)`, with `1 ≤ r ≤ m`. -/
noncomputable def pertMetric {d : CoordDisk M} {N : Set PosJet}
    (A : ℕ → JetOp d N (Fin 2 → Fin 2 → ℝ)) (m : ℕ) (ε : ℝ) (G : M → E 4) : Ten M :=
  gam G + ∑ r ∈ Finset.Icc 1 m, ε ^ r • d.toTen ((A r).ext G fun _ => 0)

end Operators

section Statements

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- For every background metric there is one `c > 0` such that, for small `z`, every point has at least one unit
vector on which the second fundamental form has norm at least `c`. In other directions it may vanish. -/
def SecondLower [IsManifold (𝓡 2) ∞ M] (f : ℝ → M → E 4) : Prop :=
  ∀ g₀ : Met M, ∃ c > 0, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p : M, ∃ v : TangentSpace (𝓡 2) p,
    g₀.inner p v v = 1 ∧ c ≤ ‖secondForm (f z) p v v‖

/-- **Small increment** ([OAI], Lemma 2.2 and Proposition 4.1). Let `F` be an immersion of a closed surface
with nowhere-zero second fundamental form, `h₀` a smooth symmetric positive definite tensor, and
`P(G) = γ(G) + ∑ εʳ Aᵣ(G)` with fixed operators `Aᵣ` that are polynomial above order two, have symmetric
coefficients, and are defined for the positions and 2-jets in an open set `N` that contains those of `F` over
the closed disk. There is an exponent `p`, independent of the accuracy `q ≥ 1`, with the following property.

For small `z > 0` let `G` be smooth maps and `H` smooth symmetric tensors that depend on `z`, with `G → F` in
`C²`, `H → h₀` uniformly, `j²G = O_s(1)` and `H = O_s(1)`. Let the scales satisfy `0 < τ ≤ s ≤ 1`, `0 < δ`,
`0 ≤ ε ≤ 1`, `η = τ/s + ε τ⁻ᵖ → 0` and `δ/τ → 0`. Then there are smooth maps `U` with `U = O_τ(δτ)` and
`P(G + U) - P(G) - δ²H = O_τ(δ η^q + δ³/τ)`.

The source allows operators on several patches. Here they live on one coordinate disk. -/
def SmallIncrement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] (F : M → E 4) (h₀ : Ten M) (d : CoordDisk M)
    (N : Set PosJet) (A : ℕ → JetOp d N (Fin 2 → Fin 2 → ℝ)) (m : ℕ),
    Imm F → NonzeroOn F univ → IsSmoothSym h₀ → IsPos h₀ → IsOpen N →
    (∀ j ∈ N, j.1 ∈ d.coord.target) →
    (∀ p ∈ d.closedDisk, (d.coord p, jet (d.read F) (d.coord p)) ∈ N) → (∀ r, (A r).IsSym) →
    ∃ p : ℕ, ∀ (q : ℕ) (G : ℝ → M → E 4) (H : ℝ → Ten M) (s τ δ ε : ℝ → ℝ), 1 ≤ q →
      (∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G z) ∧ IsSmoothSym (H z)) →
      (∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < τ z ∧ τ z ≤ s z ∧ s z ≤ 1 ∧ 0 < δ z ∧ 0 ≤ ε z ∧ ε z ≤ 1) →
      TendstoCq 2 G F univ → TenTendsto H h₀ →
      MapBound ⊤ (jetWt s) G → TenBound ⊤ (wt s fun _ => 1) H →
      Tendsto (fun z => τ z / s z + ε z / τ z ^ p) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun z => δ z / τ z) (𝓝[>] 0) (𝓝 0) →
      ∃ U : ℝ → M → E 4, (∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (U z)) ∧
        MapBound ⊤ (wt τ fun z => δ z * τ z) U ∧
        TenBound ⊤ (wt τ fun z => δ z * (τ z / s z + ε z / τ z ^ p) ^ q + δ z ^ 3 / τ z)
          fun z => pertMetric A m (ε z) (G z + U z) - pertMetric A m (ε z) (G z) - δ z ^ 2 • H z

/-- **Exact correction in a prescribed norm** ([WPplane], formula (2.3), in the setting of [OAI], Proposition 5.1; for `q = 2` with the bound `o(1)` it is
[OAI], Proposition 5.1). Let `h` be a smooth metric on a closed surface and `q ≥ 2`. There are integers `R`
and `N` such that for smooth immersions `f_z` with `‖f_z‖_{C^k} = O(z⁻ᵏ)` for `k ≤ R + 2`,
`‖γ(f_z) - h‖_{C^R} = O(z^N)` and a uniform lower bound of the second fundamental form there are smooth
immersions `f'_z` for small `z` with `γ(f'_z) = h` and `‖f'_z - f_z‖_{C^q} = O(z⁴)`. -/
def ExactCorrection : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] (h : Ten M), IsSmoothSym h → IsPos h →
    ∃ R N : ℕ, ∀ f : ℝ → M → E 4, (∀ᶠ z in 𝓝[>] (0 : ℝ), Imm (f z)) →
      MapBound (R + 2 : ℕ) (wt id fun _ => 1) f →
      TenBound R (fun _ z => z ^ N) (fun z => gam (f z) - h) → SecondLower f →
      ∃ f' : ℝ → M → E 4, (∀ᶠ z in 𝓝[>] (0 : ℝ), Imm (f' z) ∧ gam (f' z) = h) ∧
        MapBound q (fun _ z => z ^ 4) fun z => f' z - f z

end Statements

end SurfaceEmbedding

/-!
# The main statements, over real surfaces

Each statement is a proposition. The theorems that prove them take the outside results as explicit
hypotheses.
-/

namespace SurfaceEmbedding.Paper

open Set Topology Manifold
open scoped Manifold ContDiff

universe u

section

variable (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

/-- Theorem 1.1, first sentence: isometric embedding in `ℝ⁵`. -/
def UniversalExistence : Prop := ∀ g : Met M, ∃ f : M → E 5, IsoEmb g f

/-- Theorem 1.1 (1): closed surfaces. -/
def ClosedApproximation : Prop :=
  CompactSpace M → ∀ (g : Met M) (m : ℕ), 5 ≤ m → ∀ f₀ : M → E m, Nonexp g f₀ →
    ∀ ε > 0, ∃ f : M → E m, IsoEmb g f ∧ ∀ p, dist (f p) (f₀ p) < ε

/-- Theorem 1.1 (2): open surfaces. -/
def OpenApproximation : Prop :=
  IsOpenSurface M → ∀ (g : Met M) (m : ℕ), 5 ≤ m → ∀ f₀ : M → E m, Short g f₀ → IsProperMap f₀ →
    ∀ η : M → ℝ, Continuous η → (∀ p, 0 < η p) →
      ∃ f : M → E m, IsoEmb g f ∧ IsProperMap f ∧ ∀ p, dist (f p) (f₀ p) < η p

/-- Theorem 1.2, with its three cases and the sentence on isotopy. -/
def FourDimensional : Prop :=
  ConnectedSpace M → ∀ (g : Met M) (f₀ : M → E 4), SmEmb f₀ → Short g f₀ →
    (IsOpenSurface M ∨ (CompactSpace M ∧ HasNormalEuler f₀ 0) ∨ ∃ p, gaussK g p < 0) →
    ∀ η : M → ℝ, Continuous η → (∀ p, 0 < η p) →
      ∃ f : M → E 4, IsoEmb g f ∧ (∀ p, dist (f p) (f₀ p) < η p) ∧ (CompactSpace M → Isotopic f₀ f)

/-- Corollary 1.3, first sentence: bounded embeddings of connected open surfaces. -/
def OpenBounded : Prop :=
  ConnectedSpace M → IsOpenSurface M → ∀ g : Met M, ∃ f : M → E 4, IsoEmb g f ∧
    Bornology.IsBounded (range f) ∧
      ∃ F : OnePoint M → E 4, IsEmbedding F ∧ ∀ p : M, F p = f p

/-- Corollary 1.3, second sentence: proper embeddings of complete connected open surfaces. -/
def OpenProper : Prop :=
  ConnectedSpace M → IsOpenSurface M → ∀ g : Met M, IsComplete g →
    ∃ f : M → E 4, IsoEmb g f ∧ IsProperMap f

/-- Corollary 1.3, third sentence: connected closed surfaces other than the projective plane. -/
def ClosedFour : Prop :=
  ConnectedSpace M → CompactSpace M → IsEmpty (M ≃ₜ RP2) → ∀ g : Met M, ∃ f : M → E 4, IsoEmb g f

/-- Corollary 1.3, fourth sentence: on a connected closed surface with curvature negative somewhere there is an
isometric embedding, also for the projective plane, and there is one in every isotopy class of embeddings. -/
def ClosedClasses : Prop :=
  ConnectedSpace M → CompactSpace M → ∀ g : Met M, (∃ p, gaussK g p < 0) →
    (∃ f : M → E 4, IsoEmb g f) ∧
      ∀ f₀ : M → E 4, SmEmb f₀ → ∃ f : M → E 4, IsoEmb g f ∧ Isotopic f₀ f

end

/-- Theorem 1.1, second sentence: no smaller dimension works, even for connected closed surfaces. -/
def LowerBound : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (E 2) M) (_ : IsManifold (𝓡 2) ∞ M)
    (_ : T2Space M) (_ : SecondCountableTopology M) (_ : CompactSpace M) (_ : ConnectedSpace M)
    (g : Met M), ∀ m ≤ 4, ¬ ∃ f : M → E m, IsoEmb g f

/-- Theorem 1.1. -/
def Theorem11 : Prop :=
  (∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M],
    UniversalExistence M ∧ ClosedApproximation M ∧ OpenApproximation M) ∧ LowerBound

/-- Theorem 1.2. -/
def Theorem12 : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M], FourDimensional M

/-- Corollary 1.3. -/
def Corollary13 : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M], OpenBounded M ∧ OpenProper M ∧ ClosedFour M ∧ ClosedClasses M

end SurfaceEmbedding.Paper

/-!
# The main theorems

Theorem 1.1, Theorem 1.2 and Corollary 1.3 of the paper. The propositions `Theorem11`, `Theorem12` and
`Corollary13` say clause by clause what they state. Every hypothesis is a named result from the literature, with
its source at the definition. No main argument of the paper is assumed.
-/

namespace SurfaceEmbedding

open Paper
open scoped Manifold ContDiff

universe u

/-- **Theorem 1.1.** Every smooth Riemannian surface embeds smoothly and isometrically in `ℝ⁵`, and no
smaller dimension works for all of them. (1) On a closed surface every distance-nonincreasing map into `ℝᵐ`,
`m ≥ 5`, is a uniform limit of smooth isometric embeddings. (2) On an open surface every proper smooth
strictly short map into `ℝᵐ`, `m ≥ 5`, is approximated by proper smooth isometric embeddings within any
positive continuous function. -/
theorem theorem_1_1 (hInc : SmallIncrement.{u})
    (hCor : ExactCorrection.{u}) (hNormal : NormalCoordinates.{u})
    (hE : HyperbolicExistence) (hU : HyperbolicUniqueness) (hC : HyperbolicContinuation)
    (hMorse : MorseDensity.{u}) (hMassey : MasseyProjectivePlane.{0}) : Theorem11.{u} := by
  sorry

/-- **Theorem 1.1, second sentence.** There is a connected closed surface with a smooth metric that has no
smooth isometric embedding in `ℝ⁴` or a smaller space. Only Massey's theorem on the projective plane is
used. -/
theorem theorem_1_1_optimal (hMassey : MasseyProjectivePlane.{0}) : LowerBound := by
  sorry

/-- **Theorem 1.2.** A smooth strictly short embedding of a connected surface in `ℝ⁴` is approximated by
smooth isometric embeddings if the surface is open, or if it is closed and the normal Euler number of the
embedding is zero, or if the curvature is negative somewhere. On closed surfaces they are isotopic to it. -/
theorem theorem_1_2 (hInc : SmallIncrement.{u})
    (hCor : ExactCorrection.{u}) (hNormal : NormalCoordinates.{u})
    (hE : HyperbolicExistence) (hU : HyperbolicUniqueness) (hC : HyperbolicContinuation) :
    Theorem12.{u} := by
  sorry

/-- **Corollary 1.3.** Every connected open surface has a bounded smooth isometric embedding in `ℝ⁴` that
extends to an embedding of its one-point compactification, and a proper one if the metric is complete.
Every connected closed surface other than the projective plane has a smooth isometric embedding in `ℝ⁴`. If
the curvature is negative somewhere, this also holds for the projective plane, and there is an isometric
embedding in every isotopy class of smooth embeddings. -/
theorem corollary_1_3 (hInc : SmallIncrement.{u})
    (hCor : ExactCorrection.{u}) (hNormal : NormalCoordinates.{u})
    (hE : HyperbolicExistence) (hU : HyperbolicUniqueness) (hC : HyperbolicContinuation)
    (hMorse : MorseDensity.{u}) (hHopf : HopfRinow.{u}) (hLip : LipschitzSmoothing.{u})
    (hClass : NonnegativelyCurvedSurfaces.{u}) (hWhitney : WhitneyClosedSurfaces.{u}) : Corollary13.{u} := by
  sorry

/-- **The classical obstruction in dimension four**, from the abstract and Section 1 of the paper. A metric of
positive curvature on the projective plane has no smooth isometric embedding in `ℝ⁴`. -/
theorem projective_plane_positive_curvature (hMassey : MasseyProjectivePlane.{u}) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] (hM : Nonempty (M ≃ₜ RP2)) (g : Met M) (hK : ∀ p, 0 < gaussK g p) :
    ¬ ∃ f : M → E 4, IsoEmb g f := by
  sorry

end SurfaceEmbedding
