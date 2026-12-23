-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All
public import SurfaceEmbedding.Defs.Disks

@[expose] public section

/-!
# Symmetric tensors, lists of disks and their conditions
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Bundle
open scoped Manifold ContDiff

section Tensors

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The differential of the coordinate `x` of a disk, as a linear form. -/
noncomputable def CoordDisk.dxL (d : CoordDisk M) (p : M) : TangentSpace (𝓡 2) p →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (mfderiv (𝓡 2) (𝓡 2) d.coord p)

/-- The tensor `c dx²`. -/
noncomputable def CoordDisk.sq (d : CoordDisk M) (c : M → ℝ) : Ten M := fun p =>
  c p • (d.dxL p).smulRight (d.dxL p)

/-- The Hessian `Hess_T x(∂_y, ∂_y) = -Γˣ_yy` of the coordinate `x` of a disk, for the metric `T`. -/
noncomputable def CoordDisk.hess (d : CoordDisk M) (T : Ten M) (p : M) : ℝ :=
  -christoffel (tenMat T d.coord) 0 1 1 (d.coord p)

/-- The field `Y = ∂_y` of a disk. -/
noncomputable def CoordDisk.Y (d : CoordDisk M) (p : M) : E 2 :=
  mfderiv (𝓡 2) (𝓡 2) d.coord.symm (d.coord p) (e 1)

/-- The differential of the squared distance to the centre, in the round chart of a disk. -/
noncomputable def CoordDisk.dρ (d : CoordDisk M) (p : M) (v : E 2) : ℝ :=
  2 * inner ℝ (d.round p - d.center) (mfderiv (𝓡 2) (𝓡 2) d.round p v)

end Tensors

section Lists

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {ι : Type*} [LinearOrder ι]

/-- The position conditions for an ordered family of disks: it is locally finite, the circles are
pairwise transverse without triple points, `x_i` has finitely many critical points on each later
circle in the closed disk `i`, `dx_i` is nonzero on both fields at each crossing of two later circles
in the closed disk `i`, and each `Y_i` is tangent to its own circle at finitely many points. -/
structure Position (d : ι → CoordDisk M) : Prop where
  locallyFinite : LocallyFinite fun i => (d i).closedDisk
  transverse : ∀ i j, i ≠ j → ∀ p ∈ (d i).circle ∩ (d j).circle, ∀ v : E 2,
    (d i).dρ p v = 0 → (d j).dρ p v = 0 → v = 0
  no_triple : ∀ i j k, i < j → j < k → (d i).circle ∩ (d j).circle ∩ (d k).circle = ∅
  critical : ∀ i j, i < j →
    {p ∈ (d j).circle ∩ (d i).closedDisk | ∃ v : E 2, v ≠ 0 ∧ (d j).dρ p v = 0 ∧
      (d i).dxL p v = 0}.Finite
  crossing : ∀ i j k, i < j → i < k → j ≠ k →
    ∀ p ∈ (d j).circle ∩ (d k).circle ∩ (d i).closedDisk, (d i).dxL p ((d j).Y p) ≠ 0
  tangency : ∀ i, {p ∈ (d i).circle | (d i).dρ p ((d i).Y p) = 0}.Finite

/-- The crossing test `Q(v, w) = ⟨A(v), A(w)⟩ - |Z - ⟨Z, Â(v)⟩Â(v)|²` with `A(v) = B(v, v)` and
`Z = B(v, w)`. -/
noncomputable def crossTest (F : M → E 4) (p : M) (v w : E 2) : ℝ :=
  inner ℝ (secondForm F p v v) (secondForm F p w w) -
    ‖secondForm F p v w - inner ℝ (secondForm F p v w) (‖secondForm F p v v‖⁻¹ • secondForm F p v v) •
      (‖secondForm F p v v‖⁻¹ • secondForm F p v v)‖ ^ 2

/-- The boundary conditions (2.1) and (2.2) at the points of the set `S`. -/
structure BoundaryOn (F n : M → E 4) (d : ι → CoordDisk M) (S : Set M) : Prop where
  ne_zero : ∀ i, ∀ p ∈ (d i).circle ∩ S, secondForm F p ((d i).Y p) ((d i).Y p) ≠ 0
  ne_neg : ∀ i, ∀ p ∈ (d i).circle ∩ S,
    ‖secondForm F p ((d i).Y p) ((d i).Y p)‖⁻¹ • secondForm F p ((d i).Y p) ((d i).Y p) ≠ -n p
  pos : ∀ i j, i ≠ j → ∀ p ∈ (d i).circle ∩ (d j).circle ∩ S,
    0 < inner ℝ (secondForm F p ((d i).Y p) ((d i).Y p)) (n p)
  cross : ∀ i j, i ≠ j → ∀ p ∈ (d i).circle ∩ (d j).circle ∩ S,
    0 < crossTest F p ((d i).Y p) ((d j).Y p)

/-- A smooth unit normal of `F` on the open set `U`. -/
def IsUnitNormalOn (F n : M → E 4) (U : Set M) : Prop := IsNormalOn F n U ∧ ∀ p ∈ U, ‖n p‖ = 1

/-- The normalized projection of `n` to the orthogonal complement of the image of the derivative of `F`. It is `0`
where the projection vanishes. -/
noncomputable def transport (F n : M → E 4) (p : M) : E 4 :=
  ‖(normalSpace F p).starProjection (n p)‖⁻¹ • (normalSpace F p).starProjection (n p)

end Lists

section Lifts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- An immersion `F` whose lift `(F, u)` is an embedding. -/
def LiftEmb {k : ℕ} (u : M → E k) (F : M → E 4) : Prop :=
  Imm F ∧ IsEmbedding fun p => (F p, u p)

/-- Two immersions joined by a smooth family of immersions whose lifts are embeddings, with `u`
fixed. -/
def LiftIsotopic {k : ℕ} (u : M → E k) (F₀ F₁ : M → E 4) : Prop :=
  ∃ H : ℝ → M → E 4,
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 4) ∞ (fun z : ℝ × M => H z.1 z.2) ∧
    H 0 = F₀ ∧ H 1 = F₁ ∧ ∀ t ∈ Icc (0 : ℝ) 1, LiftEmb u (H t)

/-- The vector of `ℝ⁴⁺ᵏ` with parts `x` and `y`. -/
noncomputable def join {k : ℕ} (x : E 4) (y : E k) : E (4 + k) :=
  WithLp.toLp 2 (Fin.append (x : Fin 4 → ℝ) (y : Fin k → ℝ))

end Lifts

/-- A locally finite family of compact sets in charts with positive bounds. It describes a
neighbourhood in the fine `C¹` topology. -/
structure FineBound (M : Type*) [TopologicalSpace M] [ChartedSpace (E 2) M] where
  chart : ℕ → OpenPartialHomeomorph M (E 2)
  chart_mem : ∀ k, chart k ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M
  K : ℕ → Set (E 2)
  isCompact_K : ∀ k, IsCompact (K k)
  K_subset : ∀ k, K k ⊆ (chart k).target
  locallyFinite : LocallyFinite fun k => (chart k).symm '' K k
  bound : ℕ → ℝ
  bound_pos : ∀ k, 0 < bound k

namespace FineBound

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- Two maps are close in the fine `C¹` topology. -/
def MapClose {n : ℕ} (β : FineBound M) (f f' : M → E n) : Prop :=
  ∀ k, ∀ x ∈ β.K k, ‖f' ((β.chart k).symm x) - f ((β.chart k).symm x)‖ < β.bound k ∧
    ‖fderiv ℝ (f' ∘ (β.chart k).symm) x - fderiv ℝ (f ∘ (β.chart k).symm) x‖ < β.bound k

/-- Two tensors are close in the fine `C¹` topology. -/
def TenClose (β : FineBound M) (T T' : Ten M) : Prop :=
  ∀ k, ∀ x ∈ β.K k, ∀ i j,
    |tenMat T' (β.chart k) x i j - tenMat T (β.chart k) x i j| < β.bound k ∧
    ‖fderiv ℝ (fun y => tenMat T' (β.chart k) y i j) x -
      fderiv ℝ (fun y => tenMat T (β.chart k) y i j) x‖ < β.bound k

end FineBound

end SurfaceEmbedding
