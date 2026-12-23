-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# Coordinate disks, jets and convergence with derivatives
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

namespace CoordDisk

/-- The boundary circle. -/
def circle (d : CoordDisk M) : Set M := d.round.symm '' Metric.sphere d.center d.radius

/-- The differential of the coordinate `x`. -/
noncomputable def dx (d : CoordDisk M) (p : M) (v : TangentSpace (𝓡 2) p) : ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (mfderiv (𝓡 2) (𝓡 2) d.coord p v)

end CoordDisk

/-- The orthogonal complement `span(G_y, G_yy)ᗮ` of a 2-jet. It is a plane if `G_y` and `G_yy` are independent. -/
noncomputable def loopPlane (j : PosJet) : Submodule ℝ (E 4) := (Submodule.span ℝ {j.2 1, j.2 4})ᗮ

/-- The projection `v` of `G_x` to `span(G_y, G_yy)ᗮ`. -/
noncomputable def loopMean (j : PosJet) : E 4 := (loopPlane j).starProjection (j.2 0)

/-- A periodic velocity `V` as in Proposition 7.1 of *Smooth isometric immersions of closed surfaces
into Euclidean four-space*, for a map `F`, the disk `d` and the amplitude `a`. (The theorems that use it
ask in addition that `F` is an immersion.) It is defined
and smooth on an open set `N` of positions and 2-jets that contains those of `F` over the closed
disk. -/
structure VelocityLoop (F : M → E 4) (d : CoordDisk M) (a : M → ℝ) where
  N : Set PosJet
  isOpen_N : IsOpen N
  N_subset : ∀ j ∈ N, j.1 ∈ d.coord.target
  jet_mem : ∀ p ∈ d.closedDisk, (d.coord p, jet (d.read F) (d.coord p)) ∈ N
  V : PosJet → ℝ → E 4
  smooth : ContDiffOn ℝ ∞ (fun q : PosJet × ℝ => V q.1 q.2) (N ×ˢ univ)
  periodic : ∀ j ∈ N, Function.Periodic (V j) (2 * Real.pi)
  independent : ∀ j ∈ N, LinearIndependent ℝ ![j.2 1, j.2 4]
  radius_pos : ∀ j ∈ N, 0 < ‖loopMean j‖ ^ 2 + a (d.coord.symm j.1) ^ 2
  mem_plane : ∀ j ∈ N, ∀ θ, V j θ ∈ loopPlane j
  norm_sq : ∀ j ∈ N, ∀ θ, ‖V j θ‖ ^ 2 = ‖loopMean j‖ ^ 2 + a (d.coord.symm j.1) ^ 2
  average : ∀ j ∈ N, (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), V j θ = loopMean j
  eq_mean : ∀ j ∈ N, d.coord.symm j.1 ∉ d.carrier → ∀ θ, V j θ = loopMean j

namespace VelocityLoop

variable {F : M → E 4} {d : CoordDisk M} {a : M → ℝ}

/-- The loop evaluated along `F`, as a function of position and phase. -/
noncomputable def along (L : VelocityLoop F d a) (x : E 2) (θ : ℝ) : E 4 :=
  L.V (x, jet (d.read F) x) θ

/-- The leading `x`-derivative `X = F_x - v + V`. -/
noncomputable def lead (L : VelocityLoop F d a) (x : E 2) (θ : ℝ) : E 4 :=
  pdv 0 (d.read F) x - loopMean (x, jet (d.read F) x) + L.along x θ

end VelocityLoop

end SurfaceEmbedding
