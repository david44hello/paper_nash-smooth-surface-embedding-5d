-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All
public import SurfaceEmbedding.Defs.Tensors

@[expose] public section

/-!
# Realized velocity loops, and loops with controlled turns
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

namespace VelocityLoop

variable {F : M → E 4} {d : CoordDisk M} {a : M → ℝ}

/-- The derivative `X_y` of the leading `x`-derivative, with the phase held fixed. -/
noncomputable def leadY (L : VelocityLoop F d a) (x : E 2) (θ : ℝ) : E 4 :=
  pdv 1 (fun y => L.lead y θ) x

/-- The projection of `C = F_yy` to `span(X, Y)ᗮ`. Its length is `S₀`. -/
noncomputable def pureVec (L : VelocityLoop F d a) (x : E 2) (θ : ℝ) : E 4 :=
  (Submodule.span ℝ {L.lead x θ, pdv 1 (d.read F) x})ᗮ.starProjection (pdv 1 (pdv 1 (d.read F)) x)

/-- The number `D₀ = ⟨X_y, n₀⟩`, where `n₀` is the unit direction of the projection of `F_yy`. -/
noncomputable def mixedPure (L : VelocityLoop F d a) (x : E 2) (θ : ℝ) : ℝ :=
  inner ℝ (L.leadY x θ) (‖L.pureVec x θ‖⁻¹ • L.pureVec x θ)

/-- The number `|N₀|`: the length of the part of `X_y` orthogonal to `X`, `Y` and `F_yy`. -/
noncomputable def mixedCross (L : VelocityLoop F d a) (x : E 2) (θ : ℝ) : ℝ :=
  ‖(Submodule.span ℝ {L.lead x θ, pdv 1 (d.read F) x, pdv 1 (pdv 1 (d.read F)) x})ᗮ.starProjection
    (L.leadY x θ)‖

end VelocityLoop

/-- The second coordinate of a tangent vector in the coordinates `(x, y)` of a disk. -/
noncomputable def CoordDisk.dyL (d : CoordDisk M) (p : M) : TangentSpace (𝓡 2) p →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (mfderiv (𝓡 2) (𝓡 2) d.coord p)

/-- `K det` of a metric in the coordinates of a disk. -/
noncomputable def CoordDisk.curvDet (d : CoordDisk M) (T : Ten M) (x : E 2) : ℝ :=
  curvLocal (tenMat T d.coord) x * (tenMat T d.coord x).det

/-- The asymptotic behaviour of a family of maps that realizes a velocity loop: exact metric, the
derivatives of first and second order on the disk at the phase `x / z`, convergence in `C^q` on the
exterior, and one lower bound `c > 0` such that at every point the second fundamental form has norm at least
`c` on some unit vector of a fixed background metric. -/
structure Realizes [IsManifold (𝓡 2) ∞ M] (F : M → E 4) (d : CoordDisk M) (a : M → ℝ) (L : VelocityLoop F d a) (q : ℕ)
    (f : ℝ → M → E 4) : Prop where
  imm : ∀ᶠ z in 𝓝[>] (0 : ℝ), Imm (f z)
  metric : ∀ᶠ z in 𝓝[>] (0 : ℝ), gam (f z) = gam F + d.sq fun p => a p ^ 2
  deriv_x : TendstoUniformlyOn (fun z x => pdv 0 (d.read (f z)) x - L.lead x (x 0 / z)) 0 (𝓝[>] 0)
    (d.coord '' d.carrier)
  deriv_y : TendstoUniformlyOn (fun z x => pdv 1 (d.read (f z)) x - pdv 1 (d.read F) x) 0 (𝓝[>] 0)
    (d.coord '' d.carrier)
  deriv_yy : TendstoUniformlyOn
    (fun z x => pdv 1 (pdv 1 (d.read (f z))) x - pdv 1 (pdv 1 (d.read F)) x) 0 (𝓝[>] 0)
    (d.coord '' d.carrier)
  deriv_xy : TendstoUniformlyOn (fun z x => pdv 0 (pdv 1 (d.read (f z))) x - L.leadY x (x 0 / z)) 0
    (𝓝[>] 0) (d.coord '' d.carrier)
  deriv_xx : TendstoUniformlyOn
    (fun z x => z • pdv 0 (pdv 0 (d.read (f z))) x - deriv (L.along x) (x 0 / z)) 0 (𝓝[>] 0)
    (d.coord '' d.carrier)
  exterior : TendstoCq q f F d.carrierᶜ
  second : ∀ g₀ : Met M, ∃ c > 0, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p : M, ∃ v : TangentSpace (𝓡 2) p,
    g₀.inner p v v = 1 ∧ c ≤ ‖secondForm (f z) p v v‖

/-- A velocity loop on the first disk of a list whose turns are controlled along the later circles.
`c₀` bounds the normal data, and `T` is a threshold. (The loops are constructed for one `c₀` and every `T`.)
The open set `W` contains the first circle, and no crossing of two later circles in the first closed disk lies
in it. In `W` an inequality holds for all phases. Outside `W` the cross term exceeds `T` at the turns. -/
structure LoopControl {N : ℕ} (F : M → E 4) (d : Fin (N + 1) → CoordDisk M) (a : M → ℝ)
    (L : VelocityLoop F (d 0) a) (c₀ T : ℝ) : Prop where
  pure_lower : ∀ p ∈ (d 0).closedDisk, ∀ θ, c₀⁻¹ ≤ ‖L.pureVec ((d 0).coord p) θ‖
  pure_upper : ∀ p ∈ (d 0).closedDisk, ∀ θ, ‖L.pureVec ((d 0).coord p) θ‖ ≤ c₀
  mixed_le : ∀ p ∈ (d 0).closedDisk, ∀ θ, |L.mixedPure ((d 0).coord p) θ| ≤ c₀
  collar : ∃ W : Set M, IsOpen W ∧ (d 0).circle ⊆ W ∧
    (∀ i j : Fin N, i ≠ j →
      Disjoint ((d i.succ).circle ∩ (d j.succ).circle ∩ (d 0).closedDisk) W) ∧
    (∀ i : Fin N, ∀ p ∈ (d i.succ).circle ∩ (d 0).closedDisk ∩ W, ∀ θ,
      0 < (L.mixedPure ((d 0).coord p) θ * (d 0).dxL p ((d i.succ).Y p) +
          ‖L.pureVec ((d 0).coord p) θ‖ * (d 0).dyL p ((d i.succ).Y p)) ^ 2 +
        (d 0).curvDet (gam F + (d 0).sq fun p => a p ^ 2) ((d 0).coord p) *
          (d 0).dxL p ((d i.succ).Y p) ^ 2) ∧
    ∀ i : Fin N, ∀ p ∈ ((d i.succ).circle ∩ (d 0).closedDisk) \ W, ∀ θ,
      deriv (L.along ((d 0).coord p)) θ = 0 → T < L.mixedCross ((d 0).coord p) θ

/-- The hypotheses of Lemma 2.2 on the immersion, the normal, the list of disks and the amplitude. -/
structure PrimitiveData {N : ℕ} (F n : M → E 4) (d : Fin (N + 1) → CoordDisk M) (P : Set M)
    (a : M → ℝ) : Prop where
  imm : Imm F
  nonzero : NonzeroOn F univ
  finite : P.Finite
  disjoint : ∀ i, Disjoint P (d i).closedDisk
  normal : IsUnitNormalOn F n Pᶜ
  position : Position d
  boundary : BoundaryOn F n d univ
  hess_pos : ∀ p ∈ (d 0).closedDisk, 0 < (d 0).hess (gam F) p
  smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a
  pos : ∀ p ∈ (d 0).carrier, 0 < a p
  zero : ∀ p ∉ (d 0).carrier, a p = 0

end SurfaceEmbedding
