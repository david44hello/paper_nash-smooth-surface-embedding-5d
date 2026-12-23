-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Asymptotics
public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Embed

@[expose] public section

/-!
# The lifts stay embedded under an oblique oscillation

Let `f_z → F` uniformly, and let `df_z - dF` be, up to `o(1)`, bounded with values in a plane field
that is complementary to `dF(TM)`. A linear projection along the plane at one point then controls all
nearby derivatives. So the straight interpolations of the lifts are embeddings for small `z`.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

/-- Near each point some linear projection to `ℝ²` is injective on `dF(TM)` and does not see the
difference of the derivatives of `f_z` and `F`, up to small errors. -/
def ObliqueNear (F : M → E 4) (f : ℝ → M → E 4) : Prop :=
  ∀ p₀ : M, ∃ π : E 4 →L[ℝ] E 2, Function.Injective (fun v => π (dmap F p₀ v)) ∧
    ∀ ε > 0, ∃ V ∈ 𝓝 p₀, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p ∈ V,
      ‖π.comp (fderiv ℝ (f z ∘ (chartAt (E 2) p₀).symm) (chartAt (E 2) p₀ p) -
        fderiv ℝ (F ∘ (chartAt (E 2) p₀).symm) (chartAt (E 2) p₀ p))‖ < ε

/-- The straight interpolations of the lifts are embeddings for small `z`. -/
theorem lift_interpolation_embeds [T2Space M] [CompactSpace M] {F : M → E 4} {k : ℕ} {u : M → E k}
    (hu : Smooth u) (hF : LiftEmb u F) {f : ℝ → M → E 4} (hf : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (f z))
    (h0 : TendstoUniformly f F (𝓝[>] 0)) (hob : ObliqueNear F f) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, LiftEmb u (fun p => F p + s • (f z p - F p)) :=
  Oblique.eventually_liftEmb hu hF hf h0 fun p₀ =>
    let ⟨_, hπ, h⟩ := hob p₀
    Oblique.local_injective hF.1.1 hf p₀ hπ h

/-- Where the Hessian of `x` in the direction `∂_y` is positive, the plane `span(F_y, F_yy)ᗮ` is
complementary to the tangent plane. -/
theorem loopPlane_disjoint_of_hess {F : M → E 4} (hF : Imm F) (d : CoordDisk M) {p : M}
    (hp : p ∈ d.closedDisk) (h : 0 < d.hess (gam F) p) :
    Disjoint (loopPlane (d.coord p, jet (d.read F) (d.coord p)))
      (LinearMap.range (fderiv ℝ (d.read F) (d.coord p)).toLinearMap) :=
  Oblique.loopPlane_disjoint hF.1 d hp h

/-- The first-order asymptotics of a realized velocity loop give the oblique estimate. -/
theorem obliqueNear_of_asymptotics [T2Space M] [CompactSpace M] {F : M → E 4} (hF : Imm F)
    {d : CoordDisk M} {a : M → ℝ} (L : VelocityLoop F d a)
    (hhess : ∀ p ∈ d.closedDisk, 0 < d.hess (gam F) p) {f : ℝ → M → E 4}
    (hf : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (f z))
    (hx : TendstoUniformlyOn (fun z x => pdv 0 (d.read (f z)) x - L.lead x (x 0 / z)) 0 (𝓝[>] 0)
      (d.coord '' d.carrier))
    (hy : TendstoUniformlyOn (fun z x => pdv 1 (d.read (f z)) x - pdv 1 (d.read F) x) 0 (𝓝[>] 0)
      (d.coord '' d.carrier))
    (hext : TendstoCq 2 f F d.carrierᶜ) : ObliqueNear F f :=
  Oblique.oblique_of_asymptotics hF L hhess hf hx hy hext

end SurfaceEmbedding
