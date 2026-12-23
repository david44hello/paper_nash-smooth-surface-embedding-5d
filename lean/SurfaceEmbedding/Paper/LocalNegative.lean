-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.GaussFormula
public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# Lemma 3.2, a disk with prescribed second fundamental form
-/

namespace SurfaceEmbedding.Paper

open Set Topology
open scoped ContDiff

/-- A smooth family of symmetric matrices `G δ` on the ball of radius `R` that starts at `G₀` and equals `G₀`
near the centre, on a neighbourhood that does not depend on `δ`. If `G₀` is positive definite, then so is `G δ`
on a smaller ball for small `δ`. -/
structure MetricFamily (R : ℝ) (G₀ : E 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (G : ℝ → E 2 → Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => G q.1 q.2 i j) (univ ×ˢ Metric.ball 0 R)
  symm : ∀ δ, ∀ x ∈ Metric.ball (0 : E 2) R, (G δ x).transpose = G δ x
  start : ∀ x ∈ Metric.ball (0 : E 2) R, G 0 x = G₀ x
  center : ∃ ρ > 0, ∀ δ, ∀ x ∈ Metric.ball (0 : E 2) ρ, G δ x = G₀ x

/-- The map `I` has the value `0`, the derivative `(1, 0)` and the second derivative
`κ(v₀² - v₁², 2 s v₀v₁)` in the last two coordinates at the centre. -/
structure CenterJet (κ s : ℝ) (I : E 2 → E 4) : Prop where
  value : I 0 = 0
  deriv : ∀ v : E 2, fderiv ℝ I 0 v = WithLp.toLp 2 ![v 0, v 1, 0, 0]
  second : ∀ v : E 2, fderiv ℝ (fderiv ℝ I) 0 v v =
    WithLp.toLp 2 ![0, 0, κ * (v 0 ^ 2 - v 1 ^ 2), 2 * κ * s * (v 0 * v 1)]

/-- Lemma 3.2 in coordinates. `G₀` is a metric matrix that is the identity to first order at the centre, with
negative curvature there, and `s = ± 1`. On a smaller disk there is a smooth injective isometric map with the
prescribed second form at the centre. The radius `r` of this disk is chosen before the following families. For
every smooth family through `G₀` that equals `G₀` near the centre, there are such maps on the same disk for
small parameters. They depend smoothly on the parameter and start at the given one. -/
def Lemma32 : Prop :=
  ∀ (R : ℝ) (G₀ : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ), 0 < R → (s = 1 ∨ s = -1) →
    (∀ i j, ContDiffOn ℝ ∞ (fun x => G₀ x i j) (Metric.ball 0 R)) →
    (∀ x ∈ Metric.ball (0 : E 2) R, (G₀ x).PosDef) → G₀ 0 = 1 →
    (∀ i j, fderiv ℝ (fun x => G₀ x i j) 0 = 0) → curvLocal G₀ 0 < 0 →
    ∃ r > 0, r < R ∧ ∃ I : E 2 → E 4, ContDiffOn ℝ ∞ I (Metric.ball 0 r) ∧
      InjOn I (Metric.ball 0 r) ∧ (∀ x ∈ Metric.ball (0 : E 2) r, inducedMat I x = G₀ x) ∧
      CenterJet (√(-curvLocal G₀ 0 / 2)) s I ∧
      ∀ G : ℝ → E 2 → Matrix (Fin 2) (Fin 2) ℝ, MetricFamily R G₀ G →
        ∃ δ₀ > 0, ∃ J : ℝ → E 2 → E 4,
          ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => J q.1 q.2) (Ioo (-δ₀) δ₀ ×ˢ Metric.ball 0 r) ∧
          (∀ x ∈ Metric.ball (0 : E 2) r, J 0 x = I x) ∧
          ∀ δ ∈ Ioo (-δ₀) δ₀, InjOn (J δ) (Metric.ball 0 r) ∧
            (∀ x ∈ Metric.ball (0 : E 2) r, inducedMat (J δ) x = G δ x) ∧
            CenterJet (√(-curvLocal G₀ 0 / 2)) s (J δ)

end SurfaceEmbedding.Paper
