-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.ShortSmoothing
public import SurfaceEmbedding.Proofs.GenericClosed
public import SurfaceEmbedding.Proofs.ClosedStarting.Bump

@[expose] public section

/-!
# Proposition 4.4 for closed surfaces

A small bump in one extra coordinate makes the curvature of the residual metric negative at one
point of each component.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

/-- Changing only the extra coordinates changes the distance by that amount. -/
theorem ClosedStarting.dist_join_right {k : ℕ} (x : E 4) (y y' : E k) :
    dist (join x y) (join x y') = dist y y' := by
  have h : ‖join (x - x) (y - y')‖ ^ 2 = ‖y - y'‖ ^ 2 := by rw [norm_join_sq]; simp
  rw [dist_eq_norm, dist_eq_norm, ← join_sub]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

open ClosedStarting in
/-- The bump. The extra coordinates change by a small amount, and the residual metric becomes
negatively curved at a point of each component. -/
theorem exists_negative_residual {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] (g : Met M)
    {k : ℕ} (hk : 1 ≤ k) {F : M → E 4} {w : M → E k} (hw : Smooth w) (hF : LiftEmb w F)
    (hs : Short g fun p => join (F p) (w p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w' : M → E k) (h : Met M), Smooth w' ∧ LiftEmb w' F ∧
      Short g (fun p => join (F p) (w' p)) ∧ (∀ p, dist (w' p) (w p) < ε) ∧
      (∀ p v v', h.inner p v v' = g.inner p v v' - gam w' p v v') ∧ Short h F ∧
      ∀ p, ∃ p' ∈ connectedComponent p, gaussK h p' < 0 := by
  obtain ⟨S, hS⟩ := exists_finset_components (M := M)
  obtain ⟨w', h1, h2, h3⟩ := exists_bumps hk ⟨hw, hF, hs⟩ S ε hε
  obtain ⟨h, hh⟩ := exists_met (T := resT g w')
    ((isSmoothSym_met g).sub (isSmoothSym_gam h1.1)) h1.isPos
  refine ⟨w', h, h1.1, h1.2.1, h1.2.2, h2, fun p v v' => ?_,
    ⟨hF.1.1, fun p v hv => ?_⟩, fun p => ?_⟩
  · rw [hh]
    rfl
  · rw [hh, real_inner_self_eq_norm_sq]
    exact h1.lt_resT hv
  · obtain ⟨q, hq, hqp⟩ := hS p
    refine ⟨q, hqp, ?_⟩
    have h4 : metMat h (chartAt (E 2) q) = tenMat (resT g w') (chartAt (E 2) q) := by
      funext x
      ext i j
      simp only [metMat, tenMat, hh]
    rw [gaussK, h4]
    exact h3 q hq

/-- Proposition 4.4 for closed surfaces. -/
theorem proposition44Closed : Paper.Proposition44Closed := by
  intro M _ _ _ _ _ _ g k hk f₀ hf₀ ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨f, hf, hd⟩ := exists_short_near g hf₀ hε3
  obtain ⟨F, w, hw, hF, hs, hd'⟩ := exists_generic_near g hk hf hε3
  obtain ⟨u, h, h1, h2, h3, h4, h5, h6, h7⟩ := exists_negative_residual g hk hw hF hs hε3
  refine ⟨F, u, h, h1, h2, h3, fun p => ?_, h5, h6, h7⟩
  have h8 := dist_triangle4 (join (F p) (u p)) (join (F p) (w p)) (f p) (f₀ p)
  rw [ClosedStarting.dist_join_right] at h8
  linarith [h4 p, hd p, hd' p]

end SurfaceEmbedding
