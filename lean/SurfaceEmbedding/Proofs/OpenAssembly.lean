-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.FourAssembly
public import SurfaceEmbedding.Proofs.Join

@[expose] public section

/-!
# Theorem 1.1 (2), open surfaces, from the propositions
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

/-- Theorem 1.1 (2). -/
theorem openApproximation (h21 : Proposition21.{u}) (h44 : Proposition44Open.{u})
    (hno : NormalOfOpen.{u}) (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] : OpenApproximation M := by
  intro hM g m hm f₀ hs hp η hc h0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ m by omega)
  obtain ⟨F, w, h, hw, hF, -, hFp, hFd, hh, hsh⟩ := h44 M hM g k (by omega) f₀ hs hp
    (fun p => η p / 2) (hc.div_const 2) fun p => half_pos (h0 p)
  obtain ⟨n, hn⟩ := hno M F hM hF.1
  obtain ⟨f, h1, h2, h3, -⟩ := h21 M (Or.inr hM) h F n k w hw hF hsh hn (fun p => min (η p / 2) 1)
    ((hc.div_const 2).min continuous_const) fun p => lt_min (half_pos (h0 p)) one_pos
  have h4 := isoEmb_join hw h1 h2 hh
  refine ⟨_, h4, IsProperMap.of_dist_lt hFp h4.2.continuous fun p => ?_, fun p => ?_⟩
  · rw [dist_join_left]
    exact (h3 p).trans_le (min_le_right _ _)
  · have h5 := dist_triangle (join (f p) (w p)) (join (F p) (w p)) (f₀ p)
    rw [dist_join_left] at h5
    have h6 := (h3 p).trans_le (min_le_left _ _)
    have h7 := hFd p
    linarith

end SurfaceEmbedding
