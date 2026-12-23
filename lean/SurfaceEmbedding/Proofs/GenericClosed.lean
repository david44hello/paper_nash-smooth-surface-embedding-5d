-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.TensorBasics
public import SurfaceEmbedding.Proofs.Join
public import SurfaceEmbedding.Proofs.GenericClosed.BadSets
public import SurfaceEmbedding.Proofs.GenericClosed.ShortStep

@[expose] public section

/-!
# Generic perturbation of a short map of a closed surface

Let `h` be a smooth embedding of the surface in a Euclidean space. We add `hᵢ cᵢ` to the map, one
coordinate `hᵢ` after the other, with small vectors `cᵢ` in general position. After all steps a
double point is a double point of `h`, and a degenerate direction of the first four coordinates is a
degenerate direction of `h`.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

namespace GenericClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  [SecondCountableTopology M] [CompactSpace M] {n k : ℕ}

/-- The steps for the coordinates `hᵢ` with `i` in a finite set. -/
theorem exists_generic_finset (g : Met M) (hk : 1 ≤ k) {f : M → E (4 + k)} (hf : Short g f)
    {h : M → E n} (hh : Smooth h) (s : Finset (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f' : M → E (4 + k), Short g f' ∧ (∀ p, dist (f' p) (f p) < ε) ∧
      (∀ p q, f' p = f' q → ∀ i ∈ s, h p i = h q i) ∧
      ∀ p (v : TangentSpace (𝓡 2) p), joinFst k (dmap f' p v) = 0 → ∀ i ∈ s, dmap h p v i = 0 := by
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨f, hf, fun p => by simpa using hε, by simp, by simp⟩
  | insert i s _ ih =>
    obtain ⟨f₁, h1, h2, h3, h4⟩ := ih (half_pos hε)
    obtain ⟨δ, hδ, hs⟩ := exists_short_add g h1 hh i (half_pos hε)
    obtain ⟨c, hc, c1, c2⟩ := exists_generic_vector hk h1.1 hh i hδ
    obtain ⟨s1, s2⟩ := hs c hc
    refine ⟨fun p => f₁ p + h p i • c, s1, fun p => ?_, fun p q hpq => ?_, fun p v hv => ?_⟩
    · exact (dist_triangle _ (f₁ p) _).trans_lt ((add_lt_add (s2 p) (h2 p)).trans_eq (add_halves ε))
    · have h5 := c1 p q hpq
      have h6 : f₁ p = f₁ q := by
        have h7 : f₁ p + h p i • c = f₁ q + h q i • c := hpq
        rw [h5] at h7
        exact add_right_cancel h7
      exact Finset.forall_mem_insert _ _ _ |>.mpr ⟨h5, h3 p q h6⟩
    · rw [dmap_add_smul h1.1 hh] at hv
      have h5 := c2 p v hv
      rw [h5, zero_smul, add_zero] at hv
      exact Finset.forall_mem_insert _ _ _ |>.mpr ⟨h5, h4 p v hv⟩

end GenericClosed

open GenericClosed in
/-- On a closed surface a smooth strictly short map into `ℝ⁴⁺ᵏ`, `k ≥ 1`, is a uniform limit of
strictly short embeddings whose first four coordinates are an immersion. -/
theorem exists_generic_near {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] (g : Met M)
    {k : ℕ} (hk : 1 ≤ k) {f : M → E (4 + k)} (hf : Short g f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : M → E 4) (w : M → E k), Smooth w ∧ LiftEmb w F ∧ Short g (fun p => join (F p) (w p)) ∧
      ∀ p, dist (join (F p) (w p)) (f p) < ε := by
  obtain ⟨n, h, hh, he, hi⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := M)
  obtain ⟨f', h1, h2, h3, h4⟩ := exists_generic_finset g hk hf hh Finset.univ hε
  have hj : (fun p => join (joinFst k (f' p)) (joinSnd k (f' p))) = f' :=
    funext fun p => join_fst_snd (f' p)
  have hinj : Function.Injective f' := fun p q hpq =>
    he.injective (by ext i; exact h3 p q hpq i (Finset.mem_univ i))
  have hemb : IsEmbedding f' := ((ContMDiff.continuous h1.1).isClosedEmbedding hinj).isEmbedding
  refine ⟨fun p => joinFst k (f' p), fun p => joinSnd k (f' p),
    (joinSnd k).contDiff.contMDiff.comp h1.1,
    ⟨⟨(joinFst k).contDiff.contMDiff.comp h1.1, fun p => ?_⟩, ?_⟩, ?_, fun p => ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    rw [dmap_clm_comp _ h1.1] at hv
    have h5 : dmap h p v = 0 := by ext i; exact h4 p v hv i (Finset.mem_univ i)
    exact (injective_iff_map_eq_zero (dmap h p)).mp (hi p) v h5
  · refine isEmbedding_join_iff.mp ?_
    rw [hj]
    exact hemb
  · rw [hj]; exact h1
  · rw [join_fst_snd]; exact h2 p

end SurfaceEmbedding
