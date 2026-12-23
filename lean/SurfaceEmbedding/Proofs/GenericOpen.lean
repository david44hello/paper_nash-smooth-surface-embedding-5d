-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Steps
public import SurfaceEmbedding.Proofs.FourAssembly
public import SurfaceEmbedding.Proofs.GenericClosed
public import SurfaceEmbedding.Proofs.GenericOpen.Family
public import SurfaceEmbedding.Proofs.GenericOpen.Steps

@[expose] public section

/-!
# Proposition 4.4 for open surfaces

A proper strictly short map into `ℝ⁴⁺ᵏ`, `k ≥ 1`, is approximated in the fine sense by a proper
strictly short embedding whose first four coordinates are an immersion.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

namespace GenericOpen

open GenericClosed

/-- A strictly short map into `ℝ⁴⁺ᵏ`, `k ≥ 1`, has in every fine neighbourhood a strictly short
injective map whose first four coordinates are an immersion. -/
theorem exists_generic_fine {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] (g : Met M) {k : ℕ} (hk : 1 ≤ k)
    {f₀ : M → E (4 + k)} (hf₀ : Short g f₀) {η : M → ℝ} (hη : Continuous η) (h0 : ∀ p, 0 < η p) :
    ∃ f : M → E (4 + k), Short g f ∧ Function.Injective f ∧ (∀ p, dist (f p) (f₀ p) < η p) ∧
      ∀ p (v : TangentSpace (𝓡 2) p), joinFst k (dmap f p v) = 0 → v = 0 := by
  obtain ⟨h, a, hh⟩ := exists_sepFamily (M := M)
  obtain ⟨F, hF0, hFs, hF⟩ := exists_sequence (P := Short g)
    (R := fun j => Step (h j) (a j) fun p => (1 / 2) ^ (j + 1) * η p)
    (fun j f hf => exists_step g hk hf (hh.smooth j) (hh.hasCompactSupport j) (a j)
      (continuous_const.mul hη) fun p => mul_pos (by positivity) (h0 p)) hf₀
  obtain ⟨f, hf⟩ := exists_limit hF hh.locallyFinite
  have hd : ∀ p, ∃ N, ∀ j ≥ N, F j =ᶠ[𝓝 p] f := fun p => eventually_atTop.mp (hf p)
  have hdm : ∀ p j, F j =ᶠ[𝓝 p] f → dmap (F j) p = dmap f p := fun p j hj => hj.mfderiv_eq
  refine ⟨f, ⟨fun p => ?_, fun p v hv => ?_⟩, fun p q hpq => hh.point p q fun j => ?_, fun p => ?_,
    fun p v hv => hh.dir p v fun j => ?_⟩
  · obtain ⟨N, hN⟩ := hd p
    exact ((hFs N).1 p).congr_of_eventuallyEq (hN N le_rfl).symm
  · obtain ⟨N, hN⟩ := hd p
    rw [← hdm p N (hN N le_rfl)]
    exact (hFs N).2 p v hv
  · obtain ⟨N, hN⟩ := hd p
    obtain ⟨N', hN'⟩ := hd q
    refine point_of_steps hF (max (max N N') (j + 1)) ?_ j (by omega)
    rw [(hN _ (by omega)).eq_of_nhds, (hN' _ (by omega)).eq_of_nhds, hpq]
  · obtain ⟨N, hN⟩ := hd p
    have h1 := dist_le_of_steps hF p N
    rw [(hN N le_rfl).eq_of_nhds, hF0] at h1
    refine h1.trans_lt (mul_lt_of_lt_one_left (h0 p) ?_)
    have : (0 : ℝ) < (1 / 2) ^ N := by positivity
    linarith
  · obtain ⟨N, hN⟩ := hd p
    refine dir_of_steps hF v (max N (j + 1)) ?_ j (by omega)
    rw [hdm p _ (hN _ (by omega))]
    exact hv

/-- The residual metric `g - du·du` of a strictly short map `(F, u)`. -/
theorem exists_residual_met {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold (𝓡 2) ∞ M] (g : Met M) {k : ℕ} {F : M → E 4} {u : M → E k} (hF : Smooth F)
    (hu : Smooth u) (hs : Short g fun p => join (F p) (u p)) :
    ∃ h : Met M, (∀ p v w, h.inner p v w = g.inner p v w - gam u p v w) ∧ Short h F := by
  have h1 : ∀ p (v : TangentSpace (𝓡 2) p), v ≠ 0 →
      inner ℝ (dmap F p v) (dmap F p v) + gam u p v v < g.inner p v v := fun p v hv => by
    have h2 := hs.2 p v hv
    rwa [dmap_join hF hu, inner_join] at h2
  obtain ⟨h, hh⟩ := exists_met ((isSmoothSym_met g).sub (isSmoothSym_gam hu)) fun p v hv => by
    have h2 := h1 p v hv
    have h3 : 0 ≤ inner ℝ (dmap F p v) (dmap F p v) := real_inner_self_nonneg
    change 0 < g.inner p v v - gam u p v v
    linarith
  have h4 : ∀ p v w, h.inner p v w = g.inner p v w - gam u p v w := fun p v w => by
    rw [hh p]; rfl
  refine ⟨h, h4, hF, fun p v hv => ?_⟩
  rw [h4]
  linarith [h1 p v hv]

end GenericOpen

open GenericClosed GenericOpen in
/-- Proposition 4.4 for open surfaces. -/
theorem proposition44Open : Paper.Proposition44Open := by
  intro M _ _ _ _ _ _ g k hk f₀ hf₀ hp η hη h0
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_generic_fine g hk hf₀ (hη.min continuous_const)
    fun p => lt_min (h0 p) one_pos
  have hj : (fun p => join (joinFst k (f p)) (joinSnd k (f p))) = f :=
    funext fun p => join_fst_snd (f p)
  have hprop : IsProperMap f :=
    IsProperMap.of_dist_lt hp (ContMDiff.continuous h1.1) fun p => (h3 p).trans_le (min_le_right _ _)
  have hemb : IsEmbedding f :=
    (IsClosedEmbedding.of_continuous_injective_isClosedMap hprop.continuous h2
      hprop.isClosedMap).isEmbedding
  have hF : Smooth fun p => joinFst k (f p) := (joinFst k).contDiff.contMDiff.comp h1.1
  have hu : Smooth fun p => joinSnd k (f p) := (joinSnd k).contDiff.contMDiff.comp h1.1
  obtain ⟨h, h5, h6⟩ := exists_residual_met g hF hu (by rw [hj]; exact h1)
  refine ⟨fun p => joinFst k (f p), fun p => joinSnd k (f p), h, hu, ⟨⟨hF, fun p => ?_⟩, ?_⟩, ?_, ?_,
    fun p => ?_, h5, h6⟩
  · refine (injective_iff_map_eq_zero _).mpr fun v hv => h4 p v ?_
    rwa [dmap_clm_comp _ h1.1] at hv
  · refine isEmbedding_join_iff.mp ?_
    rw [hj]
    exact hemb
  · rw [hj]; exact h1
  · rw [hj]; exact hprop
  · rw [join_fst_snd]; exact (h3 p).trans_le (min_le_left _ _)

end SurfaceEmbedding
