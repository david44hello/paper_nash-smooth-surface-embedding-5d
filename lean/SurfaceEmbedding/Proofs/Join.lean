-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Isotopy

@[expose] public section

/-!
# Maps with extra coordinates
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {k : ℕ}

theorem inner_join (x x' : E 4) (y y' : E k) :
    inner ℝ (join x y) (join x' y') = inner ℝ x x' + inner ℝ y y' := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add]
  simp [join]

theorem join_add (x x' : E 4) (y y' : E k) : join (x + x') (y + y') = join x y + join x' y' := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [join]

theorem join_smul (c : ℝ) (x : E 4) (y : E k) : join (c • x) (c • y) = c • join x y := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [join]

theorem norm_join_sq (x : E 4) (y : E k) : ‖join x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_join]

theorem join_sub (x x' : E 4) (y y' : E k) : join (x - x') (y - y') = join x y - join x' y' := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [join]

/-- Changing only the first four coordinates changes the distance by that amount. -/
theorem dist_join_left (x x' : E 4) (y : E k) : dist (join x y) (join x' y) = dist x x' := by
  have h : ‖join (x - x') (y - y)‖ ^ 2 = ‖x - x'‖ ^ 2 := by rw [norm_join_sq]; simp
  rw [dist_eq_norm, dist_eq_norm, ← join_sub]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The first four coordinates, as a linear inclusion. -/
noncomputable def joinLeft (k : ℕ) : E 4 →L[ℝ] E (4 + k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => join x (0 : E k)
      map_add' := fun x x' => by rw [← join_add, add_zero]
      map_smul' := fun c x => by rw [RingHom.id_apply, ← join_smul, smul_zero] }

/-- The extra coordinates, as a linear inclusion. -/
noncomputable def joinRight (k : ℕ) : E k →L[ℝ] E (4 + k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => join (0 : E 4) y
      map_add' := fun x x' => by rw [← join_add, add_zero]
      map_smul' := fun c x => by rw [RingHom.id_apply, ← join_smul, smul_zero] }

theorem join_eq (x : E 4) (y : E k) : join x y = joinLeft k x + joinRight k y := by
  change _ = join x 0 + join 0 y
  rw [← join_add, add_zero, zero_add]

/-- Pairs of vectors and joined vectors, as a linear map. -/
noncomputable def joinPair (k : ℕ) : E 4 × E k →L[ℝ] E (4 + k) :=
  (joinLeft k).comp (ContinuousLinearMap.fst ℝ _ _) +
    (joinRight k).comp (ContinuousLinearMap.snd ℝ _ _)

theorem joinPair_apply (z : E 4 × E k) : joinPair k z = join z.1 z.2 := (join_eq z.1 z.2).symm

set_option synthInstance.maxHeartbeats 200000 in
theorem isClosedEmbedding_joinPair (k : ℕ) : IsClosedEmbedding (joinPair k) := by
  refine LinearMap.isClosedEmbedding_of_injective (f := (joinPair k).toLinearMap) ?_
  refine LinearMap.ker_eq_bot'.mpr fun z hz => ?_
  have h1 : join z.1 z.2 = 0 := by rw [← joinPair_apply]; exact hz
  have h2 := norm_join_sq z.1 z.2
  rw [h1, norm_zero] at h2
  have h3 : ‖z.1‖ = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖, norm_nonneg z.1]
  have h4 : ‖z.2‖ = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖, norm_nonneg z.2]
  exact Prod.ext (norm_eq_zero.mp h3) (norm_eq_zero.mp h4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

theorem isEmbedding_join_iff {F : M → E 4} {u : M → E k} :
    IsEmbedding (fun p => join (F p) (u p)) ↔ IsEmbedding fun p => (F p, u p) := by
  have h : (fun p => join (F p) (u p)) = joinPair k ∘ fun p => (F p, u p) :=
    funext fun p => (joinPair_apply (F p, u p)).symm
  rw [h]
  exact (isClosedEmbedding_joinPair k).isEmbedding.of_comp_iff

theorem smooth_join {F : M → E 4} {u : M → E k} (hF : Smooth F) (hu : Smooth u) :
    Smooth fun p => join (F p) (u p) := by
  have h : (fun p => join (F p) (u p)) = fun p => joinLeft k (F p) + joinRight k (u p) :=
    funext fun p => join_eq (F p) (u p)
  rw [h]
  exact ((joinLeft k).contDiff.contMDiff.comp hF).add ((joinRight k).contDiff.contMDiff.comp hu)

/-- The derivative of a map followed by a linear map. -/
theorem dmap_clm_comp {m n : ℕ} (L : E m →L[ℝ] E n) {f : M → E m} (hf : Smooth f) (p : M)
    (v : TangentSpace (𝓡 2) p) : dmap (fun p => L (f p)) p v = L (dmap f p v) := by
  have h1 : MDifferentiableAt (𝓡 m) (𝓡 n) L (f p) := L.differentiableAt.mdifferentiableAt
  have h3 := mfderiv_comp p h1 (hf.mdifferentiableAt p)
  have h4 : mfderiv (𝓡 m) (𝓡 n) L (f p) = L := by
    rw [mfderiv_eq_fderiv]
    exact L.fderiv
  unfold dmap
  change mfderiv (𝓡 2) (𝓡 n) (L ∘ f) p v = _
  rw [h3, h4]
  rfl

theorem dmap_join {F : M → E 4} {u : M → E k} (hF : Smooth F) (hu : Smooth u) (p : M)
    (v : TangentSpace (𝓡 2) p) :
    dmap (fun p => join (F p) (u p)) p v = join (dmap F p v) (dmap u p v) := by
  have h : (fun p => join (F p) (u p)) =
      (fun p => joinLeft k (F p)) + fun p => joinRight k (u p) :=
    funext fun p => join_eq (F p) (u p)
  have h1 : Smooth fun p => joinLeft k (F p) := (joinLeft k).contDiff.contMDiff.comp hF
  have h2 : Smooth fun p => joinRight k (u p) := (joinRight k).contDiff.contMDiff.comp hu
  rw [h, join_eq, ← dmap_clm_comp _ hF, ← dmap_clm_comp _ hu]
  unfold dmap
  rw [mfderiv_add (h1.mdifferentiableAt p) (h2.mdifferentiableAt p)]
  rfl

variable [IsManifold (𝓡 2) ∞ M]

/-- If `F` is isometric for `g - du·du`, then `(F, u)` is isometric for `g`. -/
theorem isoEmb_join {g h : Met M} {F : M → E 4} {u : M → E k} (hu : Smooth u) (hF : LiftEmb u F)
    (hi : Iso h F) (hh : ∀ p v w, h.inner p v w = g.inner p v w - gam u p v w) :
    IsoEmb g fun p => join (F p) (u p) := by
  refine ⟨⟨smooth_join hF.1.1 hu, fun p v w => ?_⟩, isEmbedding_join_iff.mpr hF.2⟩
  rw [dmap_join hF.1.1 hu, dmap_join hF.1.1 hu, inner_join, hi.2 p v w, hh p v w]
  exact sub_add_cancel _ _

end SurfaceEmbedding
