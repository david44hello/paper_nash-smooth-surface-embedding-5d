-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All
public import SurfaceEmbedding.Proofs.MeanCurvature
public import SurfaceEmbedding.Proofs.ProjectivePlane

@[expose] public section

/-!
# The lower bound in Theorem 1.1

A positively curved surface that is isometrically immersed in `ℝ⁴` has a normal field without zeros,
so its normal Euler number is zero. By Massey's theorem this is impossible for an embedded projective
plane. Smaller dimensions are contained in `ℝ⁴`.
-/

namespace SurfaceEmbedding

open Set Topology Manifold
open scoped Manifold ContDiff

universe u

/-- The isometric inclusion of `ℝᵐ` in `ℝⁿ` for `m ≤ n`. -/
theorem exists_linearIsometry_of_le {m n : ℕ} (h : m ≤ n) : Nonempty (E m →ₗᵢ[ℝ] E n) := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let c := EuclideanSpace.basisFun (Fin n) ℝ
  let L : E m →ₗ[ℝ] E n := b.toBasis.constr ℝ fun i => c (Fin.castLE h i)
  have hL : L ∘ b.toBasis = fun i => c (Fin.castLE h i) := by
    funext i
    exact b.toBasis.constr_basis ℝ _ i
  exact ⟨L.isometryOfOrthonormal (v := b.toBasis) (by simpa using b.orthonormal)
    (hL ▸ c.orthonormal.comp _ (Fin.castLE_injective h))⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

theorem dmap_comp_linearIsometry {m n : ℕ} (L : E m →ₗᵢ[ℝ] E n) {f : M → E m} (hf : Smooth f)
    (p : M) (v : TangentSpace (𝓡 2) p) : dmap (L ∘ f) p v = L (dmap f p v) := by
  have h1 : MDifferentiableAt (𝓡 m) (𝓡 n) L (f p) :=
    L.toContinuousLinearMap.differentiableAt.mdifferentiableAt
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 m) f p := (hf p).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp p h1 h2
  have h4 : mfderiv (𝓡 m) (𝓡 n) L (f p) = L.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact L.toContinuousLinearMap.fderiv
  unfold dmap
  rw [h3, h4]
  rfl

theorem IsoEmb.comp_linearIsometry [IsManifold (𝓡 2) ∞ M] {m n : ℕ} (L : E m →ₗᵢ[ℝ] E n)
    {g : Met M} {f : M → E m} (hf : IsoEmb g f) : IsoEmb g (L ∘ f) := by
  refine ⟨⟨L.toContinuousLinearMap.contDiff.contMDiff.comp hf.1.1, fun p v w => ?_⟩,
    L.isometry.isEmbedding.comp hf.2⟩
  rw [dmap_comp_linearIsometry L hf.1.1, dmap_comp_linearIsometry L hf.1.1, L.inner_map_map]
  exact hf.1.2 p v w

theorem Iso.imm [IsManifold (𝓡 2) ∞ M] {n : ℕ} {g : Met M} {f : M → E n} (hf : Iso g f) :
    Imm f := by
  refine ⟨hf.1, fun p => (injective_iff_map_eq_zero _).mpr fun v hv => ?_⟩
  by_contra hne
  have h1 := g.pos p v hne
  rw [← hf.2 p v v, hv, inner_zero_left] at h1
  exact lt_irrefl _ h1

/-- A metric of positive curvature on the projective plane has no smooth isometric embedding in `ℝ⁴`. The mean
curvature vector has no zero, so the normal Euler number is zero, which Massey's theorem excludes. -/
theorem not_isoEmb_of_positive_curvature (hMassey : MasseyProjectivePlane.{u}) {M : Type u}
    [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] (hM : Nonempty (M ≃ₜ RP2)) {g : Met M} (hK : ∀ p, 0 < gaussK g p) :
    ¬ ∃ f : M → E 4, IsoEmb g f := by
  rintro ⟨f, hf⟩
  have h := hMassey M hM f ⟨hf.1.imm, hf.2⟩ 0 (hasNormalEuler_zero_of_gaussK_pos hf.1 hK)
  omega

/-- Theorem 1.1, second sentence, from Massey's theorem. -/
theorem lowerBound (hMassey : MasseyProjectivePlane.{0}) : Paper.LowerBound := by
  obtain ⟨M, i1, i2, i3, i4, i5, i6, i7, g, hM, hK⟩ := exists_positive_projective_plane
  refine ⟨M, i1, i2, i3, i4, i5, i6, i7, g, fun m hm => ?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨L⟩ := exists_linearIsometry_of_le hm
  have h1 := hf.comp_linearIsometry L
  have h2 := hMassey M hM (L ∘ f) ⟨h1.1.imm, h1.2⟩ 0 (hasNormalEuler_zero_of_gaussK_pos h1.1 hK)
  omega

end SurfaceEmbedding
