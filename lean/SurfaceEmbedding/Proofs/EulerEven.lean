-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.NormalFields
public import SurfaceEmbedding.Proofs.EulerEven.Solutions

@[expose] public section

/-!
# Parity of the normal Euler number

By `normalEulerInvariant` the immersion may be replaced by a nearby generic one. For a generic immersion
the normal projection of a constant vector `w` has nondegenerate zeros, at the points where `w` is
tangent. Their number is even, by a count of the pairs `(p, q)` with `F p - F q = t w` for all `t > 0`.
No characteristic classes and no orientation of the surface are used.
-/

namespace SurfaceEmbedding

open Set Topology Filter Manifold
open scoped ContDiff Manifold

universe u

namespace EulerEven

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F s : M → E 4} {w : E 4} {p : M}

/-- The normal projection of `w` vanishes where `w` is tangent. -/
theorem proj_eq_zero_iff : NormalFields.proj F w p = 0 ↔ w ∈ range (dmap F p) := by
  rw [NormalFields.proj, Submodule.starProjection_apply_eq_zero_iff, normalSpace,
    Submodule.orthogonal_orthogonal]
  rfl

/-- A nonzero local index is odd. -/
theorem zeroIndex_cast (h : zeroIndex F s p ≠ 0) : ((zeroIndex F s p : ℤ) : ZMod 2) = 1 := by
  rw [zeroIndex] at h ⊢
  generalize SignType.sign (Matrix.det (Matrix.of fun i j : Fin 4 =>
    (![dmap F p (e 0), dmap F p (e 1), dmap s p (e 0), dmap s p (e 1)] i) j)) = σ at h ⊢
  cases σ
  · exact absurd rfl h
  · rfl
  · rfl

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M]

/-- A generic immersion has an even normal Euler number. -/
theorem exists_even_of_good (hF : Imm F) (hG : Good F w) (hw : w ≠ 0) :
    ∃ k : ℤ, HasNormalEuler F (2 * k) := by
  have hs : Smooth (NormalFields.proj F w) := NormalFields.contMDiff_proj hF w
  have hz : ∀ p, NormalFields.proj F w p = 0 → zeroIndex F (NormalFields.proj F w) p ≠ 0 := by
    intro p h0
    obtain ⟨φ, hφ, hp, h⟩ := hG.tangent p
    exact NormalFields.zeroIndex_proj_ne_zero hF hφ hp hs h0 h
  have hset : {p | NormalFields.proj F w p = 0} = {p | w ∈ range (dmap F p)} :=
    ext fun p => proj_eq_zero_iff
  have hpar := par_tangent hF hG hw
  rw [← hset] at hpar
  have h2 : ((∑ᶠ p ∈ {p | NormalFields.proj F w p = 0},
      zeroIndex F (NormalFields.proj F w) p : ℤ) : ZMod 2) = 0 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hpar.1, Int.cast_sum,
      Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2)) fun p hp =>
        zeroIndex_cast (hz p (hpar.1.mem_toFinset.1 hp))]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← ncard_eq_toFinset_card _ hpar.1]
    exact hpar.2
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
  exact ⟨k, _, ⟨hs.contMDiffOn, fun p _ => NormalFields.inner_proj F w p⟩, hpar.1, hz, hk⟩

end EulerEven

/-- **Existence and parity of the normal Euler number.** An immersion of a closed connected surface in
`ℝ⁴` has a normal field with nondegenerate zeros whose number, counted with sign, is even. -/
theorem normalEulerEven : NormalEulerEven.{u} := by
  intro M _ _ _ _ _ _ _ F hF
  have hw : (EuclideanSpace.single 3 1 : E 4) ≠ 0 := by simp
  obtain ⟨F₁, hF₁, hseg, hG⟩ := EulerEven.exists_good hF hw
  have h1 : Imm F₁ := by simpa using hseg 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨k, hk⟩ := EulerEven.exists_even_of_good h1 hG hw
  refine ⟨k, ?_⟩
  have h2 := normalEulerInvariant M (fun t p => F p + (1 - t) • (F₁ p - F p)) (2 * k) ?_
    (fun t ht => hseg (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by simpa using hk)
  · simpa using h2
  · have hF' : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 4) ∞ (fun z : ℝ × M => F z.2) :=
      hF.1.comp contMDiff_snd
    have hF₁' : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 4) ∞ (fun z : ℝ × M => F₁ z.2) :=
      hF₁.comp contMDiff_snd
    exact hF'.add ((contMDiff_const.sub contMDiff_fst).smul (hF₁'.sub hF'))

end SurfaceEmbedding
