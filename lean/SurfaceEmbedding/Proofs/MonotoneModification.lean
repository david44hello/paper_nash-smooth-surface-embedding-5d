-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Core
public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Embed
public import SurfaceEmbedding.Proofs.PreparedList

@[expose] public section

/-!
# A small monotone change of a map inside a coordinate ball

If a linear projection of the derivative has positive symmetric part on a convex set, then the map is
injective there. So a change inside a smaller ball keeps the lift injective on the ball. Pairs of points
with one point in the smaller ball and the other outside the ball stay apart, since the change is small.
All conditions are convex, so the straight segment is an isotopy.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

namespace MonotoneModification

section Plane

/-- A linear map of the plane with positive symmetric part after a projection is injective. -/
theorem injective_of_pos {A : E 4 →L[ℝ] E 2} {D : E 2 →L[ℝ] E 4}
    (h : ∀ v : E 2, v ≠ 0 → 0 < inner ℝ v (A (D v))) : Function.Injective D := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  have h1 := h v hne
  rw [hv, map_zero, inner_zero_right] at h1
  exact lt_irrefl _ h1

/-- A map of a convex set is injective if a projection of its derivative has positive symmetric part. -/
theorem injOn_of_pos {A : E 4 →L[ℝ] E 2} {G : E 2 → E 4} {S : Set (E 2)} (hS : Convex ℝ S)
    (hG : ∀ x ∈ S, DifferentiableAt ℝ G x)
    (h : ∀ x ∈ S, ∀ v : E 2, v ≠ 0 → 0 < inner ℝ v (A (fderiv ℝ G x v))) : InjOn G S := by
  intro x hx y hy hxy
  by_contra hne
  have hv : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hd : ∀ z ∈ S, HasFDerivWithinAt (fun z => (innerSL ℝ (y - x)) (A (G z)))
      ((innerSL ℝ (y - x)).comp (A.comp (fderiv ℝ G z))) S z := fun z hz =>
    ((innerSL ℝ (y - x)).hasFDerivAt.comp z
      (A.hasFDerivAt.comp z (hG z hz).hasFDerivAt)).hasFDerivWithinAt
  obtain ⟨z, hz, hmvt⟩ := domain_mvt hd hS hx hy
  have h1 := h z (hS.segment_subset hx hy hz) (y - x) hv
  rw [hxy, sub_self] at hmvt
  exact h1.ne hmvt

/-- The positivity of the symmetric part is a convex condition. -/
theorem inner_interp_pos {A : E 4 →L[ℝ] E 2} {D D' : E 2 →L[ℝ] E 4} {v : E 2} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : 0 < inner ℝ v (A (D v))) (h' : 0 < inner ℝ v (A (D' v))) :
    0 < inner ℝ v (A ((D + s • (D' - D)) v)) := by
  have h1 : inner ℝ v (A ((D + s • (D' - D)) v)) =
      (1 - s) * inner ℝ v (A (D v)) + s * inner ℝ v (A (D' v)) := by
    simp only [add_apply, smul_apply, sub_apply, map_add, map_smul, map_sub, inner_add_right,
      inner_smul_right, inner_sub_right]
    ring
  rw [h1]
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0]
    linarith
  · have h2 := mul_nonneg (sub_nonneg.mpr hs.2) h.le
    have h3 := mul_pos h0 h'
    linarith

end Plane

section Separation

variable {M : Type*} [TopologicalSpace M] {k : ℕ}

/-- An injective lift separates two disjoint compact sets: where `u` agrees, the values of `F` have a
positive distance. -/
theorem exists_separation {F : M → E 4} {u : M → E k} (hF : Continuous F) (hu : Continuous u)
    (hinj : ∀ p q, F p = F q → u p = u q → p = q) {K L : Set M} (hK : IsCompact K) (hL : IsCompact L)
    (hKL : Disjoint K L) :
    ∃ ε > 0, ∀ p ∈ K, ∀ q ∈ L, u p = u q → ε ≤ dist (F p) (F q) := by
  set S : Set (M × M) := (K ×ˢ L) ∩ {z | u z.1 = u z.2} with hS
  have hSc : IsCompact S := (hK.prod hL).inter_right
    (isClosed_eq (hu.comp continuous_fst) (hu.comp continuous_snd))
  rcases S.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun p hp q hq h =>
      (eq_empty_iff_forall_notMem.mp he (p, q) ⟨⟨hp, hq⟩, h⟩).elim⟩
  · obtain ⟨z, hz, hmin⟩ := hSc.exists_isMinOn hne
      ((hF.comp continuous_fst).dist (hF.comp continuous_snd)).continuousOn
    refine ⟨dist (F z.1) (F z.2), dist_pos.mpr fun h => ?_, fun p hp q hq h =>
      isMinOn_iff.mp hmin (p, q) ⟨⟨hp, hq⟩, h⟩⟩
    have h1 : z.1 = z.2 := hinj _ _ h hz.2
    exact disjoint_left.mp hKL hz.1.1 (h1 ▸ hz.1.2)

end Separation

section Segment

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

open Oblique

omit [TopologicalSpace M] [ChartedSpace (E 2) M] in
/-- A point of the segment is close to its starting point. -/
theorem dist_interp_le {F F' : M → E 4} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p : M) :
    dist (interp F F' s p) (F p) ≤ dist (F' p) (F p) := by
  rw [dist_eq_norm, dist_eq_norm, interp, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

omit [TopologicalSpace M] [ChartedSpace (E 2) M] in
/-- Where the two maps agree the segment is constant. -/
theorem interp_eq {F F' : M → E 4} (s : ℝ) {p : M} (h : F' p = F p) : interp F F' s p = F p := by
  rw [interp, h, sub_self, smul_zero, add_zero]

/-- The positivity of the symmetric part along the segment. -/
theorem interp_pos {F F' : M → E 4} (hF : Smooth F) (hF' : Smooth F')
    {φ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    {A : E 4 →L[ℝ] E 2} {S : Set (E 2)} (hS : S ⊆ φ.target)
    (h : ∀ x ∈ S, ∀ v : E 2, v ≠ 0 → 0 < inner ℝ v (A (fderiv ℝ (F ∘ φ.symm) x v)))
    (h' : ∀ x ∈ S, ∀ v : E 2, v ≠ 0 → 0 < inner ℝ v (A (fderiv ℝ (F' ∘ φ.symm) x v)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∀ x ∈ S, ∀ v : E 2, v ≠ 0 →
      0 < inner ℝ v (A (fderiv ℝ (interp F F' s ∘ φ.symm) x v)) := by
  intro x hx v hv
  rw [fderiv_interp hF hF' s hφ (hS hx)]
  exact inner_interp_pos hs (h x hx v hv) (h' x hx v hv)

/-- A map with a positive projected derivative on a convex coordinate set is injective there. -/
theorem injOn_image {G : M → E 4} (hG : Smooth G) {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {A : E 4 →L[ℝ] E 2} {S : Set (E 2)}
    (hS : S ⊆ φ.target) (hc : Convex ℝ S)
    (h : ∀ x ∈ S, ∀ v : E 2, v ≠ 0 → 0 < inner ℝ v (A (fderiv ℝ (G ∘ φ.symm) x v))) :
    InjOn G (φ.symm '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  rw [injOn_of_pos hc (fun z hz => differentiableAt_read hG hφ (hS hz)) h hx hy hxy]

/-- A map with a positive projected derivative on a coordinate set is an immersion there. -/
theorem injective_dmap_image {G : M → E 4} (hG : Smooth G) {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {A : E 4 →L[ℝ] E 2} {S : Set (E 2)}
    (hS : S ⊆ φ.target)
    (h : ∀ x ∈ S, ∀ v : E 2, v ≠ 0 → 0 < inner ℝ v (A (fderiv ℝ (G ∘ φ.symm) x v))) :
    ∀ p ∈ φ.symm '' S, Function.Injective (dmap G p) := by
  rintro _ ⟨x, hx, rfl⟩
  refine injective_dmap hG hφ (φ.map_target (hS hx)) ?_
  rw [φ.right_inv (hS hx)]
  exact injective_of_pos (h x hx)

/-- The global step: a map that agrees with `F` off a closed set `K`, is an injective immersion on a set
`B` around `K`, and moves the points of `K` by less than their distance to the outside of `B`, has an
embedded lift. -/
theorem liftEmb_of_change [T2Space M] [CompactSpace M] {F G : M → E 4} {k : ℕ} {u : M → E k}
    (hu : Smooth u) (hF : LiftEmb u F) (hG : Smooth G) {K B : Set M} (hK : IsClosed K)
    (heq : ∀ q ∉ K, G q = F q) (hKB : K ⊆ B) (hinj : InjOn G B)
    (himm : ∀ p ∈ B, Function.Injective (dmap G p))
    (hsep : ∀ p ∈ K, ∀ q ∉ B, u p = u q → dist (G p) (F p) < dist (F p) (F q)) : LiftEmb u G := by
  have hcross : ∀ p ∈ K, ∀ q ∉ B, u p = u q → G p ≠ G q := by
    intro p hp q hq hpq h
    have h1 := hsep p hp q hq hpq
    rw [h, heq q fun hqK => hq (hKB hqK), dist_comm] at h1
    exact lt_irrefl _ h1
  refine ⟨⟨hG, fun p => ?_⟩, ?_⟩
  · by_cases hp : p ∈ B
    · exact himm p hp
    · have h1 : G =ᶠ[𝓝 p] F := by
        filter_upwards [hK.isOpen_compl.mem_nhds fun hpK => hp (hKB hpK)] with q hq using heq q hq
      have h2 : dmap G p = dmap F p := h1.mfderiv_eq
      rw [h2]
      exact hF.1.2 p
  · refine (Continuous.isClosedEmbedding (hG.continuous.prodMk hu.continuous) ?_).isEmbedding
    intro p q hpq
    have h1 : G p = G q := congrArg Prod.fst hpq
    have h2 : u p = u q := congrArg Prod.snd hpq
    by_cases hpB : p ∈ B
    · by_cases hqB : q ∈ B
      · exact hinj hpB hqB h1
      · by_cases hpK : p ∈ K
        · exact absurd h1 (hcross p hpK q hqB h2)
        · refine hF.2.injective (Prod.ext ?_ h2)
          rw [← heq p hpK, ← heq q fun hqK => hqB (hKB hqK)]
          exact h1
    · by_cases hqK : q ∈ K
      · exact absurd h1.symm (hcross q hqK p hpB h2.symm)
      · refine hF.2.injective (Prod.ext ?_ h2)
        rw [← heq p fun hpK => hpB (hKB hpK), ← heq q hqK]
        exact h1

end Segment

end MonotoneModification

open MonotoneModification Oblique in
/-- A small change of the map inside a coordinate ball keeps the lift embedded and isotopic to the old
lift, if a projection of the derivative has positive symmetric part before and after the change. -/
theorem monotoneModification : Paper.MonotoneModification.{u} := by
  intro M _ _ _ _ _ _ F k u φ A ρ ρ' hu hF hφ _ hρ hball hpos
  have hopen : Metric.ball (0 : E 2) ρ ⊆ φ.target := Metric.ball_subset_closedBall.trans hball
  have hsub : Metric.closedBall (0 : E 2) ρ' ⊆ Metric.ball 0 ρ := Metric.closedBall_subset_ball hρ
  have hK : IsCompact (φ.symm '' Metric.closedBall (0 : E 2) ρ') :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (φ.continuousOn_symm.mono (hsub.trans hopen))
  have hB : IsOpen (φ.symm '' Metric.ball (0 : E 2) ρ) :=
    φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball hopen
  have hKB : φ.symm '' Metric.closedBall (0 : E 2) ρ' ⊆ φ.symm '' Metric.ball 0 ρ := image_mono hsub
  obtain ⟨ε, hε, hsep⟩ := exists_separation hF.1.1.continuous hu.continuous
    (fun p q h1 h2 => hF.2.injective (Prod.ext h1 h2)) hK hB.isClosed_compl.isCompact
    (disjoint_compl_right_iff_subset.mpr hKB)
  refine ⟨ε, hε, fun F' hF' heq hclose hpos' => ?_⟩
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, LiftEmb u (interp F F' s) := by
    intro s hs
    have hG : Smooth (interp F F' s) := smooth_interp hF.1.1 hF' s
    have hp := interp_pos hF.1.1 hF' hφ hopen hpos hpos' hs
    exact liftEmb_of_change hu hF hG hK.isClosed (fun q hq => interp_eq s (heq q hq)) hKB
      (injOn_image hG hφ hopen (convex_ball _ _) hp) (injective_dmap_image hG hφ hopen hp)
      fun p hpK q hq hpq =>
        ((dist_interp_le hs p).trans_lt (hclose p)).trans_le (hsep p hpK q hq hpq)
  have h1 : interp F F' 1 = F' := by
    funext p
    simp [interp]
  exact ⟨h1 ▸ hseg 1 ⟨zero_le_one, le_rfl⟩, PreparedList.liftIsotopic_of_segment hF.1.1 hF' hseg⟩

end SurfaceEmbedding
