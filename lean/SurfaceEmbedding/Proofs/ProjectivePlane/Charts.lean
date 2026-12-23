-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# The smooth structure of the projective plane

The charts are the inverses of the quotient map on open hemispheres, followed by stereographic
projections of the sphere.
-/

namespace SurfaceEmbedding.ProjPlane

open Set Topology Manifold Filter
open scoped Manifold ContDiff

/-- The unit sphere of `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : E 3) 1

theorem finrank_E3 : Fact (Module.finrank ℝ (E 3) = 2 + 1) := ⟨by simp⟩

attribute [local instance] finrank_E3

theorem inner_self_S2 (z : S2) : inner ℝ (z : E 3) z = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow]

section Stereographic

/-- The stereographic chart of the sphere centered at `v`. -/
noncomputable def ster (v : S2) : OpenPartialHomeomorph S2 (E 2) := stereographic' 2 (-v)

/-- The inverse of the stereographic chart, as a map into `ℝ³`. -/
noncomputable def sy (v : S2) (x : E 2) : E 3 := ((ster v).symm x : S2)

/-- The stereographic chart, extended to `ℝ³`. -/
noncomputable def sp (v : S2) (z : E 3) : E 2 :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 (ne_zero_of_mem_unit_sphere (-v))).repr
    (stereoToFun ((-v : S2) : E 3) z)

theorem ster_apply (v z : S2) : ster v z = sp v z := rfl

theorem ster_source (v : S2) : (ster v).source = {-v}ᶜ := stereographic'_source (-v)

theorem ster_target (v : S2) : (ster v).target = univ := stereographic'_target (-v)

theorem contDiff_sy (v : S2) : ContDiff ℝ ∞ (sy v) :=
  (contDiff_stereoInvFunAux.comp (ℝ ∙ ((-v : S2) : E 3))ᗮ.subtypeL.contDiff).comp
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
      (ne_zero_of_mem_unit_sphere (-v))).repr.symm.contDiff

theorem contDiffAt_sp (v : S2) {z : E 3} (hz : inner ℝ ((-v : S2) : E 3) z ≠ 1) :
    ContDiffAt ℝ ∞ (sp v) z := by
  have h1 : IsOpen {z : E 3 | innerSL ℝ ((-v : S2) : E 3) z ≠ 1} :=
    isOpen_ne_fun (innerSL ℝ ((-v : S2) : E 3)).continuous continuous_const
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-v))).repr.contDiff.contDiffAt.comp z
      (contDiffOn_stereoToFun.contDiffAt (h1.mem_nhds hz))

theorem inner_sy (v : S2) (x : E 2) : inner ℝ (sy v x) (sy v x) = 1 := inner_self_S2 _

theorem sp_sy (v : S2) (x : E 2) : sp v (sy v x) = x :=
  (ster v).right_inv (by rw [ster_target]; trivial)

theorem inner_neg_sy_ne (v : S2) (x : E 2) : inner ℝ ((-v : S2) : E 3) (sy v x) ≠ 1 := by
  have h1 : (ster v).symm x ∈ (ster v).source :=
    (ster v).map_target (by rw [ster_target]; trivial)
  rw [ster_source] at h1
  exact fun h => h1 ((sphere_ext_iff (-v) _).2 h).symm

theorem injective_fderiv_sy (v : S2) (x : E 2) : Function.Injective (fderiv ℝ (sy v) x) := by
  have h1 : HasFDerivAt (sy v) (fderiv ℝ (sy v) x) x :=
    ((contDiff_sy v).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (sp v) (fderiv ℝ (sp v) (sy v x)) (sy v x) :=
    ((contDiffAt_sp v (inner_neg_sy_ne v x)).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (sp v ∘ sy v) (ContinuousLinearMap.id ℝ (E 2)) x := by
    rw [show sp v ∘ sy v = id from funext (sp_sy v)]
    exact hasFDerivAt_id x
  have h4 := (h2.comp x h1).unique h3
  exact Function.LeftInverse.injective (g := fderiv ℝ (sp v) (sy v x)) fun u =>
    congrArg (fun L : E 2 →L[ℝ] E 2 => L u) h4

end Stereographic

section Quotient

/-- The quotient map of the sphere to the projective plane. -/
def mk (z : S2) : RP2 := Quotient.mk antipodal z

theorem mk_eq_iff {z w : S2} : mk z = mk w ↔ z = w ∨ z = -w := Quotient.eq (r := antipodal)

theorem mk_neg (z : S2) : mk (-z) = mk z := mk_eq_iff.2 (Or.inr rfl)

theorem continuous_mk : Continuous mk := continuous_quotient_mk'

theorem surjective_mk : Function.Surjective mk := Quotient.mk_surjective

theorem isOpenMap_mk : IsOpenMap mk := by
  intro U hU
  have h1 : mk ⁻¹' (mk '' U) = U ∪ (fun z => -z) ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨w, hw, h⟩
      rcases mk_eq_iff.1 h with rfl | rfl
      · exact Or.inl hw
      · exact Or.inr hw
    · rintro (h | h)
      · exact ⟨z, h, rfl⟩
      · exact ⟨-z, h, mk_neg z⟩
  have h2 : IsOpen (mk ⁻¹' (mk '' U)) := by
    rw [h1]
    exact hU.union (hU.preimage continuous_neg)
  exact isQuotientMap_quotient_mk'.isOpen_preimage.1 h2

/-- The open hemisphere around `v`. -/
def hemi (v : S2) : Set S2 := {z | 0 < inner ℝ (v : E 3) z}

theorem isOpen_hemi (v : S2) : IsOpen (hemi v) :=
  isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)

theorem mem_hemi_self (v : S2) : v ∈ hemi v := by
  change 0 < inner ℝ (v : E 3) v
  rw [inner_self_S2]
  exact one_pos

theorem injOn_mk (v : S2) : InjOn mk (hemi v) := by
  intro z hz w hw h
  rcases mk_eq_iff.1 h with rfl | rfl
  · rfl
  · have h1 : 0 < inner ℝ (v : E 3) (-(w : E 3)) := hz
    have h2 : 0 < inner ℝ (v : E 3) (w : E 3) := hw
    rw [inner_neg_right] at h1
    linarith

theorem nonempty_S2 : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩

attribute [local instance] nonempty_S2

/-- The quotient map on an open hemisphere. -/
noncomputable def sheet (v : S2) : OpenPartialHomeomorph S2 RP2 :=
  OpenPartialHomeomorph.ofContinuousOpen (InjOn.toPartialEquiv mk (hemi v) (injOn_mk v))
    continuous_mk.continuousOn isOpenMap_mk (isOpen_hemi v)

theorem sheet_symm_mk {v z : S2} (hz : z ∈ hemi v) : (sheet v).symm (mk z) = z :=
  (sheet v).left_inv hz

/-- The chart of the projective plane around the image of `v`. -/
noncomputable def chart (v : S2) : OpenPartialHomeomorph RP2 (E 2) := (sheet v).symm ≫ₕ ster v

theorem chart_symm_apply (v : S2) (x : E 2) : (chart v).symm x = mk ((ster v).symm x) := rfl

theorem chart_mk {v z : S2} (hz : z ∈ hemi v) : chart v (mk z) = sp v z := by
  change ster v ((sheet v).symm (mk z)) = _
  rw [sheet_symm_mk hz, ster_apply]

theorem mk_mem_chart_source (v : S2) : mk v ∈ (chart v).source := by
  refine ⟨mem_image_of_mem mk (mem_hemi_self v), ?_⟩
  change (sheet v).symm (mk v) ∈ (ster v).source
  rw [sheet_symm_mk (mem_hemi_self v), ster_source]
  exact ne_neg_of_mem_unit_sphere ℝ v

theorem mem_or_neg_mem_hemi {v z : S2} (h : mk z ∈ (chart v).source) :
    z ∈ hemi v ∨ -z ∈ hemi v := by
  obtain ⟨w, hw, h1⟩ : mk z ∈ mk '' hemi v := h.1
  rcases mk_eq_iff.1 h1 with rfl | rfl
  · exact Or.inl hw
  · exact Or.inr hw

/-- The atlas of the projective plane. -/
@[instance_reducible]
noncomputable def chartedRP2 : ChartedSpace (E 2) RP2 where
  atlas := range chart
  chartAt q := chart q.out
  mem_chart_source q := by
    have h := mk_mem_chart_source q.out
    rwa [show mk q.out = q from Quotient.out_eq q] at h
  chart_mem_atlas q := mem_range_self _

theorem inner_neg_ne_one {v : S2} {z : E 3} (h : 0 < inner ℝ (v : E 3) z) :
    inner ℝ ((-v : S2) : E 3) z ≠ 1 := by
  rw [coe_neg_sphere, inner_neg_left]
  linarith

/-- The transition maps are smooth. -/
theorem contDiffAt_transition (v w : S2) {x : E 2} (hx : (chart v).symm x ∈ (chart w).source) :
    ContDiffAt ℝ ∞ (chart w ∘ (chart v).symm) x := by
  have hc : Continuous fun y => inner ℝ (w : E 3) (sy v y) :=
    continuous_const.inner (contDiff_sy v).continuous
  rcases mem_or_neg_mem_hemi hx with h | h
  · have h1 : ∀ᶠ y in 𝓝 x, 0 < inner ℝ (w : E 3) (sy v y) :=
      (isOpen_lt continuous_const hc).mem_nhds h
    refine ((contDiffAt_sp w (inner_neg_ne_one h)).comp x
      (contDiff_sy v).contDiffAt).congr_of_eventuallyEq (h1.mono fun y hy => ?_)
    exact chart_mk (z := (ster v).symm y) hy
  · have h0 : 0 < inner ℝ (w : E 3) (-sy v x) := h
    have h1 : ∀ᶠ y in 𝓝 x, 0 < inner ℝ (w : E 3) (-sy v y) :=
      (isOpen_lt continuous_const
        (continuous_const.inner (contDiff_sy v).continuous.neg)).mem_nhds h0
    refine ((contDiffAt_sp w (inner_neg_ne_one h0)).comp x
      (contDiff_sy v).neg.contDiffAt).congr_of_eventuallyEq (h1.mono fun y hy => ?_)
    have h2 := chart_mk (v := w) (z := -(ster v).symm y) hy
    rw [mk_neg] at h2
    exact h2

theorem isManifold_RP2 : letI := chartedRP2; IsManifold (𝓡 2) ∞ RP2 := by
  let := chartedRP2
  refine isManifold_of_contDiffOn (𝓡 2) ∞ RP2 ?_
  rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩ x hx
  exact (contDiffAt_transition v w hx.1.2).contDiffWithinAt

end Quotient

section Topology

theorem isOpenQuotientMap_mk : IsOpenQuotientMap mk := ⟨surjective_mk, continuous_mk, isOpenMap_mk⟩

theorem secondCountable_RP2 : SecondCountableTopology RP2 :=
  isOpenQuotientMap_mk.secondCountableTopology

theorem compact_RP2 : CompactSpace RP2 := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  exact surjective_mk.compactSpace continuous_mk

theorem connected_RP2 : ConnectedSpace RP2 := by
  have h1 : 1 < Module.rank ℝ (E 3) := Module.lt_rank_of_lt_finrank (by simp)
  have : ConnectedSpace S2 :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere h1 0 zero_le_one)
  exact surjective_mk.connectedSpace continuous_mk

end Topology

end SurfaceEmbedding.ProjPlane
