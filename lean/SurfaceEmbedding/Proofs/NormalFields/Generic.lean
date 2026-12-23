-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.NormalFields.Frame

@[expose] public section

/-!
# Normal fields with nondegenerate zeros

The projection of a constant vector `c` to the normal planes vanishes where `c` is tangent. By Sard's
theorem for the map `(x, v) ↦ dF_x v` all zeros are nondegenerate for almost every `c`.
-/

namespace SurfaceEmbedding.NormalFields

open Set Topology Filter Manifold MeasureTheory
open scoped ContDiff Manifold

section Sard

/-- Sard's theorem in equal dimensions, for maps of `ℝ² × ℝ²` into `ℝ⁴`. -/
theorem volume_image_eq_zero {Φ : E 2 × E 2 → E 4} {S : Set (E 2 × E 2)}
    (hd : ∀ z ∈ S, DifferentiableAt ℝ Φ z)
    (h : ∀ z ∈ S, ¬ Function.Injective (fderiv ℝ Φ z)) : volume (Φ '' S) = 0 := by
  let L : E 4 ≃L[ℝ] (E 2 × E 2) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h1 : Φ '' S = (fun x => Φ (L x)) '' (L ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨L.symm z, by simpa using hz, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨L x, hx, rfl⟩
  rw [h1]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun x => (fderiv ℝ Φ (L x)).comp (L : E 4 →L[ℝ] E 2 × E 2)) ?_ ?_
  · intro x hx
    exact ((hd (L x) hx).hasFDerivAt.comp x L.hasFDerivAt).hasFDerivWithinAt
  · intro x hx
    by_contra h2
    refine h (L x) hx ?_
    have h3 : Function.Injective ((fderiv ℝ Φ (L x)).comp (L : E 4 →L[ℝ] E 2 × E 2)) :=
      (LinearMap.equivOfDetNeZero _ h2).injective
    intro v w hvw
    have h4 := @h3 (L.symm v) (L.symm w) (by simpa using hvw)
    exact L.symm.injective h4

end Sard

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F : M → E 4}
  {φ : OpenPartialHomeomorph M (E 2)} {p : M}

/-- The tangent map of a map of the plane, as a map of `ℝ² × ℝ²`. -/
noncomputable def tmap (G : E 2 → E 4) (z : E 2 × E 2) : E 4 := fderiv ℝ G z.1 z.2

theorem differentiableAt_tmap {G : E 2 → E 4} {x : E 2} (hG : ContDiffAt ℝ ∞ G x) (v : E 2) :
    DifferentiableAt ℝ (tmap G) (x, v) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ G) x := (contDiffAt_fderiv hG).differentiableAt (by simp)
  exact (DifferentiableAt.comp (x, v) (f := Prod.fst) h1 differentiableAt_fst).clm_apply
    differentiableAt_snd

theorem fderiv_tmap_right {G : E 2 → E 4} {x : E 2} (hG : ContDiffAt ℝ ∞ G x) (v u : E 2) :
    fderiv ℝ (tmap G) (x, v) (0, u) = fderiv ℝ G x u := by
  have h1 : HasFDerivAt (fun w : E 2 => (x, w)) (ContinuousLinearMap.inr ℝ (E 2) (E 2)) v :=
    hasFDerivAt_prodMk_right x v
  have h2 := (differentiableAt_tmap hG v).hasFDerivAt.comp v h1
  have h3 : HasFDerivAt (tmap G ∘ fun w : E 2 => (x, w)) (fderiv ℝ G x) v :=
    (fderiv ℝ G x).hasFDerivAt
  have h4 := congrArg (fun L => L u) (h2.unique h3)
  simpa using h4

/-- If a constant vector is a regular value of the tangent map, the zeros of its normal projection are
nondegenerate. -/
theorem zeroIndex_proj_ne_zero (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ φ.source) {c : E 4} (hs : Smooth (proj F c)) (h0 : proj F c p = 0)
    (hc : ∀ v, tmap (F ∘ φ.symm) (φ p, v) = c →
      Function.Injective (fderiv ℝ (tmap (F ∘ φ.symm)) (φ p, v))) :
    zeroIndex F (proj F c) p ≠ 0 := by
  set G := F ∘ φ.symm with hGdef
  have hy : φ p ∈ φ.target := φ.map_source hp
  have hG := (contDiffOn_read hF.1 hφ).contDiffAt (φ.open_target.mem_nhds hy)
  let V : E 2 → E 2 := fun y => (((inducedMat G y).det)⁻¹ * ClosedModels.coefA G c y) • e 0 +
    (((inducedMat G y).det)⁻¹ * ClosedModels.coefB G c y) • e 1
  have hV : DifferentiableAt ℝ V (φ p) := by
    have hd := fun i => contDiffAt_pdv hG i
    have hg := fun i j => contDiffAt_inducedMat hG i j
    have hc : ∀ i, ContDiffAt ℝ ∞ (fun y => inner ℝ c (pdv i G y)) (φ p) := fun i =>
      contDiffAt_const.inner ℝ (hd i)
    have hD := (contDiffAt_inducedMat_det hG).inv
      (inducedMat_det_pos (injective_read hF hφ hy)).ne'
    have hA : ContDiffAt ℝ ∞ (ClosedModels.coefA G c) (φ p) :=
      ((hg 1 1).mul (hc 0)).sub ((hg 0 1).mul (hc 1))
    have hB : ContDiffAt ℝ ∞ (ClosedModels.coefB G c) (φ p) :=
      ((hg 0 0).mul (hc 1)).sub ((hg 0 1).mul (hc 0))
    exact (((hD.mul hA).smul contDiffAt_const).add
      ((hD.mul hB).smul contDiffAt_const)).differentiableAt (by simp)
  have hσ : ∀ y ∈ φ.target, (proj F c ∘ φ.symm) y = c - tmap G (y, V y) := by
    intro y hy'
    rw [Function.comp_apply, proj_eq hF hφ (φ.map_target hy'), φ.right_inv hy',
      ClosedModels.normalPart_eq (injective_read hF hφ hy') c, tmap]
    simp only [V, map_add, map_smul]
    rw [sub_sub]
    rfl
  have hcV : tmap G (φ p, V (φ p)) = c := by
    have h1 := hσ _ hy
    rw [Function.comp_apply, φ.left_inv hp, h0] at h1
    exact (sub_eq_zero.1 h1.symm).symm
  have hinj := hc _ hcV
  set D := fderiv ℝ (tmap G) (φ p, V (φ p)) with hDdef
  have hσ' : ∀ w, fderiv ℝ (proj F c ∘ φ.symm) (φ p) w = -D (w, fderiv ℝ V (φ p) w) := by
    intro w
    have h1 : proj F c ∘ φ.symm =ᶠ[𝓝 (φ p)] fun y => c - tmap G (y, V y) := by
      filter_upwards [φ.open_target.mem_nhds hy] with y hy' using hσ y hy'
    have h2 : HasFDerivAt (fun y => (y, V y))
        ((ContinuousLinearMap.id ℝ (E 2)).prod (fderiv ℝ V (φ p))) (φ p) :=
      (hasFDerivAt_id _).prodMk hV.hasFDerivAt
    have h3 := ((differentiableAt_tmap hG (V (φ p))).hasFDerivAt.comp (φ p) h2).const_sub c
    rw [h1.fderiv_eq]
    exact congrArg (fun L => L w) h3.fderiv
  intro hz
  have hdet : Matrix.det (Matrix.of fun i j : Fin 4 =>
      (![dmap F p (e 0), dmap F p (e 1), dmap (proj F c) p (e 0), dmap (proj F c) p (e 1)] i) j)
      = 0 := by
    rw [zeroIndex] at hz
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · rw [sign_neg h] at hz
      simp at hz
    · rw [sign_pos h] at hz
      simp at hz
  obtain ⟨r, hr, hr0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  let A : E 2 →L[ℝ] E 2 := mfderiv (𝓡 2) (𝓡 2) φ p
  have hA : Function.Injective A := (chart_mdifferentiable hφ).mfderiv_injective hp
  let u : E 2 := r 0 • e 0 + r 1 • e 1
  let w : E 2 := r 2 • e 0 + r 3 • e 1
  have hF' : ∀ v : E 2, dmap F p v = fderiv ℝ G (φ p) (A v) := fun v =>
    dmap_eq_fderiv_read hF.1 hφ hp v
  have hs' : ∀ v : E 2, dmap (proj F c) p v = -D (A v, fderiv ℝ V (φ p) (A v)) := fun v =>
    (dmap_eq_fderiv_read hs hφ hp v).trans (hσ' _)
  have h1 : fderiv ℝ G (φ p) (A u) - D (A w, fderiv ℝ V (φ p) (A w)) = 0 := by
    have h2 : r 0 • dmap F p (e 0) + r 1 • dmap F p (e 1) + r 2 • dmap (proj F c) p (e 0) +
        r 3 • dmap (proj F c) p (e 1) = (0 : E 4) := by
      ext j
      have h3 := congrFun hr0 j
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four] using h3
    rw [hF', hF', hs', hs'] at h2
    rw [← h2]
    have h4 : D (A w, fderiv ℝ V (φ p) (A w)) = r 2 • D (A (e 0), fderiv ℝ V (φ p) (A (e 0))) +
        r 3 • D (A (e 1), fderiv ℝ V (φ p) (A (e 1))) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp [w]
    rw [h4]
    simp only [u, map_add, map_smul]
    module
  have h2 : D (A w, fderiv ℝ V (φ p) (A w) - A u) = 0 := by
    have h3 : (A w, fderiv ℝ V (φ p) (A w) - A u) =
        (A w, fderiv ℝ V (φ p) (A w)) - ((0 : E 2), A u) := by simp
    rw [h3, map_sub, hDdef, fderiv_tmap_right hG, ← hDdef, ← neg_eq_zero, neg_sub]
    exact h1
  have h3 := hinj (h2.trans (map_zero D).symm)
  rw [Prod.mk_eq_zero] at h3
  have hw : w = 0 := hA (h3.1.trans (map_zero A).symm)
  have hu : u = 0 := by
    have h4 := h3.2
    rw [hw, map_zero, map_zero, zero_sub, neg_eq_zero] at h4
    exact hA (h4.trans (map_zero A).symm)
  refine hr (funext fun i => ?_)
  have hw' := fun i => congrArg (fun v : E 2 => v i) hw
  have hu' := fun i => congrArg (fun v : E 2 => v i) hu
  fin_cases i
  · simpa [u, e] using hu' 0
  · simpa [u, e] using hu' 1
  · simpa [w, e] using hw' 0
  · simpa [w, e] using hw' 1

/-- An immersed surface has a smooth normal field with nondegenerate zeros. -/
theorem exists_nondegenerate [IsManifold (𝓡 2) ∞ M] [SecondCountableTopology M] (hF : Imm F) :
    ∃ s : M → E 4, Smooth s ∧
      (∀ (p : M) (v : TangentSpace (𝓡 2) p), inner ℝ (dmap F p v) (s p) = 0) ∧
      ∀ p, s p = 0 → zeroIndex F s p ≠ 0 := by
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.countable_cover_nhds
    fun p : M => (chartAt (E 2) p).open_source.mem_nhds (mem_chart_source (E 2) p)
  let S : M → Set (E 2 × E 2) := fun a =>
    {z | z.1 ∈ (chartAt (E 2) a).target ∧
      ¬ Function.Injective (fderiv ℝ (tmap (F ∘ (chartAt (E 2) a).symm)) z)}
  have h1 : volume (⋃ a ∈ t, tmap (F ∘ (chartAt (E 2) a).symm) '' S a) = 0 := by
    refine (measure_biUnion_null_iff htc).2 fun a _ => volume_image_eq_zero (fun z hz => ?_)
      fun z hz => hz.2
    exact differentiableAt_tmap ((contDiffOn_read hF.1
      (IsManifold.chart_mem_maximalAtlas a)).contDiffAt
      ((chartAt (E 2) a).open_target.mem_nhds hz.1)) z.2
  obtain ⟨c, hc⟩ : ∃ c, c ∉ ⋃ a ∈ t, tmap (F ∘ (chartAt (E 2) a).symm) '' S a := by
    by_contra! h
    rw [eq_univ_of_forall h] at h1
    exact (isOpen_univ.measure_pos volume univ_nonempty).ne' h1
  refine ⟨proj F c, contMDiff_proj hF c, inner_proj F c, fun p hp0 => ?_⟩
  obtain ⟨a, hat, hpa⟩ := mem_iUnion₂.1 (ht.symm ▸ mem_univ p : p ∈ ⋃ x ∈ t, (chartAt (E 2) x).source)
  refine zeroIndex_proj_ne_zero hF (IsManifold.chart_mem_maximalAtlas a) hpa (contMDiff_proj hF c)
    hp0 fun v hv => ?_
  by_contra hinj
  exact hc (mem_iUnion₂.2 ⟨a, hat, (chartAt (E 2) a p, v),
    ⟨(chartAt (E 2) a).map_source hpa, hinj⟩, hv⟩)

end SurfaceEmbedding.NormalFields
