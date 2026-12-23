-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.NormalFields.Order
public import SurfaceEmbedding.Proofs.NormalFields.Rotation
public import SurfaceEmbedding.Proofs.MeanCurvature
public import SurfaceEmbedding.Proofs.ClosedModels.Descent
public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Charts

@[expose] public section

/-!
# Normal fields of an immersed surface in a chart

The coordinate tangent vectors of an immersion in a chart, the action of complex numbers on the
normal planes that a chart defines, its behaviour under changes of charts, and local normal fields
without zeros.
-/

namespace SurfaceEmbedding.NormalFields

open Set Topology Filter Manifold
open scoped ContDiff Manifold ComplexConjugate

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]
  {F s n : M → E 4} {φ ψ : OpenPartialHomeomorph M (E 2)} {p : M}

/-- The tangent vector `∂ᵢF` of a chart, as a function on the surface. -/
noncomputable def tv (F : M → E 4) (φ : OpenPartialHomeomorph M (E 2)) (i : Fin 2) (p : M) : E 4 :=
  pdv i (F ∘ φ.symm) (φ p)

/-- The action of a complex number on the normal plane, for the orientation of a chart. -/
noncomputable def actF (F : M → E 4) (φ : OpenPartialHomeomorph M (E 2)) (p : M) (z : ℂ) (v : E 4) :
    E 4 := act (tv F φ 0 p) (tv F φ 1 p) z v

theorem injective_read (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) : Function.Injective (fderiv ℝ (F ∘ φ.symm) x) := by
  intro v w hvw
  rw [fderiv_read hF.1 hφ hx, fderiv_read hF.1 hφ hx] at hvw
  exact (chart_mdifferentiable hφ).symm.mfderiv_injective hx (hF.2 _ hvw)

theorem gramDet_tv_pos (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ φ.source) : 0 < gramDet (tv F φ 0 p) (tv F φ 1 p) := by
  have h1 := inducedMat_det_pos (injective_read hF hφ (φ.map_source hp))
  rw [Matrix.det_fin_two] at h1
  simp only [inducedMat_apply] at h1
  rw [real_inner_comm (pdv 0 (F ∘ φ.symm) (φ p)) (pdv 1 (F ∘ φ.symm) (φ p))] at h1
  rw [gramDet, tv, tv, sq]
  exact h1

/-- Normal vectors, tested on the coordinate tangent vectors. -/
theorem normal_iff (hF : Smooth F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ φ.source)
    {v : E 4} : (∀ w : TangentSpace (𝓡 2) p, inner ℝ (dmap F p w) v = 0) ↔
      inner ℝ (tv F φ 0 p) v = 0 ∧ inner ℝ (tv F φ 1 p) v = 0 := by
  constructor
  · intro h
    have h1 : ∀ i, inner ℝ (tv F φ i p) v = 0 := fun i => by
      have h2 := fderiv_read hF hφ (φ.map_source hp) (e i)
      rw [φ.left_inv hp] at h2
      rw [tv, pdv, h2]
      exact h _
    exact ⟨h1 0, h1 1⟩
  · rintro ⟨h0, h1⟩ w
    let w' : E 2 := mfderiv (𝓡 2) (𝓡 2) φ p w
    have h2 : dmap F p w = w' 0 • tv F φ 0 p + w' 1 • tv F φ 1 p :=
      (dmap_eq_fderiv_read hF hφ hp w).trans (fderiv_eq_pdv _)
    rw [h2, inner_add_left, real_inner_smul_left, real_inner_smul_left, h0, h1, mul_zero, mul_zero,
      add_zero]

theorem contMDiffAt_tv (hF : Smooth F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ φ.source) (i : Fin 2) : ContMDiffAt (𝓡 2) (𝓡 4) ∞ (tv F φ i) p :=
  ContDiffAt.comp_contMDiffAt (contDiffAt_pdv ((contDiffOn_read hF hφ).contDiffAt
    (φ.open_target.mem_nhds (φ.map_source hp))) i) (contMDiffAt_of_mem_maximalAtlas hφ hp)

theorem contMDiffAt_actF (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ φ.source) {z : M → ℂ} (hz : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ z p)
    (hs : ContMDiffAt (𝓡 2) (𝓡 4) ∞ s p) :
    ContMDiffAt (𝓡 2) (𝓡 4) ∞ (fun x => actF F φ x (z x) (s x)) p := by
  have h1 : ContDiffAt ℝ ∞ (fun q : (E 4 × E 4) × (ℂ × E 4) => act q.1.1 q.1.2 q.2.1 q.2.2)
      ((tv F φ 0 p, tv F φ 1 p), (z p, s p)) :=
    contDiffAt_act (contDiffAt_fst.comp _ contDiffAt_fst) (contDiffAt_snd.comp _ contDiffAt_fst)
      (contDiffAt_fst.comp _ contDiffAt_snd) (contDiffAt_snd.comp _ contDiffAt_snd)
      (gramDet_tv_pos hF hφ hp)
  exact ContDiffAt.comp_contMDiffAt
    (g := fun q : (E 4 × E 4) × (ℂ × E 4) => act q.1.1 q.1.2 q.2.1 q.2.2)
    (f := fun x => ((tv F φ 0 x, tv F φ 1 x), (z x, s x))) h1
    (((contMDiffAt_tv hF.1 hφ hp 0).prodMk_space
      (contMDiffAt_tv hF.1 hφ hp 1)).prodMk_space (hz.prodMk_space hs))

theorem contMDiffAt_coor (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ φ.source) (hn : ContMDiffAt (𝓡 2) (𝓡 4) ∞ n p) (hn0 : n p ≠ 0)
    (hs : ContMDiffAt (𝓡 2) (𝓡 4) ∞ s p) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => coor (tv F φ 0 x) (tv F φ 1 x) (n x) (s x)) p := by
  have h1 : ContDiffAt ℝ ∞ (fun q : (E 4 × E 4) × (E 4 × E 4) => coor q.1.1 q.1.2 q.2.1 q.2.2)
      ((tv F φ 0 p, tv F φ 1 p), (n p, s p)) :=
    contDiffAt_coor (contDiffAt_fst.comp _ contDiffAt_fst) (contDiffAt_snd.comp _ contDiffAt_fst)
      (contDiffAt_fst.comp _ contDiffAt_snd) (contDiffAt_snd.comp _ contDiffAt_snd)
      (gramDet_tv_pos hF hφ hp) hn0
  exact ContDiffAt.comp_contMDiffAt
    (g := fun q : (E 4 × E 4) × (E 4 × E 4) => coor q.1.1 q.1.2 q.2.1 q.2.2)
    (f := fun x => ((tv F φ 0 x, tv F φ 1 x), (n x, s x))) h1
    (((contMDiffAt_tv hF.1 hφ hp 0).prodMk_space
      (contMDiffAt_tv hF.1 hφ hp 1)).prodMk_space (hn.prodMk_space hs))

section Change

/-- The change of coordinates between two charts is smooth near a common point. -/
theorem eventually_contDiffAt_change (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ φ.source) (hp' : p ∈ ψ.source) :
    ∀ᶠ y in 𝓝 (ψ p), ContDiffAt ℝ ∞ (φ ∘ ψ.symm) y := by
  have h1 : ψ p ∈ ψ.target := ψ.map_source hp'
  have h2 : ∀ᶠ y in 𝓝 (ψ p), ψ.symm y ∈ φ.source :=
    (ψ.continuousAt_symm h1).eventually (φ.open_source.mem_nhds (by rwa [ψ.left_inv hp']))
  filter_upwards [h2, ψ.open_target.mem_nhds h1] with y h3 h4
  refine contMDiffAt_iff_contDiffAt.1 ?_
  exact ContMDiffAt.comp y (contMDiffAt_of_mem_maximalAtlas hφ h3)
    (contMDiffAt_symm_of_mem_maximalAtlas hψ h4)

/-- The Jacobian determinant of the change from the chart `ψ` to the chart `φ`. -/
noncomputable def cdet (φ ψ : OpenPartialHomeomorph M (E 2)) (y : E 2) : ℝ :=
  jdet (fun z => cx ((φ ∘ ψ.symm) z)) y

omit [ChartedSpace (E 2) M] in
theorem cdet_eq {y : E 2} (h : ContDiffAt ℝ ∞ (φ ∘ ψ.symm) y) : cdet φ ψ y =
    fderiv ℝ (φ ∘ ψ.symm) y (e 0) 0 * fderiv ℝ (φ ∘ ψ.symm) y (e 1) 1 -
      fderiv ℝ (φ ∘ ψ.symm) y (e 0) 1 * fderiv ℝ (φ ∘ ψ.symm) y (e 1) 0 := by
  have h1 : fderiv ℝ (fun z => cx ((φ ∘ ψ.symm) z)) y = cx.comp (fderiv ℝ (φ ∘ ψ.symm) y) :=
    (cx.hasFDerivAt.comp y (h.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [cdet, jdet, h1]
  rfl

theorem tv_change (hF : Smooth F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ φ.source) (hp' : p ∈ ψ.source)
    (i : Fin 2) : tv F ψ i p = fderiv ℝ (φ ∘ ψ.symm) (ψ p) (e i) 0 • tv F φ 0 p +
      fderiv ℝ (φ ∘ ψ.symm) (ψ p) (e i) 1 • tv F φ 1 p := by
  have h1 : ψ p ∈ ψ.target := ψ.map_source hp'
  have h2 : ∀ᶠ y in 𝓝 (ψ p), ψ.symm y ∈ φ.source :=
    (ψ.continuousAt_symm h1).eventually (φ.open_source.mem_nhds (by rwa [ψ.left_inv hp']))
  have h3 : F ∘ ψ.symm =ᶠ[𝓝 (ψ p)] (F ∘ φ.symm) ∘ (φ ∘ ψ.symm) := by
    filter_upwards [h2] with y hy
    simp [φ.left_inv hy]
  have h4 : (φ ∘ ψ.symm) (ψ p) = φ p := by simp [ψ.left_inv hp']
  have h5 : DifferentiableAt ℝ (F ∘ φ.symm) ((φ ∘ ψ.symm) (ψ p)) := by
    rw [h4]
    exact ((contDiffOn_read hF hφ).contDiffAt
      (φ.open_target.mem_nhds (φ.map_source hp))).differentiableAt (by simp)
  have h6 := (eventually_contDiffAt_change hφ hψ hp hp').self_of_nhds.differentiableAt (by simp)
  rw [tv, pdv, h3.fderiv_eq, fderiv_comp _ h5 h6, ContinuousLinearMap.comp_apply, fderiv_eq_pdv, h4]
  rfl

theorem cdet_ne_zero (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ φ.source) (hp' : p ∈ ψ.source) :
    cdet φ ψ (ψ p) ≠ 0 := by
  intro h0
  have h1 := gramDet_tv_pos hF hψ hp'
  rw [cdet_eq (eventually_contDiffAt_change hφ hψ hp hp').self_of_nhds] at h0
  rw [tv_change hF.1 hφ hψ hp hp', tv_change hF.1 hφ hψ hp hp', gramDet_change, h0] at h1
  simp at h1

/-- The actions for two charts agree up to conjugation. -/
theorem actF_change (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ φ.source) (hp' : p ∈ ψ.source)
    (z : ℂ) (v : E 4) :
    actF F ψ p z v = actF F φ p (if 0 < cdet φ ψ (ψ p) then z else conj z) v := by
  have h0 := cdet_ne_zero hF hφ hψ hp hp'
  rw [cdet_eq (eventually_contDiffAt_change hφ hψ hp hp').self_of_nhds] at h0 ⊢
  rw [actF, actF, tv_change hF.1 hφ hψ hp hp', tv_change hF.1 hφ hψ hp hp', act_change h0]

theorem continuousAt_cdet (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ φ.source) (hp' : p ∈ ψ.source) :
    ContinuousAt (cdet φ ψ) (ψ p) := by
  have h1 := (eventually_contDiffAt_change hφ hψ hp hp').self_of_nhds
  have h2 : ContDiffAt ℝ ∞ (fun z => cx ((φ ∘ ψ.symm) z)) (ψ p) := cx.contDiff.contDiffAt.comp _ h1
  have h3 : ContinuousAt (fderiv ℝ fun z => cx ((φ ∘ ψ.symm) z)) (ψ p) :=
    (h2.fderiv_right (m := ∞) (by simp)).continuousAt
  have h4 : ∀ v, ContinuousAt (fun y => fderiv ℝ (fun z => cx ((φ ∘ ψ.symm) z)) y v) (ψ p) :=
    fun v => h3.clm_apply continuousAt_const
  have hre : ∀ v, ContinuousAt (fun y => (fderiv ℝ (fun z => cx ((φ ∘ ψ.symm) z)) y v).re) (ψ p) :=
    fun v => Complex.continuous_re.continuousAt.comp (h4 v)
  have him : ∀ v, ContinuousAt (fun y => (fderiv ℝ (fun z => cx ((φ ∘ ψ.symm) z)) y v).im) (ψ p) :=
    fun v => Complex.continuous_im.continuousAt.comp (h4 v)
  exact ((hre _).mul (him _)).sub ((him _).mul (hre _))

end Change

section Projection

/-- The projection of a constant vector to the normal planes. -/
noncomputable def proj (F : M → E 4) (c : E 4) (p : M) : E 4 := (normalSpace F p).starProjection c

theorem proj_eq (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ φ.source)
    (c : E 4) : proj F c p = ClosedModels.normalPart (F ∘ φ.symm) c (φ p) := by
  have h1 : normalSpace F p = (LinearMap.range (fderiv ℝ (F ∘ φ.symm) (φ p)).toLinearMap)ᗮ := by
    ext v
    rw [normalSpace, Submodule.mem_orthogonal, Submodule.mem_orthogonal]
    constructor
    · rintro h _ ⟨w, rfl⟩
      have h2 := (normal_iff hF.1 hφ hp).1 fun w => h _ ⟨w, rfl⟩
      change inner ℝ (fderiv ℝ (F ∘ φ.symm) (φ p) w) v = 0
      rw [fderiv_eq_pdv, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      simp only [tv] at h2
      rw [h2.1, h2.2, mul_zero, mul_zero, add_zero]
    · rintro h _ ⟨w, rfl⟩
      exact (normal_iff hF.1 hφ hp).2 ⟨h _ ⟨e 0, rfl⟩, h _ ⟨e 1, rfl⟩⟩ w
  simp only [proj, ClosedModels.normalPart, h1]

theorem contMDiff_proj [IsManifold (𝓡 2) ∞ M] (hF : Imm F) (c : E 4) : ContMDiff (𝓡 2) (𝓡 4) ∞ (proj F c) := by
  intro p
  have hφ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  set φ := chartAt (E 2) p
  have hp : p ∈ φ.source := mem_chart_source _ p
  set G := F ∘ φ.symm
  have hG := contDiffOn_read hF.1 hφ
  have h1 : proj F c =ᶠ[𝓝 p] (fun y => c - (((inducedMat G y).det)⁻¹ * ClosedModels.coefA G c y) •
      pdv 0 G y - (((inducedMat G y).det)⁻¹ * ClosedModels.coefB G c y) • pdv 1 G y) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hp] with q hq
    rw [proj_eq hF hφ hq, Function.comp_apply,
      ← ClosedModels.normalPart_eq (injective_read hF hφ (φ.map_source hq))]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
  refine ContDiffAt.comp_contMDiffAt ?_ (contMDiffAt_of_mem_maximalAtlas hφ hp)
  have hy : φ p ∈ φ.target := φ.map_source hp
  have hGy := hG.contDiffAt (φ.open_target.mem_nhds hy)
  have hd := fun i => contDiffAt_pdv hGy i
  have hg := fun i j => contDiffAt_inducedMat hGy i j
  have hc : ∀ i, ContDiffAt ℝ ∞ (fun y => inner ℝ c (pdv i G y)) (φ p) := fun i =>
    contDiffAt_const.inner ℝ (hd i)
  have hD := (contDiffAt_inducedMat_det hGy).inv
    (inducedMat_det_pos (injective_read hF hφ hy)).ne'
  have hA : ContDiffAt ℝ ∞ (ClosedModels.coefA G c) (φ p) :=
    ((hg 1 1).mul (hc 0)).sub ((hg 0 1).mul (hc 1))
  have hB : ContDiffAt ℝ ∞ (ClosedModels.coefB G c) (φ p) :=
    ((hg 0 0).mul (hc 1)).sub ((hg 0 1).mul (hc 0))
  exact (contDiffAt_const.sub ((hD.mul hA).smul (hd 0))).sub ((hD.mul hB).smul (hd 1))

theorem inner_proj (F : M → E 4) (c : E 4) (p : M) (v : TangentSpace (𝓡 2) p) :
    inner ℝ (dmap F p v) (proj F c p) = 0 :=
  Submodule.inner_right_of_mem_orthogonal (K := LinearMap.range (dmap F p).toLinearMap)
    ⟨v, rfl⟩ (Submodule.starProjection_apply_mem _ _)

/-- A smooth normal vector without zero at the point. -/
structure Reg (F s : M → E 4) (p : M) : Prop where
  smooth : ContMDiffAt (𝓡 2) (𝓡 4) ∞ s p
  normal : ∀ v : TangentSpace (𝓡 2) p, inner ℝ (dmap F p v) (s p) = 0
  ne_zero : s p ≠ 0

/-- Near every point there is a normal field without zeros. -/
theorem exists_local [IsManifold (𝓡 2) ∞ M] (hF : Imm F) (p : M) : ∃ n : M → E 4, ∀ᶠ x in 𝓝 p, Reg F n x := by
  have h1 : normalSpace F p ≠ ⊥ := by
    intro h
    rw [normalSpace, Submodule.orthogonal_eq_bot_iff] at h
    have h2 := LinearMap.finrank_range_le (dmap F p).toLinearMap
    rw [h, finrank_top] at h2
    have h3 : Module.finrank ℝ (E 4) = 4 := by simp
    have h4 : Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
      change Module.finrank ℝ (E 2) = 2
      simp
    omega
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  have h2 : proj F c p ≠ 0 := by
    rwa [proj, Submodule.starProjection_eq_self_iff.2 hc]
  have h3 := contMDiff_proj hF c
  refine ⟨proj F c, ?_⟩
  filter_upwards [h3.continuous.continuousAt.eventually_ne h2] with x hx
  exact ⟨h3 x, inner_proj F c x, hx⟩

end Projection

end SurfaceEmbedding.NormalFields
