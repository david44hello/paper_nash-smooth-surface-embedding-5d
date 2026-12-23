-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CrossingControl.Algebra
public import SurfaceEmbedding.Proofs.TensorBasics

@[expose] public section

/-!
# The second form in the coordinates of a disk

The second form in the preferred chart at a point is written with the normal parts of the second
derivatives in any chart. The normal projection of a smooth field is smooth.
-/

namespace SurfaceEmbedding.CrossingControl

open Set Topology Manifold Filter
open scoped Manifold ContDiff

section Plane

variable {G : E 2 → E 4} {x : E 2}

theorem range_fderiv_eq_span (G : E 2 → E 4) (x : E 2) :
    LinearMap.range (fderiv ℝ G x).toLinearMap = Submodule.span ℝ {pdv 0 G x, pdv 1 G x} := by
  ext w
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v 0, v 1, (fderiv_eq_pdv v).symm⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨a • e 0 + b • e 1, ?_⟩
    change fderiv ℝ G x (a • e 0 + b • e 1) = _
    rw [map_add, map_smul, map_smul]
    rfl

theorem gramDet_pdv_pos (himm : Function.Injective (fderiv ℝ G x)) :
    0 < gramDet (pdv 0 G x) (pdv 1 G x) := by
  have h1 := inducedMat_det_pos himm
  rw [Matrix.det_fin_two] at h1
  simp only [inducedMat_apply, real_inner_comm (pdv 0 G x) (pdv 1 G x)] at h1
  exact h1

theorem normalHess_eq_nproj (h : ContDiffAt ℝ ∞ G x) (himm : Function.Injective (fderiv ℝ G x))
    (i j : Fin 2) :
    normalHess G i j x = nproj (pdv 0 G x) (pdv 1 G x) (pdv i (pdv j G) x) := by
  rw [normalHess, ← pdv_pdv h, ← starProjection_eq_nproj (gramDet_pdv_pos himm).ne']
  simp only [range_fderiv_eq_span]

end Plane

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

section Charts

variable {f : M → E 4} {φ : OpenPartialHomeomorph M (E 2)} {p : M}

theorem mem_normalSpace {f : M → E 4} {p : M} {w : E 4} :
    w ∈ normalSpace f p ↔ ∀ v : TangentSpace (𝓡 2) p, inner ℝ (dmap f p v) w = 0 := by
  rw [normalSpace, Submodule.mem_orthogonal]
  constructor
  · intro h v
    exact h _ ⟨v, rfl⟩
  · rintro h _ ⟨v, rfl⟩
    exact h v

variable [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
theorem injective_fderiv_read_imm (hf : Imm f) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) : Function.Injective (fderiv ℝ (f ∘ φ.symm) x) := by
  intro v w hvw
  rw [fderiv_read hf.1 hφ hx, fderiv_read hf.1 hφ hx] at hvw
  exact (chart_mdifferentiable hφ).symm.mfderiv_injective hx (hf.2 _ hvw)

omit [IsManifold (𝓡 2) ∞ M] in
theorem contDiffAt_read (hf : Smooth f) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) : ContDiffAt ℝ ∞ (f ∘ φ.symm) x :=
  (contDiffOn_read hf hφ).contDiffAt (φ.open_target.mem_nhds hx)

theorem normalSpace_eq (hf : Smooth f) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ φ.source) :
    normalSpace f p = (LinearMap.range (fderiv ℝ (f ∘ φ.symm) (φ p)).toLinearMap)ᗮ := by
  rw [normalSpace]
  congr 1
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨mfderiv (𝓡 2) (𝓡 2) φ p v, (dmap_eq_fderiv_read hf hφ hp v).symm⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨u, rfl⟩ := (mdifferentiable_of_mem hφ).mfderiv_surjective hp v
    exact ⟨u, dmap_eq_fderiv_read hf hφ hp u⟩

theorem starProjection_normalSpace (hf : Imm f) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ φ.source) (w : E 4) :
    (normalSpace f p).starProjection w =
      nproj (pdv 0 (f ∘ φ.symm) (φ p)) (pdv 1 (f ∘ φ.symm) (φ p)) w := by
  have h1 := gramDet_pdv_pos (injective_fderiv_read_imm hf hφ (φ.map_source hp))
  rw [← starProjection_eq_nproj h1.ne']
  simp only [normalSpace_eq hf.1 hφ hp, range_fderiv_eq_span]

/-- The normal projection of a smooth field is smooth. -/
theorem contMDiffAt_normalProj (hf : Imm f) {s : M → E 4} (hs : ContMDiffAt (𝓡 2) (𝓡 4) ∞ s p) :
    ContMDiffAt (𝓡 2) (𝓡 4) ∞ (fun q => (normalSpace f q).starProjection (s q)) p := by
  set φ := chartAt (E 2) p
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ φ.source := mem_chart_source _ p
  have hx := φ.map_source hp
  have hG := contDiffAt_read hf.1 hφ hx
  have hs' : ContDiffAt ℝ ∞ (s ∘ φ.symm) (φ p) := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (φ p) ?_
      (contMDiffAt_symm_of_mem_maximalAtlas hφ hx))
    rwa [φ.left_inv hp]
  have h1 := contDiffAt_nproj (gramDet_pdv_pos (injective_fderiv_read_imm hf hφ hx)).ne'
    (contDiffAt_pdv hG 0) (contDiffAt_pdv hG 1) hs'
  refine (ContMDiffAt.comp p h1.contMDiffAt (contMDiffAt_of_mem_maximalAtlas hφ hp)).congr_of_eventuallyEq
    ?_
  filter_upwards [φ.open_source.mem_nhds hp] with q hq
  rw [starProjection_normalSpace hf hφ hq]
  simp [φ.left_inv hq]

omit [IsManifold (𝓡 2) ∞ M] in
/-- In the preferred chart at a point the derivative of a map to the plane is the derivative of the
map read there. -/
theorem mfderiv_eq_fderiv_chartAt {ψ : M → E 2} (h : MDifferentiableAt (𝓡 2) (𝓡 2) ψ p) (v : E 2) :
    (mfderiv (𝓡 2) (𝓡 2) ψ p v : E 2) =
      fderiv ℝ (ψ ∘ (chartAt (E 2) p).symm) (chartAt (E 2) p p) v := by
  have h2 : writtenInExtChartAt (𝓡 2) (𝓡 2) p ψ = ψ ∘ (chartAt (E 2) p).symm := by
    ext x
    simp [writtenInExtChartAt, extChartAt]
  have h3 : (mfderiv (𝓡 2) (𝓡 2) ψ p v : E 2) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 2) (𝓡 2) p ψ) (range (𝓡 2))
        (extChartAt (𝓡 2) p p) v := by
    rw [mfderiv, ite_eq_left h]
    rfl
  rw [h3, h2]
  simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

/-- A tangent vector in the coordinates of a chart. -/
noncomputable def dchart (φ : OpenPartialHomeomorph M (E 2)) (p : M) (v : E 2) : E 2 :=
  mfderiv (𝓡 2) (𝓡 2) φ p v

/-- The second form at a point, in the coordinates of any chart. -/
theorem secondForm_eq_form (hf : Imm f) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ φ.source) (v w : E 2) :
    secondForm f p v w = form (normalHess (f ∘ φ.symm) 0 0 (φ p)) (normalHess (f ∘ φ.symm) 0 1 (φ p))
      (normalHess (f ∘ φ.symm) 1 1 (φ p))
      (dchart φ p v 0) (dchart φ p v 1) (dchart φ p w 0) (dchart φ p w 1) := by
  set χ := chartAt (E 2) p with hχdef
  have hχ : χ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hpχ : p ∈ χ.source := mem_chart_source _ p
  have hy := χ.map_source hpχ
  have hinv : χ.symm (χ p) = p := χ.left_inv hpχ
  set ψ := φ ∘ χ.symm with hψdef
  have hψp : ψ (χ p) = φ p := by simp [hψdef, hinv]
  have hψ : ContDiffAt ℝ ∞ ψ (χ p) := contDiffAt_chart_change hφ hχ hy (by rwa [hinv])
  have hG : ContDiffAt ℝ ∞ (f ∘ φ.symm) (ψ (χ p)) := by
    rw [hψp]
    exact contDiffAt_read hf.1 hφ (φ.map_source hp)
  have h1 : f ∘ χ.symm =ᶠ[𝓝 (χ p)] (f ∘ φ.symm) ∘ ψ := by
    filter_upwards [(χ.continuousAt_symm hy).eventually
      (φ.open_source.mem_nhds (by rwa [hinv]))] with z hz
    simp [hψdef, φ.left_inv hz]
  have hd : ∀ v : E 2, dchart φ p v = fderiv ℝ ψ (χ p) v := fun v =>
    mfderiv_eq_fderiv_chartAt ((mdifferentiable_of_mem hφ).mdifferentiableAt hp) v
  have hN := normalSpace_eq hf.1 hφ hp
  rw [secondForm, secondFormIn, h1.fderiv.fderiv_eq, fderiv_fderiv_comp hG hψ, map_add, hψp, hd v,
    hd w]
  simp only [hN]
  have h0 : (LinearMap.range (fderiv ℝ (f ∘ φ.symm) (φ p)).toLinearMap)ᗮ.starProjection
      (fderiv ℝ (f ∘ φ.symm) (φ p) (fderiv ℝ (fderiv ℝ ψ) (χ p) v w)) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero ⟨_, rfl⟩
  rw [h0, zero_add]
  set v' := fderiv ℝ ψ (χ p) v
  set w' := fderiv ℝ ψ (χ p) w
  have hs := normalHess_symm (contDiffAt_read hf.1 hφ (φ.map_source hp)) 1 0
  conv_lhs => rw [eq_e_add_e v', eq_e_add_e w']
  simp only [map_add, map_smul, add_apply, smul_apply, form]
  simp only [normalHess] at hs ⊢
  rw [hs]
  module

end Charts

section Disks

variable [IsManifold (𝓡 2) ∞ M] {f : M → E 4} {d d' : CoordDisk M} {p : M}

/-- The field `Y` of the disk `d'` in the coordinates of the disk `d`. -/
noncomputable def coef (d d' : CoordDisk M) (p : M) : E 2 :=
  mfderiv (𝓡 2) (𝓡 2) d.coord p (d'.Y p)

omit [IsManifold (𝓡 2) ∞ M] in
theorem coef_zero (d d' : CoordDisk M) (p : M) : coef d d' p 0 = d.dxL p (d'.Y p) := rfl

omit [IsManifold (𝓡 2) ∞ M] in
theorem coef_one (d d' : CoordDisk M) (p : M) : coef d d' p 1 = d.dyL p (d'.Y p) := rfl

theorem coef_eq_fderiv (hp : p ∈ d.coord.source) (hp' : p ∈ d'.coord.source) :
    coef d d' p = fderiv ℝ (d.coord ∘ d'.coord.symm) (d'.coord p) (e 1) := by
  have hy := d'.coord.map_source hp'
  have hinv := d'.coord.left_inv hp'
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) d.coord (d'.coord.symm (d'.coord p)) := by
    rw [hinv]
    exact (mdifferentiable_of_mem d.coord_mem).mdifferentiableAt hp
  have h2 := mfderiv_comp (d'.coord p) h1
    ((mdifferentiable_of_mem d'.coord_mem).mdifferentiableAt_symm hy)
  have h3 := congrArg (fun L => L (e 1)) h2
  rw [mfderiv_eq_fderiv] at h3
  refine Eq.trans ?_ h3.symm
  exact congrArg (fun q => (mfderiv (𝓡 2) (𝓡 2) d.coord q :
    E 2 → E 2) (mfderiv (𝓡 2) (𝓡 2) d'.coord.symm (d'.coord p) (e 1))) hinv.symm

theorem coef_self (hp : p ∈ d.coord.source) : coef d d p = e 1 := by
  rw [coef_eq_fderiv hp hp]
  have h1 : d.coord ∘ d.coord.symm =ᶠ[𝓝 (d.coord p)] id := by
    filter_upwards [d.coord.open_target.mem_nhds (d.coord.map_source hp)] with x hx
    exact d.coord.right_inv hx
  rw [h1.fderiv_eq, fderiv_id]
  rfl

theorem continuousAt_coef (hp : p ∈ d.coord.source) (hp' : p ∈ d'.coord.source) :
    ContinuousAt (coef d d') p := by
  have hc := contDiffAt_chart_change d.coord_mem d'.coord_mem (d'.coord.map_source hp')
    (by rwa [d'.coord.left_inv hp'])
  have h1 : ContinuousAt (fun x => fderiv ℝ (d.coord ∘ d'.coord.symm) x (e 1)) (d'.coord p) :=
    (contDiffAt_pdv hc 1).continuousAt
  refine (h1.comp (d'.coord.continuousAt hp')).congr ?_
  filter_upwards [d.coord.open_source.mem_nhds hp, d'.coord.open_source.mem_nhds hp'] with q hq hq'
  exact (coef_eq_fderiv hq hq').symm

theorem coef_ne_zero (hp : p ∈ d.coord.source) (hp' : p ∈ d'.coord.source) : coef d d' p ≠ 0 := by
  intro h0
  have h1 : d'.Y p = 0 := (mdifferentiable_of_mem d.coord_mem).mfderiv_injective hp
    (h0.trans (map_zero (mfderiv (𝓡 2) (𝓡 2) d.coord p)).symm)
  have h2 := (mdifferentiable_of_mem d'.coord_mem).symm.mfderiv_injective (d'.coord.map_source hp')
    (h1.trans (map_zero (mfderiv (𝓡 2) (𝓡 2) d'.coord.symm (d'.coord p))).symm)
  have h3 : (e 1 : E 2) 1 = (0 : E 2) 1 := congrArg (fun v : E 2 => v 1) h2
  simp [e] at h3

theorem coef_ne_zero' (hp : p ∈ d.coord.source) (hp' : p ∈ d'.coord.source) :
    coef d d' p 0 ≠ 0 ∨ coef d d' p 1 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine coef_ne_zero hp hp' ?_
  ext i
  fin_cases i
  · exact hcon.1
  · exact hcon.2

/-- The coefficients of the second form in the coordinates of a disk. -/
noncomputable def hessAt (f : M → E 4) (d : CoordDisk M) (i j : Fin 2) (p : M) : E 4 :=
  normalHess (d.read f) i j (d.coord p)

/-- The second form on the fields `Y` of two disks, in the coordinates of a third one. -/
theorem secondForm_Y (hf : Imm f) (d d₁ d₂ : CoordDisk M) (hp : p ∈ d.coord.source) :
    secondForm f p (d₁.Y p) (d₂.Y p) = form (hessAt f d 0 0 p) (hessAt f d 0 1 p) (hessAt f d 1 1 p)
      (coef d d₁ p 0) (coef d d₁ p 1) (coef d d₂ p 0) (coef d d₂ p 1) :=
  secondForm_eq_form hf d.coord_mem hp _ _

theorem secondForm_self (hf : Imm f) (hp : p ∈ d.coord.source) :
    secondForm f p (d.Y p) (d.Y p) = hessAt f d 1 1 p := by
  rw [secondForm_Y hf d d d hp, coef_self hp]
  simp [form, e]

omit [IsManifold (𝓡 2) ∞ M] in
theorem contMDiffAt_hessAt (hf : Imm f) (hp : p ∈ d.coord.source) (i j : Fin 2) :
    ContMDiffAt (𝓡 2) (𝓡 4) ∞ (hessAt f d i j) p :=
  ContMDiffAt.comp p (contDiffAt_normalHess d.coord.open_target (contDiffOn_read hf.1 d.coord_mem)
    (fun _ hx => injective_fderiv_read_imm hf d.coord_mem hx) (d.coord.map_source hp) i j).contMDiffAt
    (contMDiffAt_of_mem_maximalAtlas d.coord_mem hp)

/-- The pure vector of the field `Y` of a disk is smooth. -/
theorem contMDiffAt_pure (hf : Imm f) (hp : p ∈ d.coord.source) :
    ContMDiffAt (𝓡 2) (𝓡 4) ∞ (fun q => secondForm f q (d.Y q) (d.Y q)) p := by
  refine (contMDiffAt_hessAt hf hp 1 1).congr_of_eventuallyEq ?_
  filter_upwards [d.coord.open_source.mem_nhds hp] with q hq using secondForm_self hf hq

theorem hessAt_mem (hf : Imm f) (hp : p ∈ d.coord.source) (i j : Fin 2) :
    hessAt f d i j p ∈ normalSpace f p := by
  rw [normalSpace_eq hf.1 d.coord_mem hp]
  exact Submodule.starProjection_apply_mem _ _

omit [IsManifold (𝓡 2) ∞ M] in
theorem secondForm_mem (f : M → E 4) (p : M) (v w : E 2) : secondForm f p v w ∈ normalSpace f p :=
  Submodule.starProjection_apply_mem _ _

omit [IsManifold (𝓡 2) ∞ M] in
theorem crossTest_eq (f : M → E 4) (p : M) (v w : E 2) :
    crossTest f p v w = crossVal (secondForm f p v v) (secondForm f p w w) (secondForm f p v w) := rfl

end Disks

end SurfaceEmbedding.CrossingControl
