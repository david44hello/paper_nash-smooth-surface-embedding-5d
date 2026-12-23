-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Loops
public import SurfaceEmbedding.Proofs.TensorBasics
public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Asymptotics

@[expose] public section

/-!
# The second fundamental form and the fields `Y` in the coordinates of a disk
-/

namespace SurfaceEmbedding.LoopConstruction

open Set Topology Filter Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

section Charts

variable {φ ψ : OpenPartialHomeomorph M (E 2)}

/-- The derivative of a chart of the atlas, read in the preferred chart. -/
theorem mfderiv_chart_eq (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M} (hp : p ∈ φ.source)
    (v : E 2) :
    (mfderiv (𝓡 2) (𝓡 2) φ p v : E 2) =
      fderiv ℝ (φ ∘ (chartAt (E 2) p).symm) (chartAt (E 2) p p) v := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) φ p :=
    (contMDiffAt_of_mem_maximalAtlas hφ hp).mdifferentiableAt (by simp)
  have h2 : writtenInExtChartAt (𝓡 2) (𝓡 2) p φ = φ ∘ (chartAt (E 2) p).symm := by
    ext x
    simp [writtenInExtChartAt, extChartAt]
  have h3 : (mfderiv (𝓡 2) (𝓡 2) φ p v : E 2) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 2) (𝓡 2) p φ) (range (𝓡 2))
        (extChartAt (𝓡 2) p p) v := by
    rw [mfderiv, ite_eq_left h1]
    rfl
  rw [h3, h2]
  simp [extChartAt]
  rfl

variable [IsManifold (𝓡 2) ∞ M]

/-- The chain rule for the change of two charts. -/
theorem fderiv_change (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M} (hp : p ∈ φ.source) (hp' : p ∈ ψ.source)
    (v : E 2) :
    fderiv ℝ (ψ ∘ φ.symm) (φ p) v =
      (mfderiv (𝓡 2) (𝓡 2) ψ p (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p) v : E 2) : E 2) := by
  have hx := φ.map_source hp
  generalize hq : φ p = x at hx ⊢
  obtain rfl : φ.symm x = p := by rw [← hq, φ.left_inv hp]
  have h1 := mfderiv_comp x ((mdifferentiable_of_mem hψ).mdifferentiableAt hp')
    ((mdifferentiable_of_mem hφ).mdifferentiableAt_symm hx)
  have h2 := congrArg (fun L => L v) h1
  rw [mfderiv_eq_fderiv] at h2
  exact h2

/-- A chart after its inverse has the derivative one. -/
theorem mfderiv_symm_apply (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M} (hp : p ∈ φ.source)
    (v : E 2) :
    (mfderiv (𝓡 2) (𝓡 2) φ p (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p) v : E 2) : E 2) = v := by
  rw [← fderiv_change hφ hφ hp hp]
  have h1 : φ ∘ φ.symm =ᶠ[𝓝 (φ p)] id := by
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hp)] with y hy using φ.right_inv hy
  rw [h1.fderiv_eq, fderiv_id]
  rfl

end Charts

section Coordinates

variable [IsManifold (𝓡 2) ∞ M]

/-- The coordinates of a tangent vector of a disk. -/
noncomputable def crd (d : CoordDisk M) (p : M) (v : E 2) : E 2 := mfderiv (𝓡 2) (𝓡 2) d.coord p v

omit [IsManifold (𝓡 2) ∞ M] in
theorem dxL_eq (d : CoordDisk M) (p : M) (v : E 2) : d.dxL p v = crd d p v 0 := rfl

omit [IsManifold (𝓡 2) ∞ M] in
theorem dyL_eq (d : CoordDisk M) (p : M) (v : E 2) : d.dyL p v = crd d p v 1 := rfl

theorem crd_Y (d : CoordDisk M) {p : M} (hp : p ∈ d.coord.source) : crd d p (d.Y p) = e 1 :=
  mfderiv_symm_apply d.coord_mem hp (e 1)

theorem Y_ne_zero (d : CoordDisk M) {p : M} (hp : p ∈ d.coord.source) : d.Y p ≠ 0 := fun h0 => by
  have h1 := crd_Y d hp
  rw [h0, crd] at h1
  have h2 := congrArg (fun v : E 2 => v 1) ((map_zero (mfderiv (𝓡 2) (𝓡 2) d.coord p)).symm.trans h1)
  simp [e] at h2
  exact zero_ne_one (α := ℝ) h2

/-- The coordinates of the field `Y` of another disk depend continuously on the point. -/
theorem continuousAt_crd_Y (d d' : CoordDisk M) {p : M} (hp : p ∈ d.coord.source)
    (hp' : p ∈ d'.coord.source) : ContinuousAt (fun q => crd d q (d'.Y q)) p := by
  have h1 : (fun q => crd d q (d'.Y q)) =ᶠ[𝓝 p] fun q =>
      fderiv ℝ (d.coord ∘ d'.coord.symm) (d'.coord q) (e 1) := by
    filter_upwards [d.coord.open_source.mem_nhds hp, d'.coord.open_source.mem_nhds hp'] with q hq hq'
    exact (fderiv_change d'.coord_mem d.coord_mem hq' hq (e 1)).symm
  refine ContinuousAt.congr ?_ h1.symm
  have h2 : ContDiffAt ℝ ∞ (d.coord ∘ d'.coord.symm) (d'.coord p) :=
    contDiffAt_chart_change d.coord_mem d'.coord_mem (d'.coord.map_source hp')
      (by rw [d'.coord.left_inv hp']; exact hp)
  exact ContinuousAt.comp (g := fun x => fderiv ℝ (d.coord ∘ d'.coord.symm) x (e 1))
    (contDiffAt_pdv h2 1).continuousAt (d'.coord.continuousAt hp')

variable {F : M → E 4}

/-- The second fundamental form in the coordinates of a disk. -/
theorem secondForm_eq (hF : Imm F) (d : CoordDisk M) {p : M} (hp : p ∈ d.coord.source) (u w : E 2) :
    secondForm F p u w =
      (LinearMap.range (fderiv ℝ (d.read F) (d.coord p)).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ (d.read F)) (d.coord p) (crd d p u) (crd d p w)) := by
  set φ := chartAt (E 2) p with hφdef
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hpφ : p ∈ φ.source := mem_chart_source _ p
  have hy := φ.map_source hpφ
  have hsp : φ.symm (φ p) = p := φ.left_inv hpφ
  let ψ : E 2 → E 2 := d.coord ∘ φ.symm
  have hψy : ψ (φ p) = d.coord p := congrArg d.coord hsp
  have hψ : ContDiffAt ℝ ∞ ψ (φ p) :=
    contDiffAt_chart_change d.coord_mem hφ hy (by rw [hsp]; exact hp)
  have hG : ContDiffAt ℝ ∞ (d.read F) (ψ (φ p)) := by
    rw [hψy]
    exact (Oblique.contDiffOn_read hF.1 d.coord_mem).contDiffAt
      (d.coord.open_target.mem_nhds (d.coord.map_source hp))
  have h1 : F ∘ φ.symm =ᶠ[𝓝 (φ p)] d.read F ∘ ψ := by
    filter_upwards [(φ.continuousAt_symm hy).eventually
      (d.coord.open_source.mem_nhds (by rw [hsp]; exact hp))] with z hz
    exact congrArg F (d.coord.left_inv hz).symm
  have h2 : fderiv ℝ (fderiv ℝ (F ∘ φ.symm)) (φ p) = fderiv ℝ (fderiv ℝ (d.read F ∘ ψ)) (φ p) :=
    h1.fderiv.fderiv_eq
  have hinj : Function.Injective (fderiv ℝ (d.read F ∘ ψ) (φ p)) := by
    rw [← h1.fderiv_eq]
    intro v v' hv
    refine hF.2 p ?_
    rw [Oblique.dmap_eq_fderiv hF.1, Oblique.dmap_eq_fderiv hF.1]
    exact hv
  have h3 : normalSpace F p =
      (LinearMap.range (fderiv ℝ (d.read F) (d.coord p)).toLinearMap)ᗮ := by
    have h4 := range_fderiv_comp hG hψ hinj
    rw [hψy, ← h1.fderiv_eq] at h4
    rw [normalSpace, ← h4]
    congr 1
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, (Oblique.dmap_eq_fderiv hF.1 p v).symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v, Oblique.dmap_eq_fderiv hF.1 p v⟩
  have h5 : ∀ v, fderiv ℝ ψ (φ p) v = crd d p v := fun v => (mfderiv_chart_eq d.coord_mem hp v).symm
  rw [secondForm, secondFormIn, ← hφdef, h2, fderiv_fderiv_comp hG hψ, map_add, h5, h5, hψy]
  simp only [h3]
  have h6 : (LinearMap.range (fderiv ℝ (d.read F) (d.coord p)).toLinearMap)ᗮ.starProjection
      (fderiv ℝ (d.read F) (d.coord p) (fderiv ℝ (fderiv ℝ ψ) (φ p) u w)) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero ⟨_, rfl⟩
  rw [h6, zero_add]

omit [IsManifold (𝓡 2) ∞ M] in
theorem contDiffAt_read (hF : Imm F) (d : CoordDisk M) {p : M} (hp : p ∈ d.coord.source) :
    ContDiffAt ℝ ∞ (d.read F) (d.coord p) :=
  (Oblique.contDiffOn_read hF.1 d.coord_mem).contDiffAt
    (d.coord.open_target.mem_nhds (d.coord.map_source hp))

/-- The second fundamental form as a combination of its values on the coordinate fields. -/
theorem secondForm_eq_sum (hF : Imm F) (d : CoordDisk M) {p : M} (hp : p ∈ d.coord.source)
    (u w : E 2) :
    secondForm F p u w = (crd d p u 0 * crd d p w 0) • normalHess (d.read F) 0 0 (d.coord p) +
      (crd d p u 0 * crd d p w 1 + crd d p u 1 * crd d p w 0) • normalHess (d.read F) 0 1 (d.coord p) +
      (crd d p u 1 * crd d p w 1) • normalHess (d.read F) 1 1 (d.coord p) := by
  have h1 := normalHess_symm (contDiffAt_read hF d hp) 1 0
  rw [secondForm_eq hF d hp]
  conv_lhs => rw [eq_e_add_e (crd d p u), eq_e_add_e (crd d p w)]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_add, smul_smul]
  simp only [normalHess] at h1 ⊢
  rw [h1]
  module

/-- The derivative read in the coordinates of a disk is injective. -/
theorem injective_fderiv_read' (hF : Imm F) (d : CoordDisk M) {x : E 2} (hx : x ∈ d.coord.target) :
    Function.Injective (fderiv ℝ (d.read F) x) := by
  intro v w hvw
  rw [CoordDisk.read, Oblique.fderiv_read_apply hF.1 d.coord_mem hx,
    Oblique.fderiv_read_apply hF.1 d.coord_mem hx] at hvw
  exact (mdifferentiable_of_mem d.coord_mem).symm.mfderiv_injective hx (hF.2 _ hvw)

omit [IsManifold (𝓡 2) ∞ M] in
/-- A normal vector is orthogonal to the coordinate derivatives. -/
theorem inner_pdv_normal {U : Set M} {n : M → E 4} (hF : Imm F) (hn : IsNormalOn F n U)
    (d : CoordDisk M) {x : E 2} (hx : x ∈ d.coord.target) (hU : d.coord.symm x ∈ U) (i : Fin 2) :
    inner ℝ (pdv i (d.read F) x) (n (d.coord.symm x)) = 0 := by
  rw [pdv, CoordDisk.read, Oblique.fderiv_read_apply hF.1 d.coord_mem hx]
  exact hn.2 _ hU _

end Coordinates

section Boundary

variable [T2Space M]

theorem isClosed_closedDisk (d : CoordDisk M) : IsClosed d.closedDisk :=
  (Oblique.isCompact_closedDisk d).isClosed

omit [T2Space M] in
theorem isOpen_carrier (d : CoordDisk M) : IsOpen d.carrier :=
  d.round.isOpen_image_symm_of_subset_target Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans d.closedBall_subset)

omit [T2Space M] in
theorem isCompact_circle (d : CoordDisk M) : IsCompact d.circle :=
  (isCompact_sphere _ _).image_of_continuousOn
    (d.round.continuousOn_symm.mono (Metric.sphere_subset_closedBall.trans d.closedBall_subset))

omit [T2Space M] in
theorem circle_subset (d : CoordDisk M) : d.circle ⊆ d.closedDisk :=
  image_mono Metric.sphere_subset_closedBall

omit [T2Space M] in
theorem closedDisk_eq (d : CoordDisk M) : d.closedDisk = d.carrier ∪ d.circle := by
  rw [CoordDisk.closedDisk, CoordDisk.carrier, CoordDisk.circle, ← image_union,
    Metric.ball_union_sphere]

omit [T2Space M] in
theorem disjoint_carrier_circle (d : CoordDisk M) : Disjoint d.carrier d.circle := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have h1 := d.round.symm.injOn (d.closedBall_subset (Metric.sphere_subset_closedBall hy))
    (d.closedBall_subset (Metric.ball_subset_closedBall hx)) hxy
  rw [h1] at hy
  exact (Metric.mem_ball.1 hx).ne (Metric.mem_sphere.1 hy)

omit [T2Space M] in
/-- Every point of the boundary circle is a limit of points off the closed disk. -/
theorem frequently_not_mem (d : CoordDisk M) {p : M} (hp : p ∈ d.circle) :
    ∃ᶠ q in 𝓝 p, q ∉ d.closedDisk := by
  obtain ⟨x, hx, rfl⟩ := hp
  have hxt : x ∈ d.round.target := d.closedBall_subset (Metric.sphere_subset_closedBall hx)
  have h1 : x ∈ closure (Metric.closedBall d.center d.radius)ᶜ := by
    rw [closure_compl, interior_closedBall _ d.radius_pos.ne']
    exact fun h2 => (Metric.mem_ball.1 h2).ne (Metric.mem_sphere.1 hx)
  have h2 : ∃ᶠ y in 𝓝 x, y ∉ Metric.closedBall d.center d.radius := mem_closure_iff_frequently.1 h1
  have h3 := (h2.and_eventually (d.round.open_target.mem_nhds hxt)).mono
    (q := fun y => d.round.symm y ∉ d.closedDisk) fun y hy => by
      rintro ⟨z, hz, hzy⟩
      exact hy.1 (d.round.symm.injOn (d.closedBall_subset hz) hy.2 hzy ▸ hz)
  exact (d.round.continuousAt_symm hxt).frequently h3

end Boundary

end SurfaceEmbedding.LoopConstruction
