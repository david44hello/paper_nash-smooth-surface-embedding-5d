-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LoopConstruction.Geometry

@[expose] public section

/-!
# The curvature of the new metric

The number `K det` of the metric `γ(F) + a² dx²` is continuous in the coordinates of the disk. On the
boundary circle it is that of `γ(F)`, because both agree off the closed disk.
-/

namespace SurfaceEmbedding.LoopConstruction

open Set Topology Filter Manifold
open scoped ContDiff Manifold

section Local

variable {A : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {x : E 2}

theorem contDiffAt_det (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) :
    ContDiffAt ℝ ∞ (fun y => (A y).det) x := by
  simp only [Matrix.det_fin_two]
  exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))

theorem contDiffAt_inv (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) (hd : (A x).det ≠ 0)
    (i j : Fin 2) : ContDiffAt ℝ ∞ (fun y => (A y)⁻¹ i j) x := by
  have h1 := (contDiffAt_det hA).inv hd
  have h2 : ∀ y, (A y)⁻¹ i j = ((A y).det)⁻¹ * (A y).adjugate i j := by
    intro y
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  simp only [h2, Matrix.adjugate_fin_two]
  refine h1.mul ?_
  fin_cases i <;> fin_cases j
  · exact hA 1 1
  · exact (hA 0 1).neg
  · exact (hA 1 0).neg
  · exact hA 0 0

theorem contDiffAt_pd_real {f : E 2 → ℝ} (hf : ContDiffAt ℝ ∞ f x) (i : Fin 2) :
    ContDiffAt ℝ ∞ (pd i f) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem contDiffAt_christoffel' (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x)
    (hd : (A x).det ≠ 0) (k i j : Fin 2) : ContDiffAt ℝ ∞ (christoffel A k i j) x := by
  unfold christoffel
  refine contDiffAt_const.mul (ContDiffAt.sum fun l _ => ?_)
  exact (contDiffAt_inv hA hd k l).mul (((contDiffAt_pd_real (hA j l) i).add
    (contDiffAt_pd_real (hA i l) j)).sub (contDiffAt_pd_real (hA i j) l))

theorem continuousAt_curvDet (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x)
    (hd : (A x).det ≠ 0) : ContinuousAt (fun y => curvLocal A y * (A y).det) x := by
  have h1 := contDiffAt_christoffel' hA hd
  have h2 : ContDiffAt ℝ ∞ (curvLocal A) x := by
    unfold curvLocal
    simp only [div_eq_mul_inv]
    refine ContDiffAt.mul (ContDiffAt.sum fun l _ => ?_) ((contDiffAt_det hA).inv hd)
    refine ContDiffAt.mul ?_ (hA l 0)
    refine ((contDiffAt_pd_real (h1 l 1 1) 0).sub (contDiffAt_pd_real (h1 l 0 1) 1)).add
      (ContDiffAt.sum fun m _ => ?_)
    exact ((h1 m 1 1).mul (h1 l 0 m)).sub ((h1 m 0 1).mul (h1 l 1 m))
  exact h2.continuousAt.mul (contDiffAt_det hA).continuousAt

end Local

section Disk

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
  {F : M → E 4} {d : CoordDisk M} {a : M → ℝ}

/-- The metric `γ(F) + a² dx²`. -/
noncomputable def newMetric (F : M → E 4) (d : CoordDisk M) (a : M → ℝ) : Ten M :=
  gam F + d.sq fun p => a p ^ 2

theorem isSmoothSym_newMetric (hF : Smooth F) (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a)
    (h0 : ∀ p ∉ d.carrier, a p = 0) : IsSmoothSym (newMetric F d a) :=
  (isSmoothSym_gam hF).add (isSmoothSym_sq d (ha.pow 2) fun p hp => by simp [h0 p hp])

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
theorem isPos_newMetric (hF : Imm F) : IsPos (newMetric F d a) := fun p v hv => by
  have h1 := hF.isPos_gam p v hv
  have h2 : 0 ≤ d.sq (fun p => a p ^ 2) p v v :=
    mul_nonneg (sq_nonneg (a p)) (mul_self_nonneg (d.dxL p v))
  exact add_pos_of_pos_of_nonneg h1 h2

theorem continuousAt_newCurv (hF : Imm F) (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a)
    (h0 : ∀ p ∉ d.carrier, a p = 0) {x : E 2} (hx : x ∈ d.coord.target) :
    ContinuousAt (d.curvDet (newMetric F d a)) x := by
  have h1 := isSmoothSym_newMetric (d := d) hF.1 ha h0
  exact continuousAt_curvDet
    (fun i j => (h1.2 d.coord d.coord_mem i j).contDiffAt (d.coord.open_target.mem_nhds hx))
    ((isPos_newMetric hF).posDef_tenMat h1.1 d.coord_mem hx).det_pos.ne'

/-- On the boundary circle the curvature is that of the old metric. -/
theorem newCurv_circle (hF : Imm F) (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a)
    (h0 : ∀ p ∉ d.carrier, a p = 0) {p : M} (hp : p ∈ d.circle) :
    d.curvDet (newMetric F d a) (d.coord p) =
      curvLocal (inducedMat (d.read F)) (d.coord p) * (inducedMat (d.read F) (d.coord p)).det := by
  have hps : p ∈ d.coord.source := d.image_subset (circle_subset d hp)
  have hx := d.coord.map_source hps
  have hG := contDiffAt_read hF d hps
  have h1 := continuousAt_newCurv hF ha h0 hx
  have h2 := continuousAt_curvDet (contDiffAt_inducedMat hG)
    (inducedMat_det_pos (injective_fderiv_read' hF d hx)).ne'
  refine tendsto_nhds_unique_of_frequently_eq h1.tendsto h2.tendsto ?_
  refine (d.coord.continuousAt hps).frequently (p := fun y => d.curvDet (newMetric F d a) y =
    curvLocal (inducedMat (d.read F)) y * (inducedMat (d.read F) y).det) ?_
  refine ((frequently_not_mem d hp).and_eventually (d.coord.open_source.mem_nhds hps)).mono ?_
  rintro q ⟨hq, hqs⟩
  have hq' := d.coord.map_source hqs
  have h3 : tenMat (newMetric F d a) d.coord =ᶠ[𝓝 (d.coord q)] inducedMat (d.read F) := by
    filter_upwards [d.coord.open_target.mem_nhds hq',
      (d.coord.continuousAt_symm hq').eventually ((isClosed_closedDisk d).isOpen_compl.mem_nhds
        (by rw [d.coord.left_inv hqs]; exact hq))] with y hy hy'
    ext i j
    rw [newMetric, tenMat_add, Matrix.add_apply, tenMat_sq,
      h0 _ fun h => hy' (Oblique.carrier_subset d h), tenMat_gam hF.1 d.coord_mem hy]
    simp [inducedMat, CoordDisk.read]
  change curvLocal (tenMat (newMetric F d a) d.coord) (d.coord q) *
    (tenMat (newMetric F d a) d.coord (d.coord q)).det = _
  rw [curvLocal_congr h3, h3.eq_of_nhds]

end Disk

end SurfaceEmbedding.LoopConstruction
