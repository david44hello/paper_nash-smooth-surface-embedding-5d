-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LoopConstruction.Build
public import SurfaceEmbedding.Proofs.LoopConstruction.Vectors
public import SurfaceEmbedding.Proofs.LoopConstruction.Curvature

@[expose] public section

/-!
# The frame over the closed disk and the crossing test on the boundary circle
-/

namespace SurfaceEmbedding.LoopConstruction

open Set Topology Filter Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {F n : M → E 4} {d : CoordDisk M} {a : M → ℝ} {p : M}

section Jets

variable {G : E 2 → E 4} {x : E 2}

theorem pdv_ne_zero (h : Function.Injective (fderiv ℝ G x)) (i : Fin 2) : pdv i G x ≠ 0 := fun h0 => by
  have h1 : e i = 0 := h (h0.trans (map_zero _).symm)
  have h2 := congrArg (fun v : E 2 => v i) h1
  simp [e] at h2

theorem gram2_pdv_pos (h : Function.Injective (fderiv ℝ G x)) :
    0 < gram2 (pdv 0 G x) (pdv 1 G x) := by
  have h1 := inducedMat_det_pos h
  rw [Matrix.det_fin_two] at h1
  simpa only [inducedMat_apply, gram2, real_inner_comm (pdv 0 G x) (pdv 1 G x)] using h1

theorem range_eq_span : LinearMap.range (fderiv ℝ G x).toLinearMap =
    Submodule.span ℝ {pdv 0 G x, pdv 1 G x} := by
  ext w
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v 0, v 1, (fderiv_eq_pdv v).symm⟩
  · rintro ⟨s, t, rfl⟩
    exact ⟨s • e 0 + t • e 1, by simp [pdv]⟩

theorem normalHess_eq_perp2 (hG : ContDiffAt ℝ ∞ G x) (h : Function.Injective (fderiv ℝ G x))
    (i j : Fin 2) :
    normalHess G i j x = perp2 (pdv 0 G x) (pdv 1 G x) (pdv i (pdv j G) x) := by
  rw [normalHess, ← pdv_pdv hG, ← starProjection_eq_perp2 (gram2_pdv_pos h).ne']
  simp only [range_eq_span]

theorem inner_pdv_normalHess (hG : ContDiffAt ℝ ∞ G x) (h : Function.Injective (fderiv ℝ G x))
    (i j : Fin 2) : inner ℝ (pdv 0 G x) (normalHess G i j x) = 0 ∧
      inner ℝ (pdv 1 G x) (normalHess G i j x) = 0 := by
  rw [normalHess_eq_perp2 hG h]
  exact ⟨inner_perp2_left (gram2_pdv_pos h).ne', inner_perp2_right (gram2_pdv_pos h).ne'⟩

/-- Where the amplitude is flat, the slow part of the mixed product is that of the old metric. -/
theorem mixd_of_zero {α : E 2 → ℝ} (hG : ContDiffAt ℝ ∞ G x) (hα : ContDiffAt ℝ ∞ α x)
    (h0 : α x = 0) : mixd G α x = mixd G 0 x := by
  have h1 : g00 G α x = g00 G 0 x := by simp [g00, h0]
  have h2 : pd 1 (g00 G α) x = pd 1 (g00 G 0) x := by
    have h3 : g00 G α = fun y => g00 G 0 y + α y * α y := by
      funext y
      simp only [g00, Pi.zero_apply]
      ring
    have h4 : ContDiffAt ℝ ∞ (g00 G 0) x := contDiffAt_g00 hG contDiffAt_const
    have h5 := hα.differentiableAt (by simp)
    rw [h3, pd_add (h4.differentiableAt (by simp)) (h5.fun_mul h5), pd_mul h5 h5, h0]
    ring
  simp only [mixd, cX, cY, detp, h1, h2]

end Jets

/-- The function of the collar inequality. -/
noncomputable def collarTest (G : E 2 → E 4) (α : E 2 → ℝ) (k : ℝ) (x v : E 2) (X : E 4) : ℝ :=
  ((√(sqS G α x))⁻¹ * (mixd G α x - inner ℝ X (pdv 1 (pdv 1 (pdv 1 G)) x)) * v 0 +
    √(sqS G α x) * v 1) ^ 2 + k * v 0 ^ 2

section Disk

theorem christoffel_eq (hF : Imm F) (d : CoordDisk M) {x : E 2} (hx : x ∈ d.coord.target) :
    christoffel (tenMat (gam F) d.coord) 0 1 1 x = christoffel (inducedMat (d.read F)) 0 1 1 x := by
  refine christoffel_congr ?_ 0 1 1
  filter_upwards [d.coord.open_target.mem_nhds hx] with y hy
  ext i j
  exact tenMat_gam hF.1 d.coord_mem hy i j

/-- The Hessian condition makes the determinant nonzero. -/
theorem hdet_ne_zero (hF : Imm F) (d : CoordDisk M) (hp : p ∈ d.closedDisk)
    (h : 0 < d.hess (gam F) p) :
    hdet (pdv 0 (d.read F) (d.coord p)) (pdv 1 (d.read F) (d.coord p))
      (pdv 1 (pdv 1 (d.read F)) (d.coord p)) ≠ 0 := by
  have hx : d.coord p ∈ d.coord.target := d.coord.map_source (d.image_subset hp)
  intro h0
  have hc := Oblique.christoffel_induced (G := d.read F) (g := inducedMat (d.read F))
    d.coord.open_target (Oblique.contDiffOn_read hF.1 d.coord_mem) (fun x _ i j => rfl) hx
  rw [CoordDisk.hess, christoffel_eq hF d hx, hc] at h
  rw [hdet] at h0
  have h1 : ∀ v w : E 4, inner ℝ v w = (inner ℝ w v : ℝ) := fun v w => (real_inner_comm v w).symm
  change 0 < -(_ * (inner ℝ (pdv 1 (d.read F) (d.coord p)) (pdv 1 (d.read F) (d.coord p)) *
    inner ℝ (pdv 1 (pdv 1 (d.read F)) (d.coord p)) (pdv 0 (d.read F) (d.coord p)) -
      inner ℝ (pdv 0 (d.read F) (d.coord p)) (pdv 1 (d.read F) (d.coord p)) *
        inner ℝ (pdv 1 (pdv 1 (d.read F)) (d.coord p)) (pdv 1 (d.read F) (d.coord p)))) at h
  rw [h1 (pdv 1 (pdv 1 (d.read F)) (d.coord p)) (pdv 0 (d.read F) (d.coord p)),
    h1 (pdv 1 (pdv 1 (d.read F)) (d.coord p)) (pdv 1 (d.read F) (d.coord p)), h0] at h
  simp at h

/-- The normal field in the coordinates of a disk. -/
noncomputable def nrm (d : CoordDisk M) (n : M → E 4) (x : E 2) : E 4 := n (d.coord.symm x)

/-- The jets of the immersion over the closed disk have a frame. -/
theorem mem_frameSet (hF : Imm F) {U : Set M} (hn : IsUnitNormalOn F n U) (d : CoordDisk M)
    (hdU : d.closedDisk ⊆ U) (hp : p ∈ d.closedDisk) (h : 0 < d.hess (gam F) p) :
    posJet (d.read F) (d.coord p) ∈ frameSet (d.coord.target ∩ d.coord.symm ⁻¹' U) (nrm d n) := by
  have hs := d.image_subset hp
  have hx := d.coord.map_source hs
  have hinj := injective_fderiv_read' hF d hx
  have hU : d.coord.symm (d.coord p) ∈ U := by rw [d.coord.left_inv hs]; exact hdU hp
  have hD := hdet_ne_zero hF d hp h
  refine ⟨⟨hx, hU⟩, gram2_of_hdet (pdv_ne_zero hinj 1) hD, fun h0 => ?_⟩
  have h1 := eq_zero_of_perp2 (pdv_ne_zero hinj 1) hD (inner_pdv_normal hF hn.1 d hx hU 0)
    (inner_pdv_normal hF hn.1 d hx hU 1) h0
  have h2 := hn.2 _ hU
  rw [h1, norm_zero] at h2
  exact zero_ne_one h2

/-- The second form on the field `Y` of the disk. -/
theorem secondForm_Y (hF : Imm F) (d : CoordDisk M) (hp : p ∈ d.coord.source) :
    secondForm F p (d.Y p) (d.Y p) = normalHess (d.read F) 1 1 (d.coord p) := by
  rw [secondForm_eq_sum hF d hp, crd_Y d hp]
  simp [e]

theorem secondForm_Y_left (hF : Imm F) (d : CoordDisk M) (hp : p ∈ d.coord.source) (w : E 2) :
    secondForm F p (d.Y p) w = crd d p w 0 • normalHess (d.read F) 0 1 (d.coord p) +
      crd d p w 1 • normalHess (d.read F) 1 1 (d.coord p) := by
  rw [secondForm_eq_sum hF d hp, crd_Y d hp]
  simp [e]

/-- On the boundary circle the mean velocity does not point against the projected normal. -/
theorem zet_mem_slitPlane (hF : Imm F) {U : Set M} (hn : IsUnitNormalOn F n U) (d : CoordDisk M)
    (hdU : d.closedDisk ⊆ U) (hp : p ∈ d.closedDisk) (h : 0 < d.hess (gam F) p)
    (hne : secondForm F p (d.Y p) (d.Y p) ≠ 0)
    (hneg : ‖secondForm F p (d.Y p) (d.Y p)‖⁻¹ • secondForm F p (d.Y p) (d.Y p) ≠ -n p) :
    zet (nrm d n) (posJet (d.read F) (d.coord p)) ∈ Complex.slitPlane := by
  have hs := d.image_subset hp
  have hx := d.coord.map_source hs
  have hinj := injective_fderiv_read' hF d hx
  have hG := contDiffAt_read hF d hs
  have hq : d.coord.symm (d.coord p) = p := d.coord.left_inv hs
  have hU : d.coord.symm (d.coord p) ∈ U := by rw [hq]; exact hdU hp
  have hD := hdet_ne_zero hF d hp h
  have hg := gram2_of_hdet (pdv_ne_zero hinj 1) hD
  rw [secondForm_Y hF d hs] at hne hneg
  have hν : nrm d n (d.coord p) = n p := congrArg n hq
  have hκ : 0 < -christoffel (inducedMat (d.read F)) 0 1 1 (d.coord p) := by
    rw [← christoffel_eq hF d hx]
    exact h
  have h1 := inner_pdv_normalHess hG hinj 1 1
  have h2 := coor_mem_slitPlane (ν := nrm d n (d.coord p))
    (H := normalHess (d.read F) 1 1 (d.coord p))
    (γ := christoffel (inducedMat (d.read F)) 1 1 1 (d.coord p)) (pdv_ne_zero hinj 1) hD
    (hn.2 _ hU) (inner_pdv_normal hF hn.1 d hx hU 0) (inner_pdv_normal hF hn.1 d hx hU 1) hκ ?_
    h1.1 h1.2 hne (by rw [hν]; exact hneg)
  · have h3 : loopMean (posJet (d.read F) (d.coord p)) = perp2 (pdv 1 (d.read F) (d.coord p))
        (pdv 1 (pdv 1 (d.read F)) (d.coord p)) (pdv 0 (d.read F) (d.coord p)) :=
      loopMean_eq (j := posJet (d.read F) (d.coord p)) hg.ne'
    rw [zet, h3]
    exact h2
  · rw [normalHess_eq hG hinj, Fin.sum_univ_two]
    module

/-- On the boundary circle the collar function is the crossing test. -/
theorem collarTest_circle [T2Space M] (hF : Imm F) (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a)
    (h0 : ∀ p ∉ d.carrier, a p = 0) (hp : p ∈ d.circle)
    (hne : secondForm F p (d.Y p) (d.Y p) ≠ 0) (w : E 2) :
    collarTest (d.read F) (amp d a) (d.curvDet (newMetric F d a) (d.coord p)) (d.coord p) (crd d p w)
      (pdv 0 (d.read F) (d.coord p)) = crossTest F p (d.Y p) w := by
  have hpc := circle_subset d hp
  have hs := d.image_subset hpc
  have hx := d.coord.map_source hs
  have hinj := injective_fderiv_read' hF d hx
  have hG := contDiffAt_read hF d hs
  have hα : ContDiffAt ℝ ∞ (amp d a) (d.coord p) :=
    (contDiffOn_read_real ha d.coord_mem).contDiffAt (d.coord.open_target.mem_nhds hx)
  have hα0 : amp d a (d.coord p) = 0 := by
    rw [amp, d.coord.left_inv hs]
    exact h0 p fun h => disjoint_left.1 (disjoint_carrier_circle d) h hp
  rw [secondForm_Y hF d hs] at hne
  have hd : detp (d.read F) (amp d a) (d.coord p) ≠ 0 := (detp_pos (gram2_pdv_pos hinj)).ne'
  have hd0 : detp (d.read F) 0 (d.coord p) ≠ 0 := (detp_pos (gram2_pdv_pos hinj)).ne'
  set x := d.coord p
  set G := d.read F
  have h1 : inner ℝ (normalHess G 1 1 x) (normalHess G 1 1 x) = sqS G (amp d a) x := by
    rw [normalHess_eq_perp2 hG hinj]
    exact (isLead_pdv hα0).perp2_self hd
  have h2 : √(sqS G (amp d a) x) = ‖normalHess G 1 1 x‖ := by rw [← h1, norm_eq_sqrt_real_inner]
  have h3 : mixd G (amp d a) x - inner ℝ (pdv 0 G x) (pdv 1 (pdv 1 (pdv 1 G)) x) =
      inner ℝ (normalHess G 0 1 x) (normalHess G 1 1 x) := by
    rw [mixd_of_zero hG hα hα0, ← inner_pdv_lead (α := 0) hG (differentiableAt_pdv hG 0)
      (Eventually.of_forall fun y => isLead_pdv rfl), ← normalHess_eq_perp2 hG hinj 1 1,
      pdv_comm hG 1 0]
    have h4 : normalHess G 0 1 x = (LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ.starProjection
        (pdv 0 (pdv 1 G) x) := by rw [normalHess, pdv_pdv hG]
    have h5 : normalHess G 1 1 x ∈ (LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ :=
      Submodule.starProjection_apply_mem _ _
    rw [h4, Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 h5]
  have h4 : curvLocal (inducedMat G) x * (inducedMat G x).det =
      inner ℝ (normalHess G 0 0 x) (normalHess G 1 1 x) - ‖normalHess G 0 1 x‖ ^ 2 :=
    gauss_formula d.coord.open_target (Oblique.contDiffOn_read hF.1 d.coord_mem)
      (fun y hy => injective_fderiv_read' hF d hy) hx
  have h5 : d.curvDet (newMetric F d a) x =
      inner ℝ (normalHess G 0 0 x) (normalHess G 1 1 x) - ‖normalHess G 0 1 x‖ ^ 2 :=
    (newCurv_circle hF ha h0 hp).trans h4
  rw [collarTest, h2, h3, h5, ← crossing_formula hne, crossTest, secondForm_Y hF d hs, secondForm_Y_left hF d hs,
    secondForm_eq_sum hF d hs w w]

end Disk

end SurfaceEmbedding.LoopConstruction
