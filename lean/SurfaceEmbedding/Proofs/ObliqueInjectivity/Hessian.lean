-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Charts

@[expose] public section

/-!
# The Hessian of the coordinate and the plane of the loops

The Christoffel symbol `Γ⁰₁₁` of the metric induced by `G` is
`(⟨G₁, G₁⟩⟨G₁₁, G₀⟩ - ⟨G₀, G₁⟩⟨G₁₁, G₁⟩) / det`. If it is not zero, no nonzero tangent vector is orthogonal
to `G₁` and `G₁₁`.
-/

namespace SurfaceEmbedding.Oblique

open Set Topology Manifold Filter
open scoped Manifold ContDiff

theorem contDiffOn_pdv {n : ℕ} {G : E 2 → E n} {U : Set (E 2)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (i : Fin 2) : ContDiffOn ℝ ∞ (pdv i G) U :=
  (hG.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const

theorem differentiableAt_of_contDiffOn {n : ℕ} {G : E 2 → E n} {U : Set (E 2)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) {x : E 2} (hx : x ∈ U) : DifferentiableAt ℝ G x :=
  (hG.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

/-- The mixed second derivatives agree. -/
theorem pdv_comm {n : ℕ} {G : E 2 → E n} {U : Set (E 2)} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    {x : E 2} (hx : x ∈ U) (i j : Fin 2) : pdv i (pdv j G) x = pdv j (pdv i G) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ G) x :=
    ((hG.fderiv_of_isOpen (m := ∞) hU (by simp)).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
  have h2 : ∀ k l : Fin 2, pdv k (pdv l G) x = fderiv ℝ (fderiv ℝ G) x (e k) (e l) := by
    intro k l
    have h3 : HasFDerivAt (pdv l G) ((fderiv ℝ (fderiv ℝ G) x).flip (e l)) x := by
      simpa [pdv] using! h1.hasFDerivAt.clm_apply (hasFDerivAt_const (e l) x)
    rw [pdv, h3.fderiv, ContinuousLinearMap.flip_apply]
  rw [h2, h2]
  exact (hG.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp) _ _

theorem pd_inner {n : ℕ} {G H : E 2 → E n} {x : E 2} (hG : DifferentiableAt ℝ G x)
    (hH : DifferentiableAt ℝ H x) (i : Fin 2) :
    pd i (fun y => inner ℝ (G y) (H y)) x = inner ℝ (G x) (pdv i H x) + inner ℝ (pdv i G x) (H x) :=
  fderiv_inner_apply ℝ hG hH (e i)

/-- The Christoffel symbol `Γ⁰₁₁` of an induced metric. -/
theorem christoffel_induced {n : ℕ} {G : E 2 → E n} {U : Set (E 2)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) {g : E 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : ∀ x ∈ U, ∀ i j, g x i j = inner ℝ (pdv i G x) (pdv j G x)) {x : E 2} (hx : x ∈ U) :
    christoffel g 0 1 1 x = ((g x).det)⁻¹ *
      (inner ℝ (pdv 1 G x) (pdv 1 G x) * inner ℝ (pdv 1 (pdv 1 G) x) (pdv 0 G x) -
        inner ℝ (pdv 0 G x) (pdv 1 G x) * inner ℝ (pdv 1 (pdv 1 G) x) (pdv 1 G x)) := by
  have hd : ∀ i, DifferentiableAt ℝ (pdv i G) x := fun i =>
    differentiableAt_of_contDiffOn hU (contDiffOn_pdv hU hG i) hx
  have h1 : ∀ k i j, pd k (fun y => g y i j) x =
      inner ℝ (pdv i G x) (pdv k (pdv j G) x) + inner ℝ (pdv k (pdv i G) x) (pdv j G x) := by
    intro k i j
    have h2 : (fun y => g y i j) =ᶠ[𝓝 x] fun y => inner ℝ (pdv i G y) (pdv j G y) := by
      filter_upwards [hU.mem_nhds hx] with y hy using hg y hy i j
    rw [pd, h2.fderiv_eq]
    exact pd_inner (hd i) (hd j) k
  have h3 : (g x)⁻¹ 0 0 = ((g x).det)⁻¹ * inner ℝ (pdv 1 G x) (pdv 1 G x) := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    simp [hg x hx]
  have h4 : (g x)⁻¹ 0 1 = -(((g x).det)⁻¹ * inner ℝ (pdv 0 G x) (pdv 1 G x)) := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    simp [hg x hx]
  have h5 := pdv_comm hU hG hx 0 1
  rw [christoffel, Fin.sum_univ_two, h3, h4]
  simp only [h1, h5]
  rw [real_inner_comm (pdv 1 (pdv 1 G) x) (pdv 1 G x), real_inner_comm (pdv 1 (pdv 0 G) x) (pdv 1 G x)]
  ring

theorem mem_loopPlane {j : PosJet} {w : E 4} :
    w ∈ loopPlane j ↔ inner ℝ (j.2 1) w = 0 ∧ inner ℝ (j.2 4) w = 0 := by
  rw [loopPlane, Submodule.mem_orthogonal]
  constructor
  · intro h
    exact ⟨h _ (Submodule.subset_span (by simp)), h _ (Submodule.subset_span (by simp))⟩
  · rintro ⟨h1, h2⟩ v hv
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
    rw [inner_add_left, inner_smul_left, inner_smul_left, h1, h2]
    simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The matrix of the induced metric in a chart. -/
theorem tenMat_gam {F : M → E 4} (hF : Smooth F) {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target) (i j : Fin 2) :
    tenMat (gam F) φ x i j = inner ℝ (pdv i (F ∘ φ.symm) x) (pdv j (F ∘ φ.symm) x) := by
  rw [pdv, pdv, fderiv_read_apply hF hφ hx, fderiv_read_apply hF hφ hx]
  rfl

/-- Where the Hessian of `x` in the direction `∂_y` is positive, a tangent vector orthogonal to `F_y`
and `F_yy` is zero. -/
theorem loopPlane_disjoint {F : M → E 4} (hF : Smooth F) (d : CoordDisk M) {p : M}
    (hp : p ∈ d.closedDisk) (h : 0 < d.hess (gam F) p) :
    Disjoint (loopPlane (d.coord p, jet (d.read F) (d.coord p)))
      (LinearMap.range (fderiv ℝ (d.read F) (d.coord p)).toLinearMap) := by
  have hx : d.coord p ∈ d.coord.target := d.coord.map_source (d.image_subset hp)
  rw [CoordDisk.hess, christoffel_induced d.coord.open_target (contDiffOn_read hF d.coord_mem)
    (fun x hx i j => tenMat_gam hF d.coord_mem hx i j) hx] at h
  rw [Submodule.disjoint_def]
  rintro w hw ⟨v, rfl⟩
  obtain ⟨h1, h2⟩ := mem_loopPlane.mp hw
  set G := d.read F with hGdef
  set x := d.coord p with hxdef
  change 0 < -(_ * (inner ℝ (pdv 1 G x) (pdv 1 G x) * inner ℝ (pdv 1 (pdv 1 G) x) (pdv 0 G x) -
        inner ℝ (pdv 0 G x) (pdv 1 G x) * inner ℝ (pdv 1 (pdv 1 G) x) (pdv 1 G x))) at h
  have h3 : fderiv ℝ G x v = v 0 • pdv 0 G x + v 1 • pdv 1 G x := by
    conv_lhs => rw [eq_basis v, map_add, map_smul, map_smul]
    rfl
  change inner ℝ (pdv 1 G x) (fderiv ℝ G x v) = 0 at h1
  change inner ℝ (pdv 1 (pdv 1 G) x) (fderiv ℝ G x v) = 0 at h2
  change fderiv ℝ G x v = 0
  rw [h3, inner_add_right, inner_smul_right, inner_smul_right] at h1 h2
  rw [real_inner_comm (pdv 0 G x) (pdv 1 G x)] at h1
  set D := inner ℝ (pdv 1 G x) (pdv 1 G x) * inner ℝ (pdv 1 (pdv 1 G) x) (pdv 0 G x) -
        inner ℝ (pdv 0 G x) (pdv 1 G x) * inner ℝ (pdv 1 (pdv 1 G) x) (pdv 1 G x) with hD
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0] at h
    simp at h
  have h4 : v 0 * D = 0 := by
    rw [hD]
    linear_combination inner ℝ (pdv 1 G x) (pdv 1 G x) * h2 -
      inner ℝ (pdv 1 (pdv 1 G) x) (pdv 1 G x) * h1
  have h5 : v 1 * D = 0 := by
    rw [hD]
    linear_combination inner ℝ (pdv 1 (pdv 1 G) x) (pdv 0 G x) * h1 -
      inner ℝ (pdv 0 G x) (pdv 1 G x) * h2
  rw [h3, (mul_eq_zero.mp h4).resolve_right hD0, (mul_eq_zero.mp h5).resolve_right hD0]
  simp

end SurfaceEmbedding.Oblique
