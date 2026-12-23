-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.GenericPosition.Planar

@[expose] public section

/-!
# A disk read in the chart of a new disk

The first coordinate of a given disk, read in another chart, has a gradient without zeros. The circles of
given disks and of new disks are circles of auxiliary triples, so that the tools for triples apply.
-/

namespace SurfaceEmbedding.GenericPosition

open Set Topology Filter Metric Manifold MeasureTheory Decomposition
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

section Gradient

/-- The gradient of the first coordinate of a disk, read in a chart. -/
noncomputable def gr (d : CoordDisk M) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) : E 2 :=
  !₂[fderiv ℝ (d.coord ∘ φ.symm) x (e 0) 0, fderiv ℝ (d.coord ∘ φ.symm) x (e 1) 0]

/-- The image of a tangent vector under the derivative of a chart, as a vector of the plane. -/
noncomputable def vel (φ : OpenPartialHomeomorph M (E 2)) (p : M) (v : E 2) : E 2 :=
  mfderiv (𝓡 2) (𝓡 2) φ p v

/-- The points of a chart at which the coordinates of the disk are defined. -/
def dom (d : CoordDisk M) (φ : OpenPartialHomeomorph M (E 2)) : Set (E 2) :=
  φ.target ∩ φ.symm ⁻¹' d.coord.source

variable [IsManifold (𝓡 2) ∞ M] {d : CoordDisk M} {φ : OpenPartialHomeomorph M (E 2)}

omit [IsManifold (𝓡 2) ∞ M] in
lemma mem_dom {p : M} (hp : p ∈ φ.source) (hp' : p ∈ d.coord.source) : φ p ∈ dom d φ :=
  ⟨φ.map_source hp, by rwa [mem_preimage, φ.left_inv hp]⟩

lemma vel_ne_zero (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M} (hp : p ∈ φ.source) {v : E 2}
    (hv : v ≠ 0) : vel φ p v ≠ 0 := Tri.mfderiv_injective (v := v) hφ hp hv

lemma dxL_eq_gr (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M} (hp : p ∈ φ.source)
    (hp' : p ∈ d.coord.source) (v : E 2) : (d.dxL p : E 2 →L[ℝ] ℝ) v =
      inner ℝ (gr d φ (φ p)) (vel φ p v) := by
  have h1 := congrArg (fun w : E 2 => w 0) (Tri.mfderiv_change hφ d.coord_mem hp hp' v)
  refine h1.trans ?_
  refine (lin_apply (fderiv ℝ (d.coord ∘ φ.symm) (φ p)) (vel φ p v) 0).trans ?_
  rw [inner_eq, Fin.sum_univ_two]
  rfl

lemma gr_ne_zero (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ dom d φ) :
    gr d φ x ≠ 0 := by
  intro h0
  have hp := φ.map_target hx.1
  obtain ⟨v, hv⟩ := (mdifferentiable_of_mem d.coord_mem).mfderiv_surjective hx.2 (e 0)
  have h1 := dxL_eq_gr hφ hp hx.2 v
  rw [φ.right_inv hx.1, h0, inner_zero_left] at h1
  have h2 : (d.dxL (φ.symm x) : E 2 →L[ℝ] ℝ) v = (e 0 : E 2) 0 :=
    congrArg (fun w : E 2 => w 0) hv
  rw [h1] at h2
  simp [e] at h2

omit [IsManifold (𝓡 2) ∞ M] in
lemma differentiableAt_gr (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ dom d φ) : DifferentiableAt ℝ (gr d φ) x := by
  have h1 := contDiffAt_chart_change d.coord_mem hφ hx.1 hx.2
  have h2 : ∀ i, DifferentiableAt ℝ (fun y => fderiv ℝ (d.coord ∘ φ.symm) y (e i) 0) x := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp x
      ((h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)).differentiableAt (by simp)
  refine differentiableAt_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [gr] using h2 0
  · simpa [gr] using h2 1

end Gradient

section Sets

omit [ChartedSpace (E 2) M] in
lemma closedDisk_subset_round (φ : OpenPartialHomeomorph M (E 2)) {c : E 2} {r : ℝ}
    (h : closedBall c r ⊆ φ.target) : φ.symm '' closedBall c r ⊆ φ.source := by
  rintro _ ⟨x, hx, rfl⟩
  exact φ.map_target (h hx)

lemma isCompact_closedDisk (d : CoordDisk M) : IsCompact d.closedDisk :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (d.round.continuousOn_symm.mono d.closedBall_subset)

lemma circle_subset_closedDisk (d : CoordDisk M) : d.circle ⊆ d.closedDisk :=
  image_mono sphere_subset_closedBall

end Sets

section Triples

/-- A small enlargement of a disk stays in the chart. -/
lemma exists_margin {U : Set (E 2)} (hU : IsOpen U) {c : E 2} {ρ L A ε : ℝ} (hρ : 0 < ρ)
    (hc : closedBall c ρ ⊆ U) (hA : L * ρ < A) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ < ρ ∧ δ < ε ∧ closedBall c (ρ + 4 * δ) ⊆ U ∧ δ + L * (ρ + 4 * δ) < A := by
  obtain ⟨η, hη, hη'⟩ := (isCompact_closedBall c ρ).exists_cthickening_subset_open hU hc
  rw [cthickening_closedBall hη.le hρ.le] at hη'
  have h1 : Tendsto (fun δ : ℝ => δ + L * (ρ + 4 * δ)) (𝓝[>] 0) (𝓝 (0 + L * (ρ + 4 * 0))) :=
    (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ + L * (ρ + 4 * δ) < A := h1.eventually_lt_const (by simpa using hA)
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (min ρ (min ε (η / 4))) :=
    Ioo_mem_nhdsGT (by positivity)
  obtain ⟨δ, h4, h5, h6⟩ := (h2.and h3).exists
  rw [lt_min_iff, lt_min_iff] at h6
  exact ⟨δ, h5, h6.1, h6.2.1, (closedBall_subset_closedBall (by linarith [h6.2.2])).trans hη', h4⟩

/-- The triple of phases with the given first phase. The disk has radius `ρ` when the admissible change of
the radius is `δ / 2`. -/
noncomputable def mkTri {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (c α : E 2) {L ρ δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hρ : δ < ρ) (hc : closedBall c (ρ + 2 * δ) ⊆ φ.target) (hα : δ + L * (ρ + 2 * δ) < ‖α‖) : Tri M where
  φ := φ
  φ_mem := hφ
  c := c
  R := ρ - δ / 2
  δ := δ
  L := L
  α := ![α, α + !₂[-(α 1), α 0], α - !₂[-(α 1), α 0]]
  R_pos := by linarith
  δ_pos := hδ
  L_nonneg := hL
  ball_subset := (closedBall_subset_closedBall (by linarith)).trans hc
  large := by
    have h1 : δ + L * (ρ - δ / 2 + 2 * δ) < ‖α‖ := by
      refine lt_of_le_of_lt ?_ hα
      gcongr
      linarith
    have h2 : ∀ β : E 2, ‖β‖ ^ 2 = 2 * ‖α‖ ^ 2 → ‖α‖ ≤ ‖β‖ := fun β hβ => by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [hβ]
      linarith [sq_nonneg ‖α‖]
    intro r
    fin_cases r
    · exact h1
    · refine h1.trans_le (h2 _ ?_)
      rw [norm_sq_eq, norm_sq_eq]
      simp
      ring
    · refine h1.trans_le (h2 _ ?_)
      rw [norm_sq_eq, norm_sq_eq]
      simp
      ring
  indep := by
    intro x hx
    have h1 : ‖(0 : E 2)‖ + L * (ρ + 2 * δ) < ‖α‖ := by
      rw [norm_zero, zero_add]
      linarith
    have h2 := phaseC_dot_pos h1 hL
      (closedBall_subset_closedBall (show ρ - δ / 2 + 2 * δ ≤ ρ + 2 * δ by linarith) hx)
    rw [add_zero] at h2
    simp only [phaseC] at h2
    intro r s hrs
    fin_cases r <;> fin_cases s <;> try exact absurd rfl hrs
    all_goals
      simp [cross, phaseC]
      intro h3
      nlinarith

variable [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
/-- The circle of a given disk is a circle of a triple. -/
lemma exists_shell (d : CoordDisk M) : ∃ t : Tri M, t.φ = d.round ∧ t.c = d.center ∧
    d.radius ≤ t.R + t.δ := by
  have h1 : ‖(e 0 : E 2)‖ = 1 := by simp [e]
  obtain ⟨δ, hδ, hδρ, -, hsub, hlt⟩ := exists_margin (L := 0) (A := 1) (ε := 1) d.round.open_target
    d.radius_pos d.closedBall_subset (by simp) one_pos
  refine ⟨mkTri d.round_mem d.center (e 0) le_rfl hδ hδρ
    ((closedBall_subset_closedBall (by linarith)).trans hsub) (by rw [h1]; linarith), rfl, rfl, ?_⟩
  change d.radius ≤ d.radius - δ / 2 + δ
  linarith

/-- Circles without a common tangent vector are transverse in the sense of triples. -/
lemma reg_of_transverse {t t' : Tri M} {ρ ρ' : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ t.R + t.δ)
    (h1' : ρ' ≤ t'.R + t'.δ) (h : ∀ p ∈ t.circ ρ ∩ t'.circ ρ', ∀ v : E 2,
      inner ℝ (t.φ p - t.c) (vel t.φ p v) = 0 → inner ℝ (t'.φ p - t'.c) (vel t'.φ p v) = 0 → v = 0) :
    t.Reg ρ t' ρ' := by
  intro s hs h2
  have ht := Tri.cpt_target (t := t) (s := s) h0.le h1
  have hsrc := ((Tri.mem_circ h1').1 hs).1
  obtain ⟨v, hv⟩ : ∃ v : E 2, vel t.φ (t.pt ρ s) v = cvel ρ s :=
    (mdifferentiable_of_mem t.φ_mem).mfderiv_surjective (t.φ.map_target ht) (cvel ρ s)
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact cvel_ne_zero (s := s) h0
      (hv.symm.trans (map_zero (mfderiv (𝓡 2) (𝓡 2) t.φ (t.pt ρ s))))
  have h3 : t.φ (t.pt ρ s) = cpt t.c ρ s := t.φ.right_inv ht
  have h4 : inner ℝ (t.φ (t.pt ρ s) - t.c) (vel t.φ (t.pt ρ s) v) = 0 := by
    rw [hv, h3, inner_eq]
    simp [cpt, cvel]
    ring
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, vel t'.φ (t.pt ρ s) v = κ • deriv (t.crv t' ρ) s :=
    Tri.exists_tangent (t' := t') (v := v) h0 h1 hsrc h4
  refine hv0 (h _ ⟨Tri.pt_mem_circ h0.le, hs⟩ v h4 ?_)
  rw [hκ, inner_smul_right]
  exact mul_eq_zero_of_right _ h2

end Triples

end SurfaceEmbedding.GenericPosition
