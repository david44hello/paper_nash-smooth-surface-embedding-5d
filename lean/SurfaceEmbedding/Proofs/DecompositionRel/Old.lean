-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Generic
public import SurfaceEmbedding.Proofs.DecompositionRel.Centre

@[expose] public section

/-!
# The disks of a given list

A given coordinate disk is the disk of a triple with constant phases, so the results about the circles of
two triples apply to it. The first coordinate of a given disk has finitely many critical points on a circle
whose centre and radius are good for its gradient.
-/

namespace SurfaceEmbedding.DecompositionRel

open Set Topology Filter Metric Manifold MeasureTheory Decomposition
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- A coordinate disk is the largest disk of a triple. -/
lemma exists_oldTri (D : CoordDisk M) :
    ∃ t : Tri M, t.φ = D.round ∧ t.c = D.center ∧ t.R + t.δ = D.radius := by
  obtain ⟨η, hη, hsub⟩ := (isCompact_closedBall D.center D.radius).exists_cthickening_subset_open
    D.round.open_target D.closedBall_subset
  rw [cthickening_closedBall hη.le D.radius_pos.le] at hsub
  have hr := D.radius_pos
  set δ : ℝ := min η (D.radius / 2) with hδ
  have h0 : 0 < δ := lt_min hη (by positivity)
  have h1 : δ ≤ η := min_le_left _ _
  have h2 : δ ≤ D.radius / 2 := min_le_right _ _
  have hlarge : ∀ (x : E 2) (i : Fin 2), x i = δ + 1 → δ + 0 * (D.radius - δ + 2 * δ) < ‖x‖ := by
    intro x i hx
    have h3 := PiLp.norm_apply_le x i
    rw [hx, Real.norm_of_nonneg (by positivity)] at h3
    linarith
  refine ⟨{ φ := D.round
            φ_mem := D.round_mem
            c := D.center
            R := D.radius - δ
            δ := δ
            L := 0
            α := ![!₂[δ + 1, 0], !₂[0, δ + 1], !₂[δ + 1, δ + 1]]
            R_pos := by linarith
            δ_pos := h0
            L_nonneg := le_rfl
            ball_subset := (closedBall_subset_closedBall (by linarith)).trans hsub
            large := ?_
            indep := ?_ }, rfl, rfl, sub_add_cancel _ _⟩
  · intro r
    fin_cases r
    · exact hlarge _ 0 rfl
    · exact hlarge _ 1 rfl
    · exact hlarge _ 0 rfl
  · intro x _ r r' hr
    have h3 : δ + 1 ≠ 0 := by positivity
    fin_cases r <;> fin_cases r' <;> first | exact absurd rfl hr | simp [cross, phaseC, h3]

section Facts

variable {t : Tri M} {D : CoordDisk M}

lemma circle_eq (h1 : t.φ = D.round) (h2 : t.c = D.center) : D.circle = t.circ D.radius := by
  rw [CoordDisk.circle, Tri.circ, h1, h2]

lemma dρ_iff (h1 : t.φ = D.round) (h2 : t.c = D.center) (p : M) (v : E 2) : D.dρ p v = 0 ↔
    inner ℝ (t.φ p - t.c) (mfderiv (𝓡 2) (𝓡 2) t.φ p v : E 2) = 0 := by
  rw [dρ_eq, h1, h2]

end Facts

variable [IsManifold (𝓡 2) ∞ M]

/-- Transversality of two circles, read along the first one. -/
lemma reg_of_transverse {t t' : Tri M} {ρ ρ' : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ t.R + t.δ)
    (h1' : ρ' ≤ t'.R + t'.δ) (H : ∀ p ∈ t.circ ρ ∩ t'.circ ρ', ∀ v : E 2,
      inner ℝ (t.φ p - t.c) (mfderiv (𝓡 2) (𝓡 2) t.φ p v : E 2) = 0 →
      inner ℝ (t'.φ p - t'.c) (mfderiv (𝓡 2) (𝓡 2) t'.φ p v : E 2) = 0 → v = 0) :
    t.Reg ρ t' ρ' := by
  intro s hs hrad
  have ht := Tri.cpt_target (t := t) (s := s) h0.le h1
  have hsrc := ((Tri.mem_circ h1').1 hs).1
  have h2 : t.φ (t.pt ρ s) = cpt t.c ρ s := t.φ.right_inv ht
  obtain ⟨v, hv⟩ := (mdifferentiable_of_mem t.φ_mem).mfderiv_surjective (t.φ.map_target ht) (cvel ρ s)
  have hv' : (mfderiv (𝓡 2) (𝓡 2) t.φ (t.pt ρ s) v : E 2) = cvel ρ s := hv
  have h3 := contDiffAt_chart_change t'.φ_mem t.φ_mem ht hsrc
  have h4 : HasDerivAt (t.crv t' ρ) (fderiv ℝ (t'.φ ∘ t.φ.symm) (cpt t.c ρ s) (cvel ρ s)) s :=
    (h3.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hasDerivAt_cpt
  have h5 := Tri.mfderiv_change (p := t.pt ρ s) t.φ_mem t'.φ_mem (t.φ.map_target ht) hsrc v
  rw [Tri.radD, h4.deriv, ← h2, ← hv', ← h5] at hrad
  have h6 : v = 0 := H _ ⟨Tri.pt_mem_circ h0.le, hs⟩ v (by rw [hv', h2]; exact inner_cpt_cvel) hrad
  rw [h6] at hv'
  exact cvel_ne_zero (s := s) h0 (hv'.symm.trans (map_zero _))

/-- Two transverse circles of coordinate disks have finitely many common points. -/
lemma finite_crossings [T2Space M] (D D' : CoordDisk M)
    (H : ∀ p ∈ D.circle ∩ D'.circle, ∀ v : E 2, D.dρ p v = 0 → D'.dρ p v = 0 → v = 0) :
    (D.circle ∩ D'.circle).Finite := by
  obtain ⟨t, h1, h2, h3⟩ := exists_oldTri D
  obtain ⟨t', h1', h2', h3'⟩ := exists_oldTri D'
  rw [circle_eq h1 h2, circle_eq h1' h2'] at H ⊢
  refine Tri.Reg.finite D.radius_pos h3.ge h3'.ge (reg_of_transverse D.radius_pos h3.ge h3'.ge ?_)
  intro p hp v hv hv'
  exact H p hp v ((dρ_iff h1 h2 p v).2 hv) ((dρ_iff h1' h2' p v).2 hv')

section Gradient

/-- The first coordinate of a disk, read in a chart. -/
noncomputable def xf (D : CoordDisk M) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) : ℝ :=
  D.coord (φ.symm x) 0

/-- The part of the chart on which the coordinates of the disk are defined. -/
def dom (D : CoordDisk M) (φ : OpenPartialHomeomorph M (E 2)) : Set (E 2) :=
  φ.target ∩ φ.symm ⁻¹' D.coord.source

/-- The gradient of the first coordinate of a disk in a chart. -/
noncomputable def nf (D : CoordDisk M) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) : E 2 :=
  !₂[fderiv ℝ (xf D φ) x (e 0), fderiv ℝ (xf D φ) x (e 1)]

variable {D : CoordDisk M} {φ : OpenPartialHomeomorph M (E 2)}

omit [IsManifold (𝓡 2) ∞ M] in
lemma inner_nf (x v : E 2) : inner ℝ (nf D φ x) v = fderiv ℝ (xf D φ) x v := by
  rw [cov_apply (fderiv ℝ (xf D φ) x) v, inner_two, Fin.sum_univ_two]
  simp [nf]
  ring

omit [IsManifold (𝓡 2) ∞ M] in
lemma contDiffAt_xf (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ dom D φ) :
    ContDiffAt ℝ ∞ (xf D φ) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp x
    (contDiffAt_chart_change D.coord_mem hφ hx.1 hx.2)

omit [IsManifold (𝓡 2) ∞ M] in
lemma differentiableAt_nf (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ dom D φ) : DifferentiableAt ℝ (nf D φ) x := by
  have h1 : ∀ i, DifferentiableAt ℝ (fun y => fderiv ℝ (xf D φ) y (e i)) x := fun i =>
    ((((contDiffAt_xf hφ hx).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by simp))
  refine differentiableAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact h1 0
  · exact h1 1

/-- The differential of the first coordinate, by means of the gradient in a chart. -/
lemma dxL_read (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M} (hp : p ∈ φ.source)
    (hp' : p ∈ D.coord.source) (v : E 2) : (D.dxL p : E 2 →L[ℝ] ℝ) v =
      inner ℝ (nf D φ (φ p)) (mfderiv (𝓡 2) (𝓡 2) φ p v : E 2) := by
  have h1 := contDiffAt_chart_change D.coord_mem hφ (φ.map_source hp) (by rwa [φ.left_inv hp])
  have h2 : HasFDerivAt (xf D φ) ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      (fderiv ℝ (D.coord ∘ φ.symm) (φ p))) (φ p) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp (φ p)
      (h1.differentiableAt (by simp)).hasFDerivAt
  have h3 : ∀ w : E 2, inner ℝ (nf D φ (φ p)) w =
      (fderiv ℝ (D.coord ∘ φ.symm) (φ p) w : E 2) 0 := fun w => by
    rw [inner_nf, h2.fderiv]
    rfl
  exact (congrArg (fun w : E 2 => w 0) (Tri.mfderiv_change hφ D.coord_mem hp hp' v)).trans
    (h3 _).symm

lemma exists_dxL_ne {p : M} (hp : p ∈ D.coord.source) : ∃ v : E 2, (D.dxL p : E 2 →L[ℝ] ℝ) v ≠ 0 := by
  obtain ⟨v, hv⟩ := (mdifferentiable_of_mem D.coord_mem).mfderiv_surjective hp (e 0)
  have h1 : (D.dxL p : E 2 →L[ℝ] ℝ) v = (e 0 : E 2) 0 := congrArg (fun w : E 2 => w 0) hv
  exact ⟨v, by rw [h1]; simp [e]⟩

lemma nf_ne_zero (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ dom D φ) :
    nf D φ x ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := exists_dxL_ne (D := D) hx.2
  apply hv
  refine (dxL_read hφ (φ.map_target hx.1) hx.2 v).trans ?_
  rw [φ.right_inv hx.1, h]
  exact inner_zero_left _

omit [IsManifold (𝓡 2) ∞ M] in
/-- For almost every centre in a chart almost every radius is good for the first coordinate of a given
disk. -/
theorem ae_good_centre (D : CoordDisk M) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) :
    ∀ᵐ c : E 2, volume (badR (nf D φ) (dom D φ) c) = 0 :=
  ae_volume_badR fun _ hx => differentiableAt_nf hφ hx

/-- The first coordinate of a given disk has finitely many critical points on a good circle within the
closed disk. -/
theorem finite_critical_old [T2Space M] {t : Tri M} {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ t.R + t.δ)
    (hbad : ρ ^ 2 ∉ badR (nf D t.φ) (dom D t.φ) t.c) :
    {p ∈ t.circ ρ ∩ D.closedDisk | ∃ v : E 2, v ≠ 0 ∧
      inner ℝ (t.φ p - t.c) (mfderiv (𝓡 2) (𝓡 2) t.φ p v : E 2) = 0 ∧
        (D.dxL p : E 2 →L[ℝ] ℝ) v = 0}.Finite := by
  set g : ℝ → ℝ := fun s => inner ℝ (nf D t.φ (cpt t.c ρ s)) (cvel ρ s) with hg
  set K₀ : Set ℝ := Icc (-Real.pi) Real.pi ∩ t.pt ρ ⁻¹' D.closedDisk with hK₀
  have hK₀c : IsCompact K₀ := isCompact_Icc.inter_right
    (D.isCompact_closedDisk.isClosed.preimage (Tri.continuous_pt h0.le h1))
  have hdom : ∀ s ∈ K₀, cpt t.c ρ s ∈ dom D t.φ := fun s hs =>
    ⟨Tri.cpt_target h0.le h1, D.image_subset hs.2⟩
  have hcont : ContinuousOn g K₀ := fun s hs =>
    ((ContinuousAt.comp (g := nf D t.φ) (f := cpt t.c ρ) (x := s)
      (differentiableAt_nf t.φ_mem (hdom s hs)).continuousAt hasDerivAt_cpt.continuousAt).inner
        (hasDerivAt_cvel (c := t.c)).continuousAt).continuousWithinAt
  have hcl : IsClosed (K₀ ∩ g ⁻¹' {0}) :=
    hcont.preimage_isClosed_of_isClosed hK₀c.isClosed isClosed_singleton
  have hfin : (K₀ ∩ g ⁻¹' {0}).Finite := by
    refine finite_of_isolated (hK₀c.of_isClosed_subset hcl inter_subset_left) ?_
    rintro s ⟨hs, hs0⟩
    obtain ⟨k, hk, hd⟩ := exists_deriv_ne h0 hbad (hdom s hs)
      (differentiableAt_nf t.φ_mem (hdom s hs)) (nf_ne_zero t.φ_mem (hdom s hs)) hs0
    filter_upwards [hd.eventually_ne (c := 0) hk] with y hy hyZ using hy hyZ.2
  refine (hfin.image (t.pt ρ)).subset ?_
  rintro p ⟨⟨hp, hp'⟩, v, hv0, hv, hx⟩
  obtain ⟨s, hs, rfl⟩ := Tri.exists_pt hp
  have ht := Tri.cpt_target (t := t) (s := s) h0.le h1
  have h2 : t.φ (t.pt ρ s) = cpt t.c ρ s := t.φ.right_inv ht
  refine ⟨s, ⟨⟨hs, hp'⟩, ?_⟩, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : E 2, V = mfderiv (𝓡 2) (𝓡 2) t.φ (t.pt ρ s) v := ⟨_, rfl⟩
  have hx' : inner ℝ (nf D t.φ (t.φ (t.pt ρ s))) V = 0 := by
    rw [hV]
    exact (dxL_read (p := t.pt ρ s) t.φ_mem (t.φ.map_target ht) (D.image_subset hp') v).symm.trans hx
  have hv' : inner ℝ (t.φ (t.pt ρ s) - t.c) V = 0 := by
    rw [hV]
    exact hv
  have h3 : V ≠ 0 := by
    rw [hV]
    exact Tri.mfderiv_injective (v := v) t.φ_mem (t.φ.map_target ht) hv0
  rw [h2] at hx' hv'
  obtain ⟨κ, hκ⟩ := eq_smul_cvel h0 hv'
  rw [hκ, inner_smul_right] at hx'
  refine (mul_eq_zero.1 hx').resolve_left ?_
  rintro rfl
  exact h3 (hκ.trans (zero_smul ℝ _))

end Gradient

end SurfaceEmbedding.DecompositionRel
