-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Disk

@[expose] public section

/-!
# Circles read in the chart of a second disk

The circle of radius `ρ` of a triple `t`, read in the chart of a triple `t'`, is a smooth curve with
nonzero velocity. The restrictions of the squared radius and of the phases of `t'` to the circle are
functions of one variable.
-/

namespace SurfaceEmbedding.Decomposition

open Set Topology Filter Metric Manifold
open scoped ContDiff Manifold

section Circle

/-- The point with angle `s` on the circle with centre `c` and radius `ρ`. -/
noncomputable def cpt (c : E 2) (ρ s : ℝ) : E 2 := !₂[c 0 + ρ * Real.cos s, c 1 + ρ * Real.sin s]

/-- The velocity of the circle. -/
noncomputable def cvel (ρ s : ℝ) : E 2 := !₂[-(ρ * Real.sin s), ρ * Real.cos s]

variable {c : E 2} {ρ s : ℝ}

lemma contDiff_cpt : ContDiff ℝ ∞ (cpt c ρ) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [cpt] <;> fun_prop

lemma hasDerivAt_cpt : HasDerivAt (cpt c ρ) (cvel ρ s) s := by
  have h1 : HasDerivAt (cpt c ρ) (deriv (cpt c ρ) s) s :=
    ((contDiff_cpt.differentiable (by simp)) s).hasDerivAt
  have hp := fun i => ((EuclideanSpace.proj (𝕜 := ℝ) (i : Fin 2)).hasFDerivAt.comp_hasDerivAt s h1)
  have k0 := ((Real.hasDerivAt_cos s).const_mul ρ).const_add (c 0)
  have k1 := ((Real.hasDerivAt_sin s).const_mul ρ).const_add (c 1)
  have e0 := (hp 0).unique (k0.congr_of_eventuallyEq
    (Eventually.of_forall fun y => by simp [cpt]))
  have e1 := (hp 1).unique (k1.congr_of_eventuallyEq
    (Eventually.of_forall fun y => by simp [cpt]))
  have h2 : deriv (cpt c ρ) s = cvel ρ s := by
    ext i
    fin_cases i
    · refine e0.trans ?_
      simp [cvel]
    · refine e1.trans ?_
      simp [cvel]
  rwa [← h2]

lemma cpt_mem (hρ : 0 ≤ ρ) : cpt c ρ s ∈ sphere c ρ := by
  rw [mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hρ, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simp [cpt]
  linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq s

lemma exists_cpt {x : E 2} (hx : x ∈ sphere c ρ) :
    ∃ s ∈ Icc (-Real.pi) Real.pi, x = cpt c ρ s := by
  set z : ℂ := ⟨x 0 - c 0, x 1 - c 1⟩ with hz
  have h1 : ‖z‖ = ρ := by
    have h2 : ‖x - c‖ = ρ := by rwa [mem_sphere, dist_eq_norm] at hx
    rw [← h2, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Complex.sq_norm, Complex.normSq_apply, Fin.sum_univ_two]
    simp [hz]
    ring
  refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
  have h3 := Complex.norm_mul_cos_arg z
  have h4 := Complex.norm_mul_sin_arg z
  rw [h1] at h3 h4
  have k0 : x 0 = c 0 + ρ * Real.cos z.arg := by
    rw [h3]
    simp [hz]
  have k1 : x 1 = c 1 + ρ * Real.sin z.arg := by
    rw [h4]
    simp [hz]
  ext i
  fin_cases i
  · exact k0
  · exact k1

lemma cvel_ne_zero (hρ : 0 < ρ) : cvel ρ s ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : E 2 => v 0) h
  have h1 := congrArg (fun v : E 2 => v 1) h
  simp [cvel, hρ.ne'] at h0 h1
  have := Real.cos_sq_add_sin_sq s
  rw [h0, h1] at this
  norm_num at this

/-- A vector orthogonal to the radius is a multiple of the velocity. -/
lemma eq_smul_cvel (hρ : 0 < ρ) {v : E 2} (hv : inner ℝ (cpt c ρ s - c) v = 0) :
    ∃ κ : ℝ, v = κ • cvel ρ s := by
  have h1 : Real.cos s * v 0 + Real.sin s * v 1 = 0 := by
    have h2 : ρ * (Real.cos s * v 0 + Real.sin s * v 1) = 0 := by
      rw [← hv]
      simp [cpt, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    exact (mul_eq_zero.1 h2).resolve_left hρ.ne'
  have h3 := Real.cos_sq_add_sin_sq s
  refine ⟨(Real.cos s * v 1 - Real.sin s * v 0) / ρ, ?_⟩
  ext i
  fin_cases i
  · simp [cvel]
    field_simp
    linear_combination (-v 0) * h3 + Real.cos s * h1
  · simp [cvel]
    field_simp
    linear_combination (-v 1) * h3 + Real.sin s * h1

end Circle

section Isolated

/-- A compact set of numbers whose points are isolated is finite. -/
lemma finite_of_isolated {Z : Set ℝ} (hZ : IsCompact Z)
    (h : ∀ s ∈ Z, ∀ᶠ y in 𝓝[≠] s, y ∉ Z) : Z.Finite := by
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hZ subset_rfl
  exact (accPt_iff_frequently_nhdsNE.1 hacc) ((h x hx).mono fun y hy => hy)

end Isolated

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

namespace Tri

variable (t t' : Tri M) (ρ : ℝ)

/-- The circle of radius `ρ` in the chart of a triple. -/
def circ : Set M := t.φ.symm '' sphere t.c ρ

/-- The point of the circle with angle `s`. -/
noncomputable def pt (s : ℝ) : M := t.φ.symm (cpt t.c ρ s)

/-- The circle of `t` in the chart of `t'`. -/
noncomputable def crv (s : ℝ) : E 2 := t'.φ (t.pt ρ s)

variable {t t' ρ} {s : ℝ}

lemma cpt_target (h0 : 0 ≤ ρ) (h1 : ρ ≤ t.R + t.δ) : cpt t.c ρ s ∈ t.φ.target :=
  t.closedBall_subset_target ((sphere_subset_closedBall.trans (closedBall_subset_closedBall h1))
    (cpt_mem h0))

lemma pt_mem_circ (h0 : 0 ≤ ρ) : t.pt ρ s ∈ t.circ ρ := ⟨_, cpt_mem h0, rfl⟩

lemma exists_pt {p : M} (hp : p ∈ t.circ ρ) :
    ∃ s ∈ Icc (-Real.pi) Real.pi, p = t.pt ρ s := by
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨s, hs, rfl⟩ := exists_cpt hx
  exact ⟨s, hs, rfl⟩

lemma continuous_pt (h0 : 0 ≤ ρ) (h1 : ρ ≤ t.R + t.δ) : Continuous (t.pt ρ) :=
  continuous_iff_continuousAt.2 fun _ =>
    ContinuousAt.comp (g := t.φ.symm) (f := cpt t.c ρ) (t.φ.continuousAt_symm (cpt_target h0 h1))
      contDiff_cpt.continuous.continuousAt

lemma mem_circ {p : M} (h1 : ρ ≤ t.R + t.δ) :
    p ∈ t.circ ρ ↔ p ∈ t.φ.source ∧ ‖t.φ p - t.c‖ = ρ := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h2 : x ∈ t.φ.target := t.closedBall_subset_target
      ((sphere_subset_closedBall.trans (closedBall_subset_closedBall h1)) hx)
    refine ⟨t.φ.map_target h2, ?_⟩
    rw [t.φ.right_inv h2, ← dist_eq_norm]
    exact hx
  · rintro ⟨h2, h3⟩
    exact ⟨t.φ p, by rwa [mem_sphere, dist_eq_norm], t.φ.left_inv h2⟩

lemma isCompact_circ (h1 : ρ ≤ t.R + t.δ) : IsCompact (t.circ ρ) :=
  (isCompact_sphere _ _).image_of_continuousOn (t.φ.continuousOn_symm.mono
    ((sphere_subset_closedBall.trans (closedBall_subset_closedBall h1)).trans
      t.closedBall_subset_target))

variable [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
lemma contDiffAt_crv (h0 : 0 ≤ ρ) (h1 : ρ ≤ t.R + t.δ) (hs : t.pt ρ s ∈ t'.φ.source) :
    ContDiffAt ℝ ∞ (t.crv t' ρ) s :=
  ContDiffAt.comp (g := t'.φ ∘ t.φ.symm) (f := cpt t.c ρ) s
    (contDiffAt_chart_change t'.φ_mem t.φ_mem (cpt_target h0 h1) hs) contDiff_cpt.contDiffAt

/-- The derivatives of two charts at a point. -/
lemma mfderiv_change {φ ψ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    {p : M} (hp : p ∈ φ.source) (hp' : p ∈ ψ.source) (v : TangentSpace (𝓡 2) p) :
    (mfderiv (𝓡 2) (𝓡 2) ψ p v : E 2) =
      fderiv ℝ (ψ ∘ φ.symm) (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p v) := by
  have h1 : ψ =ᶠ[𝓝 p] (ψ ∘ φ.symm) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hp] with q hq
    exact (congrArg ψ (φ.left_inv hq)).symm
  have h2 := contDiffAt_chart_change hψ hφ (φ.map_source hp) (by rwa [φ.left_inv hp])
  have h3 := mfderiv_comp p (h2.differentiableAt (by simp)).mdifferentiableAt
    ((mdifferentiable_of_mem hφ).mdifferentiableAt hp)
  have h4 := congrArg (fun L => L v) (h1.mfderiv_eq.trans h3)
  rw [mfderiv_eq_fderiv] at h4
  exact h4

lemma mfderiv_injective {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M} (hp : p ∈ φ.source)
    {v : TangentSpace (𝓡 2) p} (hv : v ≠ 0) : (mfderiv (𝓡 2) (𝓡 2) φ p v : E 2) ≠ 0 := fun h =>
  hv ((mdifferentiable_of_mem hφ).mfderiv_injective hp (h.trans (map_zero _).symm))

/-- A vector tangent to the circle of `t` is a multiple of the velocity, read in the chart of `t'`. -/
lemma exists_tangent (h0 : 0 < ρ) (h1 : ρ ≤ t.R + t.δ) (hs : t.pt ρ s ∈ t'.φ.source)
    {v : TangentSpace (𝓡 2) (t.pt ρ s)}
    (hv : inner ℝ (t.φ (t.pt ρ s) - t.c) (mfderiv (𝓡 2) (𝓡 2) t.φ (t.pt ρ s) v : E 2) = 0) :
    ∃ κ : ℝ, (mfderiv (𝓡 2) (𝓡 2) t'.φ (t.pt ρ s) v : E 2) = κ • deriv (t.crv t' ρ) s := by
  have ht := cpt_target (t := t) (s := s) h0.le h1
  have h2 : t.φ (t.pt ρ s) = cpt t.c ρ s := t.φ.right_inv ht
  rw [h2] at hv
  obtain ⟨κ, hκ⟩ := eq_smul_cvel h0 hv
  refine ⟨κ, ?_⟩
  have h3 := contDiffAt_chart_change t'.φ_mem t.φ_mem ht hs
  have h4 : HasDerivAt (t.crv t' ρ) (fderiv ℝ (t'.φ ∘ t.φ.symm) (cpt t.c ρ s) (cvel ρ s)) s :=
    (h3.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hasDerivAt_cpt
  have h5 := mfderiv_change (p := t.pt ρ s) t.φ_mem t'.φ_mem (t.φ.map_target ht) hs v
  refine h5.trans ?_
  rw [h4.deriv, h2, hκ, map_smul]

/-- The velocity of the circle is not zero. -/
lemma deriv_crv_ne_zero (h0 : 0 < ρ) (h1 : ρ ≤ t.R + t.δ) (hs : t.pt ρ s ∈ t'.φ.source) :
    deriv (t.crv t' ρ) s ≠ 0 := by
  have ht := cpt_target (t := t) (s := s) h0.le h1
  have h2 : t.φ (t.pt ρ s) = cpt t.c ρ s := t.φ.right_inv ht
  obtain ⟨v, hv⟩ := (mdifferentiable_of_mem t.φ_mem).mfderiv_surjective (t.φ.map_target ht) (cvel ρ s)
  have hv' : (mfderiv (𝓡 2) (𝓡 2) t.φ (t.pt ρ s) v : E 2) = cvel ρ s := hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact cvel_ne_zero (s := s) h0 (hv'.symm.trans (map_zero _))
  have h3 := contDiffAt_chart_change t'.φ_mem t.φ_mem ht hs
  have h4 : HasDerivAt (t.crv t' ρ) (fderiv ℝ (t'.φ ∘ t.φ.symm) (cpt t.c ρ s) (cvel ρ s)) s :=
    (h3.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hasDerivAt_cpt
  have h5 := mfderiv_change (p := t.pt ρ s) t.φ_mem t'.φ_mem (t.φ.map_target ht) hs v
  rw [h4.deriv, ← h2, ← hv']
  exact fun h => mfderiv_injective t'.φ_mem hs hv0 (h5.trans h)

end Tri

end SurfaceEmbedding.Decomposition
