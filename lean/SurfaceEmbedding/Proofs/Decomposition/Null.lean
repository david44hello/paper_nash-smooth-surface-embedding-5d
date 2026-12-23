-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Curves

@[expose] public section

/-!
# Exceptional radii and linear parts

The squares of the radii for which a circle is not transverse to a given circle are critical values of
a function of one variable. The linear parts for which a phase has a degenerate critical point on a
given circle are critical values of a map of the plane. The linear parts for which two phases have
parallel differentials at a point form a line. All these sets have measure zero.
-/

namespace SurfaceEmbedding.Decomposition

open Set Topology Filter Metric Manifold MeasureTheory
open scoped ContDiff Manifold

section Plane

/-- A linear map with a nontrivial kernel has determinant zero. -/
lemma det_eq_zero_of_apply {A : E 2 →L[ℝ] E 2} {v : E 2} (hv : v ≠ 0) (h : A v = 0) : A.det = 0 := by
  by_contra h0
  have h1 : IsUnit A.toLinearMap := (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h0)
  have h2 := ((Module.End.isUnit_iff _).1 h1).1
  exact hv (h2 (h.trans (map_zero A).symm))

/-- An affine line in the plane has measure zero. -/
lemma volume_line {w : E 2} (hw : w ≠ 0) (k : ℝ) :
    volume {a : E 2 | k + inner ℝ w a = 0} = 0 := by
  rcases Set.eq_empty_or_nonempty {a : E 2 | k + inner ℝ w a = 0} with h | ⟨a₀, h₀⟩
  · rw [h, measure_empty]
  · have h1 : {a : E 2 | k + inner ℝ w a = 0} =
        (fun a => a + -a₀) ⁻¹' (LinearMap.ker (innerSL ℝ w).toLinearMap : Set (E 2)) := by
      ext a
      have h₀' : k + inner ℝ w a₀ = 0 := h₀
      simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_add_right, inner_neg_right]
      constructor <;> intro h <;> linarith
    rw [h1, measure_preimage_add_right]
    refine Measure.addHaar_submodule _ _ fun h => hw ?_
    have h2 : w ∈ LinearMap.ker (innerSL ℝ w).toLinearMap := h ▸ Submodule.mem_top
    have h3 : inner ℝ w w = 0 := h2
    exact inner_self_eq_zero.1 h3

end Plane

/-- A sequential choice: each member is chosen depending on the members that come before it. -/
lemma exists_seq_choice {ι X : Type*} [Inhabited X] (n : ι → ℕ) (P : ι → (ι → X) → X → Prop)
    (hP : ∀ i θ θ' x, (∀ j, n j < n i → θ j = θ' j) → P i θ x → P i θ' x)
    (hex : ∀ i θ, ∃ x, P i θ x) : ∃ θ : ι → X, ∀ i, P i θ (θ i) := by
  classical
  let F : ∀ i, (∀ j, n j < n i → X) → X := fun i f =>
    (hex i fun j => if h : n j < n i then f j h else default).choose
  let θ : ι → X := (measure n).wf.fix F
  refine ⟨θ, fun i => ?_⟩
  have h1 : θ i = F i fun j _ => θ j := (measure n).wf.fix_eq F i
  rw [h1]
  refine hP i _ θ _ (fun j hj => ?_)
    (hex i fun j => if h : n j < n i then θ j else default).choose_spec
  exact dite_eq_left hj

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

namespace Tri

variable (t t' : Tri M) (ρ : ℝ)

/-- Half the derivative of the squared radius function of `t'` along the circle of `t`. -/
noncomputable def radD (s : ℝ) : ℝ := inner ℝ (t.crv t' ρ s - t'.c) (deriv (t.crv t' ρ) s)

/-- The critical values of the squared radius function of `t'` on the circle of `t`. -/
noncomputable def critVals : Set ℝ :=
  (fun s => ‖t.crv t' ρ s - t'.c‖ ^ 2) '' {s | t.pt ρ s ∈ t'.φ.source ∧ t.radD t' ρ s = 0}

variable {t t' ρ}

lemma volume_critVals (h0 : 0 ≤ ρ) (h1 : ρ ≤ t.R + t.δ) : volume (t.critVals t' ρ) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0) ?_ ?_
  · rintro s ⟨hs, hs'⟩
    have h2 := ((contDiffAt_crv h0 h1 hs).differentiableAt (by simp)).hasDerivAt
    have h3 := (h2.sub_const t'.c).norm_sq
    rw [radD] at hs'
    rw [hs', mul_zero] at h3
    simpa using! h3.hasFDerivAt.hasFDerivWithinAt
  · intro s _
    simp [ContinuousLinearMap.det]

/-- The circles are transverse at their common points, read along the first circle. -/
def Reg (t : Tri M) (ρ : ℝ) (t' : Tri M) (ρ' : ℝ) : Prop :=
  ∀ s, t.pt ρ s ∈ t'.circ ρ' → t.radD t' ρ s ≠ 0

omit [IsManifold (𝓡 2) ∞ M] in
lemma reg_of_notMem {ρ' : ℝ} (h1' : ρ' ≤ t'.R + t'.δ) (h : ρ' ^ 2 ∉ t.critVals t' ρ) :
    t.Reg ρ t' ρ' := by
  intro s hs h2
  have h3 := (mem_circ h1').1 hs
  exact h ⟨s, ⟨h3.1, h2⟩, congrArg (· ^ 2) h3.2⟩

/-- A tangent vector of both circles at a common point is zero. -/
lemma Reg.eq_zero (h0 : 0 < ρ) (h1 : ρ ≤ t.R + t.δ) {ρ' : ℝ} (h1' : ρ' ≤ t'.R + t'.δ)
    (h : t.Reg ρ t' ρ') {p : M} (hp : p ∈ t.circ ρ) (hp' : p ∈ t'.circ ρ')
    {v : TangentSpace (𝓡 2) p}
    (hv : inner ℝ (t.φ p - t.c) (mfderiv (𝓡 2) (𝓡 2) t.φ p v : E 2) = 0)
    (hv' : inner ℝ (t'.φ p - t'.c) (mfderiv (𝓡 2) (𝓡 2) t'.φ p v : E 2) = 0) : v = 0 := by
  obtain ⟨s, -, rfl⟩ := exists_pt hp
  have hs := ((mem_circ h1').1 hp').1
  obtain ⟨κ, hκ⟩ := exists_tangent h0 h1 hs hv
  by_contra hne
  have h2 := mfderiv_injective t'.φ_mem hs hne
  rw [hκ] at h2 hv'
  rw [inner_smul_right] at hv'
  rcases mul_eq_zero.1 hv' with h3 | h3
  · rw [h3] at h2
    exact h2 (zero_smul ℝ _)
  · exact h s hp' h3

lemma Reg.finite [T2Space M] (h0 : 0 < ρ) (h1 : ρ ≤ t.R + t.δ) {ρ' : ℝ} (h1' : ρ' ≤ t'.R + t'.δ)
    (h : t.Reg ρ t' ρ') : (t.circ ρ ∩ t'.circ ρ').Finite := by
  set Z : Set ℝ := Icc (-Real.pi) Real.pi ∩ t.pt ρ ⁻¹' t'.circ ρ' with hZ
  have hc := continuous_pt h0.le h1
  have hZc : IsCompact Z :=
    isCompact_Icc.inter_right ((isCompact_circ h1').isClosed.preimage hc)
  have hfin : Z.Finite := by
    refine finite_of_isolated hZc fun s hs => ?_
    have hs' := ((mem_circ h1').1 hs.2).1
    have h2 := ((contDiffAt_crv h0.le h1 hs').differentiableAt (by simp)).hasDerivAt
    have h3 := (h2.sub_const t'.c).norm_sq
    have h4 := h3.eventually_ne (c := ρ' ^ 2) (mul_ne_zero two_ne_zero (h s hs.2))
    filter_upwards [h4] with y hy hyZ
    exact hy (congrArg (· ^ 2) ((mem_circ h1').1 hyZ.2).2)
  refine (hfin.image (t.pt ρ)).subset ?_
  rintro p ⟨hp, hp'⟩
  obtain ⟨s, hs, rfl⟩ := exists_pt hp
  exact ⟨s, ⟨hs, hp'⟩, rfl⟩

section Phases

variable (t t' ρ)

/-- The derivative along the circle of `t` of the phase of `t'` with linear part `β`. -/
noncomputable def phD (β : E 2) (s : ℝ) : ℝ :=
  ∑ b, phaseC β t'.L t'.c (t.crv t' ρ s) b * deriv (t.crv t' ρ) s b

/-- The linear parts for which the phase has a degenerate critical point on the circle. -/
def badLin (β : E 2) : Set (E 2) :=
  {a | ∃ s, t.pt ρ s ∈ t'.φ.source ∧ t.phD t' ρ (β + a) s = 0 ∧ deriv (t.phD t' ρ (β + a)) s = 0}

/-- The map whose critical values contain the degenerate linear parts. -/
noncomputable def linMap (β : E 2) (y : E 2) : E 2 :=
  !₂[-β 0 - t'.L * (t.crv t' ρ (y 0) 0 - t'.c 0) - y 1 * deriv (t.crv t' ρ) (y 0) 1,
    -β 1 - t'.L * (t.crv t' ρ (y 0) 1 - t'.c 1) + y 1 * deriv (t.crv t' ρ) (y 0) 0]

variable {t t' ρ}

lemma hasDerivAt_crv (h0 : 0 ≤ ρ) (h1 : ρ ≤ t.R + t.δ) {s : ℝ} (hs : t.pt ρ s ∈ t'.φ.source)
    (b : Fin 2) : HasDerivAt (fun s => t.crv t' ρ s b) (deriv (t.crv t' ρ) s b) s ∧
      HasDerivAt (fun s => deriv (t.crv t' ρ) s b) (deriv (deriv (t.crv t' ρ)) s b) s := by
  have h2 := contDiffAt_crv h0 h1 hs
  have h3 : ContDiffAt ℝ ∞ (deriv (t.crv t' ρ)) s := by
    have h4 := (h2.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
    simpa only [fderiv_apply_one_eq_deriv] using h4
  exact ⟨(EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt.comp_hasDerivAt s
      (h2.differentiableAt (by simp)).hasDerivAt,
    (EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt.comp_hasDerivAt s
      (h3.differentiableAt (by simp)).hasDerivAt⟩

lemma hasDerivAt_phD (h0 : 0 ≤ ρ) (h1 : ρ ≤ t.R + t.δ) {s : ℝ} (hs : t.pt ρ s ∈ t'.φ.source)
    (β : E 2) : HasDerivAt (t.phD t' ρ β) (∑ b, (t'.L * deriv (t.crv t' ρ) s b *
      deriv (t.crv t' ρ) s b + phaseC β t'.L t'.c (t.crv t' ρ s) b *
        deriv (deriv (t.crv t' ρ)) s b)) s := by
  refine HasDerivAt.fun_sum fun b _ => ?_
  have h2 := hasDerivAt_crv h0 h1 hs b
  exact (((h2.1.sub_const (t'.c b)).const_mul t'.L).const_add (β b)).mul h2.2

/-- The degenerate linear parts have measure zero. -/
theorem volume_badLin (h0 : 0 < ρ) (h1 : ρ ≤ t.R + t.δ) (β : E 2) :
    volume (t.badLin t' ρ β) = 0 := by
  set Z : Set (E 2) := {y | t.pt ρ (y 0) ∈ t'.φ.source ∧
    ∑ b, (t'.L * deriv (t.crv t' ρ) (y 0) b * deriv (t.crv t' ρ) (y 0) b +
      phaseC (β + t.linMap t' ρ β y) t'.L t'.c (t.crv t' ρ (y 0)) b *
        deriv (deriv (t.crv t' ρ)) (y 0) b) = 0} with hZ
  have hsub : t.badLin t' ρ β ⊆ t.linMap t' ρ β '' Z := by
    rintro a ⟨s, hs, h2, h3⟩
    set u := deriv (t.crv t' ρ) s with hu
    have hu0 : u ≠ 0 := deriv_crv_ne_zero h0 h1 hs
    have hu2 : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
      intro h
      have e0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      have e1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      exact hu0 (by ext i; fin_cases i <;> [exact e0; exact e1])
    set q : Cov := phaseC (β + a) t'.L t'.c (t.crv t' ρ s) with hq
    have h2' : q 0 * u 0 + q 1 * u 1 = 0 := by
      rw [← h2, phD, Fin.sum_univ_two]
    set τ : ℝ := (q 1 * u 0 - q 0 * u 1) / (u 0 ^ 2 + u 1 ^ 2) with hτ
    have hτ0 : q 0 = -(τ * u 1) := by
      rw [hτ]
      field_simp
      linear_combination u 0 * h2'
    have hτ1 : q 1 = τ * u 0 := by
      rw [hτ]
      field_simp
      linear_combination u 1 * h2'
    have ha : t.linMap t' ρ β !₂[s, τ] = a := by
      have k0 : q 0 = β 0 + a 0 + t'.L * (t.crv t' ρ s 0 - t'.c 0) := by simp [hq, phaseC]
      have k1 : q 1 = β 1 + a 1 + t'.L * (t.crv t' ρ s 1 - t'.c 1) := by simp [hq, phaseC]
      ext i
      fin_cases i
      · simp [linMap, ← hu]
        linear_combination k0 - hτ0
      · simp [linMap, ← hu]
        linear_combination k1 - hτ1
    refine ⟨!₂[s, τ], ⟨by simpa using hs, ?_⟩, ha⟩
    rw [ha]
    have h4 := (hasDerivAt_phD h0.le h1 hs (β + a)).deriv
    simpa [h3] using h4.symm
  refine measure_mono_null hsub ?_
  -- the derivative of the map
  have hD : ∀ y ∈ Z, HasFDerivAt (t.linMap t' ρ β) (fderiv ℝ (t.linMap t' ρ β) y) y ∧
      ∀ v : E 2, fderiv ℝ (t.linMap t' ρ β) y v =
        !₂[-(t'.L * deriv (t.crv t' ρ) (y 0) 0 + y 1 * deriv (deriv (t.crv t' ρ)) (y 0) 1) * v 0 -
            deriv (t.crv t' ρ) (y 0) 1 * v 1,
          (-(t'.L * deriv (t.crv t' ρ) (y 0) 1) + y 1 * deriv (deriv (t.crv t' ρ)) (y 0) 0) * v 0 +
            deriv (t.crv t' ρ) (y 0) 0 * v 1] := by
    rintro y ⟨hy, -⟩
    have p0 : HasFDerivAt (fun y : E 2 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have p1 : HasFDerivAt (fun y : E 2 => y 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have c0 := hasDerivAt_crv h0.le h1 hy 0
    have c1 := hasDerivAt_crv h0.le h1 hy 1
    have d0 := c0.1.comp_hasFDerivAt y p0
    have d1 := c1.1.comp_hasFDerivAt y p0
    have d0' := c0.2.comp_hasFDerivAt y p0
    have d1' := c1.2.comp_hasFDerivAt y p0
    have k0 := (((d0.sub_const (t'.c 0)).const_mul t'.L).const_sub (-β 0)).sub (p1.mul d1')
    have k1 := (((d1.sub_const (t'.c 1)).const_mul t'.L).const_sub (-β 1)).add (p1.mul d0')
    have hdiff : DifferentiableAt ℝ (t.linMap t' ρ β) y := by
      refine differentiableAt_euclidean.2 fun i => ?_
      fin_cases i
      · exact k0.differentiableAt.congr_of_eventuallyEq
          (Eventually.of_forall fun z => by simp [linMap])
      · exact k1.differentiableAt.congr_of_eventuallyEq
          (Eventually.of_forall fun z => by simp [linMap])
    refine ⟨hdiff.hasFDerivAt, fun v => ?_⟩
    have hp := fun i => (EuclideanSpace.proj (𝕜 := ℝ) (i : Fin 2)).hasFDerivAt.comp y
      hdiff.hasFDerivAt
    have e0 := congrArg (fun T => T v) ((hp 0).unique (k0.congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [linMap])))
    have e1 := congrArg (fun T => T v) ((hp 1).unique (k1.congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [linMap])))
    ext i
    fin_cases i
    · refine e0.trans ?_
      simp
      ring
    · refine e1.trans ?_
      simp
      ring
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun y hy => (hD y hy).1.hasFDerivWithinAt) fun y hy => ?_
  set u := deriv (t.crv t' ρ) (y 0) with hu
  set w := deriv (deriv (t.crv t' ρ)) (y 0) with hw
  have hu0 : u ≠ 0 := deriv_crv_ne_zero h0 h1 hy.1
  have hu2 : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
    intro h
    have e0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have e1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    exact hu0 (by ext i; fin_cases i <;> [exact e0; exact e1])
  have h2 : t'.L * (u 0 ^ 2 + u 1 ^ 2) + (-(y 1 * u 1) * w 0 + y 1 * u 0 * w 1) = 0 := by
    have h3 := hy.2
    simp [Fin.sum_univ_two, phaseC, linMap, ← hu, ← hw] at h3
    linear_combination h3
  refine det_eq_zero_of_apply (v := !₂[u 0 ^ 2 + u 1 ^ 2,
    t'.L * (u 0 * u 1 - u 1 * u 0) - y 1 * (u 0 * w 0 + u 1 * w 1)]) ?_ ?_
  · intro h
    exact hu2 (by simpa using congrArg (fun v : E 2 => v 0) h)
  · rw [(hD y hy).2]
    ext i
    fin_cases i
    · simp
      linear_combination -u 0 * h2
    · simp
      linear_combination -u 1 * h2

/-- For the other linear parts the phase has finitely many critical points on the part of the circle in
a compact subset of the chart. -/
lemma finite_critical [T2Space M] (h0 : 0 < ρ) (h1 : ρ ≤ t.R + t.δ) {β a : E 2}
    (ha : a ∉ t.badLin t' ρ β) {K : Set M} (hK : IsCompact K) (hK' : K ⊆ t'.φ.source) :
    (t.pt ρ '' {s | s ∈ Icc (-Real.pi) Real.pi ∧ t.pt ρ s ∈ K ∧ t.phD t' ρ (β + a) s = 0}).Finite := by
  refine Set.Finite.image _ ?_
  have hc := continuous_pt h0.le h1
  have hD : ∀ s, t.pt ρ s ∈ t'.φ.source → ContinuousAt (t.phD t' ρ (β + a)) s := fun s hs =>
    (hasDerivAt_phD h0.le h1 hs (β + a)).continuousAt
  set K₀ : Set ℝ := Icc (-Real.pi) Real.pi ∩ t.pt ρ ⁻¹' K with hK₀
  have hK₀c : IsCompact K₀ := isCompact_Icc.inter_right (hK.isClosed.preimage hc)
  have hZ : {s | s ∈ Icc (-Real.pi) Real.pi ∧ t.pt ρ s ∈ K ∧ t.phD t' ρ (β + a) s = 0} =
      K₀ ∩ t.phD t' ρ (β + a) ⁻¹' {0} := by
    ext s
    simp [hK₀, and_assoc]
  rw [hZ]
  have hcl : IsClosed (K₀ ∩ t.phD t' ρ (β + a) ⁻¹' {0}) :=
    ContinuousOn.preimage_isClosed_of_isClosed
      (fun s hs => (hD s (hK' hs.2)).continuousWithinAt) hK₀c.isClosed isClosed_singleton
  refine finite_of_isolated (hK₀c.of_isClosed_subset hcl inter_subset_left) ?_
  rintro s ⟨hs, hs0⟩
  have h2 := hasDerivAt_phD h0.le h1 (hK' hs.2) (β + a)
  have h3 : deriv (t.phD t' ρ (β + a)) s ≠ 0 := fun h => ha ⟨s, hK' hs.2, hs0, h⟩
  rw [h2.deriv] at h3
  filter_upwards [h2.eventually_ne (c := 0) h3] with y hy hyZ using hy hyZ.2

/-- The linear parts for which a phase is parallel to a given covector at a point form a null set. -/
lemma volume_parallel (β : E 2) {p : M} (hp : p ∈ t.φ.source) {ξ : Cov} (hξ : ξ ≠ 0) :
    volume {a : E 2 | cross ξ (t.cov (β + a) p) = 0} = 0 := by
  have hJ := det2_dB_ne t.φ_mem hp
  set J := dB t.φ p
  set w : E 2 := !₂[ξ 0 * J 0 1 - ξ 1 * J 0 0, ξ 0 * J 1 1 - ξ 1 * J 1 0] with hw
  have hw0 : w ≠ 0 := by
    intro h
    have k0 := congrArg (fun v : E 2 => v 0) h
    have k1 := congrArg (fun v : E 2 => v 1) h
    simp [hw] at k0 k1
    have e0 : det2 J * ξ 0 = 0 := by
      rw [det2]
      linear_combination J 0 0 * k1 - J 1 0 * k0
    have e1 : det2 J * ξ 1 = 0 := by
      rw [det2]
      linear_combination J 0 1 * k1 - J 1 1 * k0
    apply hξ
    ext i
    fin_cases i
    · exact (mul_eq_zero.1 e0).resolve_left hJ
    · exact (mul_eq_zero.1 e1).resolve_left hJ
  convert volume_line hw0 (cross ξ (t.cov β p)) using 2
  ext a
  have h1 : cross ξ (t.cov (β + a) p) = cross ξ (t.cov β p) + inner ℝ w a := by
    simp [cross, cov, pullC, phaseC, Fin.sum_univ_two, PiLp.inner_apply, hw, J]
    ring
  simp only [mem_ofPred_eq, h1]

end Phases

end Tri

end SurfaceEmbedding.Decomposition
