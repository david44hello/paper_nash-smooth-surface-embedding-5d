-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Null

@[expose] public section

/-!
# Centres of circles in general position to a function

Let `f` be a function without critical points on an open set of the plane. The restriction of `f` to the
circle with centre `c` and radius `ρ` has a degenerate critical point at `x` only if `(c, ρ²)` is the value
of the map `(x, s) ↦ (x - s ∇f(x), s² |∇f(x)|²)` at a point where its derivative is singular. By the lemma of
Sard in equal dimensions these pairs form a null set. So for almost every centre almost every radius is
good.
-/

namespace SurfaceEmbedding.DecompositionRel

open Set Topology Filter Metric Manifold MeasureTheory Decomposition
open scoped ContDiff Manifold

section Plane

/-- A linear map of a finite-dimensional space with a nontrivial kernel has determinant zero. -/
lemma det_eq_zero_of_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : V →L[ℝ] V} {v : V} (hv : v ≠ 0) (h : A v = 0) : A.det = 0 := by
  by_contra h0
  have h1 : IsUnit A.toLinearMap := (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h0)
  have h2 := ((Module.End.isUnit_iff _).1 h1).1
  exact hv (h2 (h.trans (map_zero A).symm))

lemma inner_two (v w : E 2) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- A vector orthogonal to two orthogonal nonzero vectors of the plane is zero. -/
lemma eq_zero_of_orthogonal {u v w : E 2} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : inner ℝ w v = 0)
    (h1 : inner ℝ u v = 0) (h2 : inner ℝ u w = 0) : u = 0 := by
  have hv2 : 0 < inner ℝ v v := real_inner_self_pos.2 hv
  have hw2 : 0 < inner ℝ w w := real_inner_self_pos.2 hw
  rw [inner_two] at *
  have hd : v 0 * w 1 - v 1 * w 0 ≠ 0 := by
    intro h
    have h3 : (v 0 * v 0 + v 1 * v 1) * (w 0 * w 0 + w 1 * w 1) = 0 := by
      linear_combination (v 0 * w 1 - v 1 * w 0) * h + (w 0 * v 0 + w 1 * v 1) * hvw
    exact (mul_pos hv2 hw2).ne' h3
  ext i
  fin_cases i
  · refine (mul_eq_zero.1 (?_ : (v 0 * w 1 - v 1 * w 0) * u 0 = 0)).resolve_left hd
    linear_combination w 1 * h1 - v 1 * h2
  · refine (mul_eq_zero.1 (?_ : (v 0 * w 1 - v 1 * w 0) * u 1 = 0)).resolve_left hd
    linear_combination v 0 * h2 - w 0 * h1

/-- In the plane, two vectors that are orthogonal to the same nonzero vector are parallel. -/
lemma exists_smul_of_orthogonal {n v w : E 2} (hn : n ≠ 0) (hv : v ≠ 0) (hnv : inner ℝ n v = 0)
    (hwv : inner ℝ w v = 0) : ∃ s : ℝ, w = s • n := by
  have hn2 : inner ℝ n n ≠ 0 := (real_inner_self_pos.2 hn).ne'
  refine ⟨inner ℝ w n / inner ℝ n n, sub_eq_zero.1 (eq_zero_of_orthogonal hv hn hnv ?_ ?_)⟩
  · rw [inner_sub_left, inner_smul_left, hwv, hnv]
    simp
  · rw [inner_sub_left, inner_smul_left]
    simp only [conj_trivial]
    rw [div_mul_cancel₀ _ hn2, sub_self]

end Plane

section Circle

variable {c : E 2} {ρ s : ℝ}

lemma hasDerivAt_cvel : HasDerivAt (cvel ρ) (-(cpt c ρ s - c)) s := by
  have h0 : ContDiff ℝ ∞ (cvel ρ) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [cvel] <;> fun_prop
  have h1 : HasDerivAt (cvel ρ) (deriv (cvel ρ) s) s :=
    ((h0.differentiable (by simp)) s).hasDerivAt
  have hp := fun i => ((EuclideanSpace.proj (𝕜 := ℝ) (i : Fin 2)).hasFDerivAt.comp_hasDerivAt s h1)
  have e0 := (hp 0).unique (((Real.hasDerivAt_sin s).const_mul ρ).neg.congr_of_eventuallyEq
    (Eventually.of_forall fun y => by simp [cvel]))
  have e1 := (hp 1).unique (((Real.hasDerivAt_cos s).const_mul ρ).congr_of_eventuallyEq
    (Eventually.of_forall fun y => by simp [cvel]))
  have h2 : deriv (cvel ρ) s = -(cpt c ρ s - c) := by
    ext i
    fin_cases i
    · refine e0.trans ?_
      simp [cpt]
    · refine e1.trans ?_
      simp [cpt]
  rwa [← h2]

lemma inner_cpt_cvel : inner ℝ (cpt c ρ s - c) (cvel ρ s) = 0 := by
  rw [inner_two]
  simp [cpt, cvel]
  ring

lemma inner_cvel_cvel : inner ℝ (cvel ρ s) (cvel ρ s) = ρ ^ 2 := by
  rw [inner_two]
  simp [cvel]
  linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq s

lemma inner_cpt_cpt : inner ℝ (cpt c ρ s - c) (cpt c ρ s - c) = ρ ^ 2 := by
  rw [inner_two]
  simp [cpt]
  linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq s

end Circle

/-- The map whose critical values contain the centres and squared radii of the degenerate circles. The
field `n` stands for the gradient. -/
noncomputable def ctrMap (n : E 2 → E 2) (z : E 2 × ℝ) : E 2 × ℝ :=
  (z.1 - z.2 • n z.1, z.2 ^ 2 * ‖n z.1‖ ^ 2)

variable {n : E 2 → E 2} {Ω : Set (E 2)}

lemma hasFDerivAt_ctrMap {z : E 2 × ℝ} (hn : DifferentiableAt ℝ n z.1) :
    HasFDerivAt (ctrMap n) (fderiv ℝ (ctrMap n) z) z ∧ ∀ (v : E 2) (τ : ℝ),
      fderiv ℝ (ctrMap n) z (v, τ) = (v - (z.2 • fderiv ℝ n z.1 v + τ • n z.1),
        z.2 ^ 2 * (2 * inner ℝ (n z.1) (fderiv ℝ n z.1 v)) + 2 * z.2 * τ * ‖n z.1‖ ^ 2) := by
  have h1 : HasFDerivAt (fun y : E 2 × ℝ => n y.1)
      ((fderiv ℝ n z.1).comp (ContinuousLinearMap.fst ℝ (E 2) ℝ)) z :=
    hn.hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : E 2 × ℝ => y.2) (ContinuousLinearMap.snd ℝ (E 2) ℝ) z :=
    hasFDerivAt_snd
  have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).sub (h2.smul h1)
  have h4 := (h2.pow 2).mul h1.norm_sq
  have h5 := h3.prodMk h4
  have h6 : HasFDerivAt (ctrMap n) _ z := h5
  refine ⟨h6.differentiableAt.hasFDerivAt, fun v τ => ?_⟩
  rw [h6.fderiv]
  refine Prod.ext ?_ ?_
  · simp
  · simp
    ring

/-- The pairs of a centre and a squared radius for which the circle may have a degenerate critical
point. -/
def badPairs (n : E 2 → E 2) (Ω : Set (E 2)) : Set (E 2 × ℝ) :=
  ctrMap n '' {z | z.1 ∈ Ω ∧ (fderiv ℝ (ctrMap n) z).det = 0}

/-- The squares of the bad radii for a centre. -/
def badR (n : E 2 → E 2) (Ω : Set (E 2)) (c : E 2) : Set ℝ := Prod.mk c ⁻¹' badPairs n Ω

lemma volume_badPairs (hn : ∀ x ∈ Ω, DifferentiableAt ℝ n x) :
    ((volume : Measure (E 2)).prod (volume : Measure ℝ)) (badPairs n Ω) = 0 :=
  addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
    (fun _ hz => (hasFDerivAt_ctrMap (hn _ hz.1)).1.hasFDerivWithinAt) fun _ hz => hz.2

/-- For almost every centre almost every radius is good. -/
theorem ae_volume_badR (hn : ∀ x ∈ Ω, DifferentiableAt ℝ n x) :
    ∀ᵐ c : E 2, volume (badR n Ω c) = 0 :=
  Measure.measure_ae_null_of_prod_null (volume_badPairs hn)

/-- For a good radius the critical points on the circle are not degenerate. -/
theorem exists_deriv_ne {c : E 2} {ρ s : ℝ} (hρ : 0 < ρ) (hbad : ρ ^ 2 ∉ badR n Ω c)
    (hs : cpt c ρ s ∈ Ω) (hd : DifferentiableAt ℝ n (cpt c ρ s)) (hn0 : n (cpt c ρ s) ≠ 0)
    (h0 : inner ℝ (n (cpt c ρ s)) (cvel ρ s) = 0) :
    ∃ k ≠ 0, HasDerivAt (fun y => inner ℝ (n (cpt c ρ y)) (cvel ρ y)) k s := by
  set x := cpt c ρ s with hx
  set v := cvel ρ s with hv
  have hvne : v ≠ 0 := cvel_ne_zero hρ
  have h1 : HasDerivAt (fun y => n (cpt c ρ y)) (fderiv ℝ n x v) s :=
    hd.hasFDerivAt.comp_hasDerivAt s hasDerivAt_cpt
  have h2 := h1.inner ℝ (hasDerivAt_cvel (c := c) (ρ := ρ) (s := s))
  refine ⟨_, fun hk => hbad ?_, h2⟩
  rw [← hx, ← hv, inner_neg_right] at hk
  obtain ⟨τ, hτ⟩ := exists_smul_of_orthogonal hn0 hvne h0 (inner_cpt_cvel (c := c) (ρ := ρ) (s := s))
  rw [← hx] at hτ
  have hxx : inner ℝ (x - c) (x - c) = ρ ^ 2 := inner_cpt_cpt
  have hvv : inner ℝ v v = ρ ^ 2 := inner_cvel_cvel
  have hnn : inner ℝ (n x) (n x) ≠ 0 := (real_inner_self_pos.2 hn0).ne'
  have hval : ctrMap n (x, τ) = (c, ρ ^ 2) := by
    refine Prod.ext ?_ ?_
    · change x - τ • n x = c
      rw [← hτ]
      abel
    · change τ ^ 2 * ‖n x‖ ^ 2 = ρ ^ 2
      rw [← hxx, hτ, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      ring
  refine ⟨(x, τ), ⟨hs, ?_⟩, hval⟩
  set w := fderiv ℝ n x v with hw
  refine det_eq_zero_of_apply (v := (v, -(τ * inner ℝ w (n x)) / inner ℝ (n x) (n x)))
    (fun h => hvne (congrArg Prod.fst h)) ?_
  rw [(hasFDerivAt_ctrMap (z := (x, τ)) hd).2]
  refine Prod.ext ?_ ?_
  · refine eq_zero_of_orthogonal hvne hn0 h0 ?_ ?_
    · have h3 : inner ℝ w v = inner ℝ (n x) (x - c) := by linarith
      have h4 : τ * inner ℝ (n x) (x - c) = ρ ^ 2 := by
        rw [← hxx]
        conv_rhs => rw [hτ]
        rw [hτ, inner_smul_left]
        simp
      simp only [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial]
      rw [h0, ← hw, h3, hvv, h4]
      ring
    · simp only [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial]
      rw [real_inner_comm, h0, ← hw, div_mul_cancel₀ _ hnn]
      ring
  · change τ ^ 2 * (2 * inner ℝ (n x) w) +
      2 * τ * (-(τ * inner ℝ w (n x)) / inner ℝ (n x) (n x)) * ‖n x‖ ^ 2 = 0
    rw [← real_inner_self_eq_norm_sq, mul_assoc (2 * τ), div_mul_cancel₀ _ hnn,
      real_inner_comm w (n x)]
    ring

end SurfaceEmbedding.DecompositionRel
