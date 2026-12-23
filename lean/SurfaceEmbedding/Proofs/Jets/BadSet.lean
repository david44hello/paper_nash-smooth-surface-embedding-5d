-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Jets.Normal

@[expose] public section

/-!
# Generic quadratic changes have a second fundamental form without zeros

The map `G + x₀ t₀ + x₁ t₁ + x₀² t₂ / 2 + x₁² t₃ / 2` has vanishing second derivatives `B₀₀ = B₁₁ = 0`
at some point only if `t` is in the image of a space of dimension 14 in a space of dimension 16.
-/

namespace SurfaceEmbedding.Jets

open Set Topology Filter Module
open scoped ContDiff ENNReal

/-- The coefficient functions `x₀, x₁, x₀² / 2, x₁² / 2`. -/
noncomputable def coef : Fin 4 → E 2 → ℝ :=
  ![fun x => x 0, fun x => x 1, fun x => x 0 ^ 2 / 2, fun x => x 1 ^ 2 / 2]

theorem contDiff_coef (k : Fin 4) : ContDiff ℝ ∞ (coef k) := by
  have a0 : ContDiff ℝ ∞ fun y : E 2 => y 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have a1 : ContDiff ℝ ∞ fun y : E 2 => y 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have b0 : ContDiff ℝ ∞ fun y : E 2 => y 0 ^ 2 / 2 := (a0.pow 2).div_const 2
  have b1 : ContDiff ℝ ∞ fun y : E 2 => y 1 ^ 2 / 2 := (a1.pow 2).div_const 2
  fin_cases k
  · exact a0
  · exact a1
  · exact b0
  · exact b1

/-- The source of the map that covers the bad parameters. -/
abbrev BadSrc := E 2 × (E 4 × E 4) × (ℝ × ℝ) × (ℝ × ℝ)

/-- The parameters for which `B₀₀` and `B₁₁` are given tangent vectors. -/
noncomputable def badMap (G : E 2 → E 4) (z : BadSrc) : Fin 4 → E 4 :=
  let A := z.2.2.1.1 • z.2.1.1 + z.2.2.1.2 • z.2.1.2 - pdv 0 (pdv 0 G) z.1
  let B := z.2.2.2.1 • z.2.1.1 + z.2.2.2.2 • z.2.1.2 - pdv 1 (pdv 1 G) z.1
  ![z.2.1.1 - pdv 0 G z.1 - z.1 0 • A, z.2.1.2 - pdv 1 G z.1 - z.1 1 • B, A, B]

theorem differentiableOn_badMap {G : E 2 → E 4} {T : Set (E 2)} (hT : IsOpen T)
    (hG : ContDiffOn ℝ ∞ G T) : DifferentiableOn ℝ (badMap G) {z | z.1 ∈ T} := by
  have hc : ∀ x ∈ T, ContDiffAt ℝ ∞ G x := fun x hx => hG.contDiffAt (hT.mem_nhds hx)
  have h1 : ∀ i, DifferentiableOn ℝ (fun z : BadSrc => pdv i G z.1) {z | z.1 ∈ T} := fun i z hz =>
    ((differentiableAt_pdv (hc z.1 hz) i).comp z differentiableAt_fst).differentiableWithinAt
  have h2 : ∀ i, DifferentiableOn ℝ (fun z : BadSrc => pdv i (pdv i G) z.1) {z | z.1 ∈ T} :=
    fun i z hz => ((differentiableAt_pdv (contDiffAt_pdv (hc z.1 hz) i) i).comp z
      differentiableAt_fst).differentiableWithinAt
  have x0 : ∀ i, Differentiable ℝ fun z : BadSrc => z.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp differentiable_fst
  have w0 : Differentiable ℝ fun z : BadSrc => z.2.1.1 := by fun_prop
  have w1 : Differentiable ℝ fun z : BadSrc => z.2.1.2 := by fun_prop
  have a1 : Differentiable ℝ fun z : BadSrc => z.2.2.1.1 • z.2.1.1 + z.2.2.1.2 • z.2.1.2 := by
    fun_prop
  have a2 : Differentiable ℝ fun z : BadSrc => z.2.2.2.1 • z.2.1.1 + z.2.2.2.2 • z.2.1.2 := by
    fun_prop
  have hA := a1.differentiableOn.sub (h2 0)
  have hB := a2.differentiableOn.sub (h2 1)
  rw [differentiableOn_pi]
  intro i
  fin_cases i
  · exact (w0.differentiableOn.sub (h1 0)).sub ((x0 0).differentiableOn.smul hA)
  · exact (w1.differentiableOn.sub (h1 1)).sub ((x0 1).differentiableOn.smul hB)
  · exact hA
  · exact hB

theorem dense_compl_bad {G : E 2 → E 4} {T : Set (E 2)} (hT : IsOpen T) (hG : ContDiffOn ℝ ∞ G T) :
    Dense (badMap G '' {z | z.1 ∈ T})ᶜ := by
  refine dense_compl_of_dimH_lt_finrank ?_
  refine ((differentiableOn_badMap hT hG).dimH_image_le.trans
    ((dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank BadSrc))).trans_lt ?_
  have h1 : finrank ℝ BadSrc = 14 := by simp [BadSrc]
  have h2 : finrank ℝ (Fin 4 → E 4) = 16 := by simp [finrank_pi_fintype]
  rw [h1, h2]
  norm_num

/-- A change with these coefficients near a point, whose second derivatives `∂₀∂₀` and `∂₁∂₁` are
tangent, has a bad parameter. -/
theorem mem_bad {G G' : E 2 → E 4} {T : Set (E 2)} {t : Fin 4 → E 4} {x : E 2} (hx : x ∈ T)
    (hG : ContDiffAt ℝ ∞ G x) (h : G' =ᶠ[𝓝 x] fun y => G y + ∑ k, coef k y • t k)
    (hinj : Function.Injective (fderiv ℝ G' x)) (h0 : sform G' x (e 0) (e 0) = 0)
    (h1 : sform G' x (e 1) (e 1) = 0) : t ∈ badMap G '' {z | z.1 ∈ T} := by
  have p0 : ∀ y : E 2, HasFDerivAt (fun y : E 2 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
    fun y => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have p1 : ∀ y : E 2, HasFDerivAt (fun y : E 2 => y 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y :=
    fun y => (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  -- the first derivatives near `x`
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G y := by
    have h2 : ContDiffAt ℝ 1 G x := hG.of_le (by simp)
    filter_upwards [h2.eventually (by simp)] with y hy using hy.differentiableAt (by simp)
  have q0 : ∀ y : E 2, fderiv ℝ (fun y => ∑ k, coef k y • t k) y (e 0) = t 0 + y 0 • t 2 := by
    intro y
    have h3 := (((((p0 y).smul_const (t 0)).add ((p1 y).smul_const (t 1))).add
      ((((p0 y).pow 2).mul_const (2⁻¹ : ℝ)).smul_const (t 2))).add
      ((((p1 y).pow 2).mul_const (2⁻¹ : ℝ)).smul_const (t 3))).fderiv
    have h4 : (fun y => ∑ k, coef k y • t k) = fun y : E 2 => y 0 • t 0 + y 1 • t 1 +
        (y 0 ^ 2 * 2⁻¹) • t 2 + (y 1 ^ 2 * 2⁻¹) • t 3 := by
      funext y
      simp [Fin.sum_univ_four, coef, div_eq_mul_inv]
    rw [h4]
    refine (congrArg (fun L => L (e 0)) h3).trans ?_
    simp [e]
  have q1 : ∀ y : E 2, fderiv ℝ (fun y => ∑ k, coef k y • t k) y (e 1) = t 1 + y 1 • t 3 := by
    intro y
    have h3 := (((((p0 y).smul_const (t 0)).add ((p1 y).smul_const (t 1))).add
      ((((p0 y).pow 2).mul_const (2⁻¹ : ℝ)).smul_const (t 2))).add
      ((((p1 y).pow 2).mul_const (2⁻¹ : ℝ)).smul_const (t 3))).fderiv
    have h4 : (fun y => ∑ k, coef k y • t k) = fun y : E 2 => y 0 • t 0 + y 1 • t 1 +
        (y 0 ^ 2 * 2⁻¹) • t 2 + (y 1 ^ 2 * 2⁻¹) • t 3 := by
      funext y
      simp [Fin.sum_univ_four, coef, div_eq_mul_inv]
    rw [h4]
    refine (congrArg (fun L => L (e 1)) h3).trans ?_
    simp [e]
  have hPs : ContDiff ℝ ∞ fun y : E 2 => ∑ k, coef k y • t k :=
    ContDiff.sum fun k _ => (contDiff_coef k).smul contDiff_const
  have hP : Differentiable ℝ fun y : E 2 => ∑ k, coef k y • t k := hPs.differentiable (by simp)
  have r0 : pdv 0 G' =ᶠ[𝓝 x] fun y => pdv 0 G y + (t 0 + y 0 • t 2) := by
    filter_upwards [h.eventuallyEq_nhds, hd] with y hy hy'
    rw [pdv, hy.fderiv_eq, fderiv_fun_add hy' (hP y), add_apply, q0]
    rfl
  have r1 : pdv 1 G' =ᶠ[𝓝 x] fun y => pdv 1 G y + (t 1 + y 1 • t 3) := by
    filter_upwards [h.eventuallyEq_nhds, hd] with y hy hy'
    rw [pdv, hy.fderiv_eq, fderiv_fun_add hy' (hP y), add_apply, q1]
    rfl
  have r00 : pdv 0 (pdv 0 G') x = pdv 0 (pdv 0 G) x + t 2 := by
    have h3 := ((differentiableAt_pdv hG 0).hasFDerivAt.add
      (((p0 x).smul_const (t 2)).const_add (t 0))).fderiv
    rw [pdv, r0.fderiv_eq]
    refine (congrArg (fun L => L (e 0)) h3).trans ?_
    simp [e, pdv]
  have r11 : pdv 1 (pdv 1 G') x = pdv 1 (pdv 1 G) x + t 3 := by
    have h3 := ((differentiableAt_pdv hG 1).hasFDerivAt.add
      (((p1 x).smul_const (t 3)).const_add (t 1))).fderiv
    rw [pdv, r1.fderiv_eq]
    refine (congrArg (fun L => L (e 1)) h3).trans ?_
    simp [e, pdv]
  -- a vector without normal part is a combination of the two tangent vectors
  have hG' : ContDiffAt ℝ ∞ G' x := (hG.add hPs.contDiffAt).congr_of_eventuallyEq h
  have key : ∀ i, sform G' x (e i) (e i) = 0 →
      ∃ a b : ℝ, pdv i (pdv i G') x = a • pdv 0 G' x + b • pdv 1 G' x := by
    intro i hi
    rw [sform, ← pdv_pdv hG', ← nproj_eq hinj, Submodule.starProjection_apply_eq_zero_iff,
      Submodule.orthogonal_orthogonal] at hi
    obtain ⟨v, hv⟩ := hi
    exact ⟨v 0, v 1, by rw [← hv]; exact fderiv_eq_pdv v⟩
  obtain ⟨a, b, hab⟩ := key 0 h0
  obtain ⟨a', b', hab'⟩ := key 1 h1
  have v0 := r0.eq_of_nhds
  have v1 := r1.eq_of_nhds
  have eA : a • pdv 0 G' x + b • pdv 1 G' x - pdv 0 (pdv 0 G) x = t 2 := by
    rw [← hab, r00, add_sub_cancel_left]
  have eB : a' • pdv 0 G' x + b' • pdv 1 G' x - pdv 1 (pdv 1 G) x = t 3 := by
    rw [← hab', r11, add_sub_cancel_left]
  refine ⟨(x, (pdv 0 G' x, pdv 1 G' x), (a, b), (a', b')), hx, ?_⟩
  funext k
  simp only [badMap, eA, eB]
  fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, v0]
    abel
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, v1]
    abel
  · rfl
  · rfl

end SurfaceEmbedding.Jets
