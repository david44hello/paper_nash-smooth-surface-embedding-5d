-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Core

@[expose] public section

/-!
# Uniform bounds near the centre for a smooth family of maps

The derivative of `J δ` differs from the standard inclusion by at most `C |x|` on a fixed ball. The constant
depends on the map at `δ = 0` only, if `δ` is small.
-/

namespace SurfaceEmbedding.Compression

open Set Topology Filter Paper
open scoped ContDiff

/-- The inclusion of the plane as a continuous linear map. -/
noncomputable def inclL : E 2 →L[ℝ] E 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := incl
      map_add' := fun v w => by ext i; fin_cases i <;> simp [incl]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [incl] }

lemma inclL_apply (v : E 2) : inclL v = incl v := rfl

lemma inner_firstTwo (v : E 2) (w : E 4) : inner ℝ v (firstTwo w) = inner ℝ (inclL v) w := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_four, inclL_apply, incl, firstTwo]

lemma inner_inclL (v w : E 2) : inner ℝ (inclL v) (inclL w) = (inner ℝ v w : ℝ) := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_four, inclL_apply, incl]

lemma norm_inclL (v : E 2) : ‖inclL v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_inclL]

section Family

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {r δ₀ : ℝ} {J : ℝ → V → W}

lemma contDiffAt_uncurry
    (hJ : ContDiffOn ℝ ∞ (fun z : ℝ × V => J z.1 z.2) (Ioo (-δ₀) δ₀ ×ˢ Metric.ball 0 r))
    {z : ℝ × V} (hz : z ∈ Ioo (-δ₀) δ₀ ×ˢ Metric.ball (0 : V) r) :
    ContDiffAt ℝ ∞ (fun z : ℝ × V => J z.1 z.2) z :=
  hJ.contDiffAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds hz)

lemma contDiffAt_slice
    (hJ : ContDiffOn ℝ ∞ (fun z : ℝ × V => J z.1 z.2) (Ioo (-δ₀) δ₀ ×ˢ Metric.ball 0 r))
    {δ : ℝ} (hδ : δ ∈ Ioo (-δ₀) δ₀) {x : V} (hx : x ∈ Metric.ball (0 : V) r) :
    ContDiffAt ℝ ∞ (J δ) x :=
  (contDiffAt_uncurry hJ (z := (δ, x)) ⟨hδ, hx⟩).comp x
    (contDiffAt_const.prodMk contDiffAt_id)

/-- The derivative in the space direction depends smoothly on both variables. -/
lemma contDiffAt_fderiv_slice {z : ℝ × V} (h : ContDiffAt ℝ ∞ (fun z : ℝ × V => J z.1 z.2) z) :
    ContDiffAt ℝ ∞ (fun z : ℝ × V => fderiv ℝ (J z.1) z.2) z := by
  have h1 : ContDiffAt ℝ ∞ (Function.uncurry fun (w : ℝ × V) (y : V) => J w.1 y) (z, z.2) :=
    ContDiffAt.comp (z, z.2) (g := fun z : ℝ × V => J z.1 z.2)
      (f := fun q : (ℝ × V) × V => (q.1.1, q.2)) h (by fun_prop)
  exact h1.fderiv contDiffAt_snd (by simp)

/-- A continuous function of a parameter and a point of a compact set is uniformly close to its value at the
parameter `0`. -/
lemma eventually_norm_sub_lt {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] {S : Set X}
    (hS : IsCompact S) {D : ℝ × X → F} (hD : ∀ y ∈ S, ContinuousAt D (0, y)) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ y ∈ S, ‖D (δ, y) - D (0, y)‖ < 1 := by
  refine hS.eventually_forall_of_forall_eventually
    (P := fun δ y => ‖D (δ, y) - D (0, y)‖ < 1) fun y hy => ?_
  have h1 : ContinuousAt (fun z : ℝ × X => D ((0 : ℝ), z.2)) (0, y) :=
    ContinuousAt.comp (f := fun z : ℝ × X => ((0 : ℝ), z.2)) (g := D) (hD y hy) (by fun_prop)
  have h2 : ContinuousAt (fun z : ℝ × X => ‖D (z.1, z.2) - D (0, z.2)‖) (0, y) :=
    ((hD y hy).sub h1).norm
  exact h2.eventually_lt_const (by simp)

/-- For small parameters the derivatives of the family are close to those at the parameter `0`. -/
lemma eventually_fderiv_close [ProperSpace V] {r' : ℝ} (hr' : r' < r) (hδ₀ : 0 < δ₀)
    (hJ : ContDiffOn ℝ ∞ (fun z : ℝ × V => J z.1 z.2) (Ioo (-δ₀) δ₀ ×ˢ Metric.ball 0 r))
    {A : V →L[ℝ] W} (hc : ∀ δ ∈ Ioo (-δ₀) δ₀, fderiv ℝ (J δ) 0 = A) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ y ∈ Metric.closedBall (0 : V) r',
      ‖fderiv ℝ (J δ) y - fderiv ℝ (J 0) y‖ ≤ ‖y‖ := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ := ⟨by linarith, hδ₀⟩
  have hsub : Metric.closedBall (0 : V) r' ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball hr'
  have h1 := eventually_norm_sub_lt (isCompact_closedBall (0 : V) r')
    (D := fun z : ℝ × V => fderiv ℝ (fderiv ℝ (J z.1)) z.2) fun y hy =>
      (contDiffAt_fderiv_slice (J := fun δ y => fderiv ℝ (J δ) y)
        (contDiffAt_fderiv_slice (contDiffAt_uncurry hJ ⟨h0, hsub hy⟩))).continuousAt
  filter_upwards [h1, isOpen_Ioo.mem_nhds h0] with δ hδ hδ' y hy
  have hd : ∀ {t}, t ∈ Ioo (-δ₀) δ₀ → ∀ x ∈ Metric.closedBall (0 : V) r',
      DifferentiableAt ℝ (fderiv ℝ (J t)) x := fun ht x hx =>
    ((contDiffAt_slice hJ ht (hsub hx)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h5 := (convex_closedBall (0 : V) r').norm_image_sub_le_of_norm_fderiv_le
    (f := fun x => fderiv ℝ (J δ) x - fderiv ℝ (J 0) x) (C := 1)
    (fun x hx => (hd hδ' x hx).sub (hd h0 x hx))
    (fun x hx => by
      rw [fderiv_fun_sub (hd hδ' x hx) (hd h0 x hx)]
      exact (hδ x hx).le)
    (Metric.mem_closedBall_self ((norm_nonneg y).trans (mem_closedBall_zero_iff.mp hy))) hy
  simpa [hc δ hδ', hc 0 h0] using h5

end Family

section Bounds

variable {r : ℝ}

/-- A Lipschitz bound for the derivative at the centre. -/
lemma exists_fderiv_bound {r' : ℝ} {I : E 2 → E 4} (hr' : r' < r)
    (hI : ContDiffOn ℝ ∞ I (Metric.ball 0 r)) (hI1 : fderiv ℝ I 0 = inclL) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ Metric.closedBall (0 : E 2) r', ‖fderiv ℝ I y - inclL‖ ≤ C * ‖y‖ := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ I) (Metric.closedBall 0 r') :=
    (hI.fderiv_of_isOpen Metric.isOpen_ball (by simp)).mono (Metric.closedBall_subset_ball hr')
  obtain ⟨K, hK⟩ := h1.exists_lipschitzOnWith (by simp) (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  refine ⟨K, K.2, fun y hy => ?_⟩
  have h2 := hK.dist_le_mul y hy 0
    (Metric.mem_closedBall_self ((norm_nonneg y).trans (mem_closedBall_zero_iff.mp hy)))
  rwa [dist_eq_norm, dist_eq_norm, sub_zero, hI1] at h2

/-- The bound for the values follows from the bound for the derivatives. -/
lemma norm_sub_le {r' C : ℝ} {f : E 2 → E 4} (hC : 0 ≤ C)
    (hd : ∀ y ∈ Metric.closedBall (0 : E 2) r', DifferentiableAt ℝ f y) (h0 : f 0 = 0)
    (hb : ∀ y ∈ Metric.closedBall (0 : E 2) r', ‖fderiv ℝ f y - inclL‖ ≤ C * ‖y‖) {y : E 2}
    (hy : y ∈ Metric.closedBall (0 : E 2) r') : ‖f y - inclL y‖ ≤ C * ‖y‖ ^ 2 := by
  have hsub : Metric.closedBall (0 : E 2) ‖y‖ ⊆ Metric.closedBall 0 r' :=
    Metric.closedBall_subset_closedBall (mem_closedBall_zero_iff.mp hy)
  have h1 := (convex_closedBall (0 : E 2) ‖y‖).norm_image_sub_le_of_norm_fderiv_le' (f := f)
    (φ := inclL) (C := C * ‖y‖) (fun x hx => hd x (hsub hx))
    (fun x hx => (hb x (hsub hx)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hC))
    (Metric.mem_closedBall_self (norm_nonneg y)) (mem_closedBall_zero_iff.mpr le_rfl)
  rw [h0, sub_zero, sub_zero] at h1
  calc _ ≤ C * ‖y‖ * ‖y‖ := h1
    _ = C * ‖y‖ ^ 2 := by ring

end Bounds

end SurfaceEmbedding.Compression
