-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LinearPatch.Frame
public import SurfaceEmbedding.Proofs.LinearPatch.Cutoff
public import SurfaceEmbedding.Proofs.LinearPatch.Estimate
public import SurfaceEmbedding.Proofs.LinearPatch.Glue

@[expose] public section

/-!
# A map that is a contracted linear isometry near a centre

A strictly short map is changed near a point, so that it is `x ↦ y + A (x / 2, 0)` in normal coordinates,
with a rotation `A`. The rotation comes from the polar decomposition of the derivative at the centre, and
the cutoff is of logarithmic type.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

namespace LinearPatch

/-- A strictly short linear map has norm below one. -/
lemma exists_norm_bound {B : E 2 →L[ℝ] E 4} (h : ∀ v, v ≠ 0 → ‖B v‖ ^ 2 < ‖v‖ ^ 2) :
    ∃ b : ℝ, 1 / 2 ≤ b ∧ b < 1 ∧ ∀ v, ‖B v‖ ≤ b * ‖v‖ := by
  let Q : E 2 →L[ℝ] E 2 →L[ℝ] ℝ := pullInner (ContinuousLinearMap.id ℝ (E 2)) - pullInner B
  have hQ : ∀ v, Q v v = ‖v‖ ^ 2 - ‖B v‖ ^ 2 := fun v => by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    rfl
  obtain ⟨m, hm, hmv⟩ := exists_pos_mul_le (B := Q) fun v hv => by
    rw [hQ]
    exact sub_pos.2 (h v hv)
  refine ⟨max (1 / 2) √(1 - m), le_max_left _ _, max_lt (by norm_num) ?_, fun v => ?_⟩
  · rw [Real.sqrt_lt' one_pos]
    linarith
  · have h1 := hmv v
    rw [hQ] at h1
    calc ‖B v‖ ≤ √((1 - m) * ‖v‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
      _ = √(1 - m) * ‖v‖ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg v)]
      _ ≤ max (1 / 2) √(1 - m) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)

/-- On a small ball the derivative of `f` and the form `T` are close to their values at the centre. -/
lemma exists_radius {f : E 2 → E 4} {T : E 2 → E 2 →L[ℝ] E 2 →L[ℝ] ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (hT : ContDiffAt ℝ ∞ T 0) (hT0 : ∀ v, T 0 v v = ‖v‖ ^ 2) {κ ν R : ℝ} (hκ : 0 < κ) (hν : ν < 1)
    (hR : 0 < R) : ∃ ρ, 0 < ρ ∧ ρ ≤ R ∧ ∀ x ∈ Metric.ball (0 : E 2) ρ,
      ‖fderiv ℝ f x - fderiv ℝ f 0‖ ≤ κ ∧ ∀ v, ν * ‖v‖ ^ 2 ≤ T x v v := by
  have h2 := (eventually_norm_sub_lt (contDiffAt_fderiv hf) hκ).and
    (eventually_norm_sub_lt hT (sub_pos.2 hν))
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨min ρ R, lt_min hρ hR, min_le_right _ _, fun x hx => ?_⟩
  obtain ⟨h4, h5⟩ := h3 x (Metric.ball_subset_ball (min_le_left _ _) hx)
  refine ⟨h4.le, fun v => ?_⟩
  have h6 := (T x - T 0).le_opNorm₂ v v
  have h7 : ‖T x - T 0‖ * ‖v‖ * ‖v‖ ≤ (1 - ν) * ‖v‖ * ‖v‖ := by gcongr
  have h8 : (T x - T 0) v v = T x v v - ‖v‖ ^ 2 := by rw [← hT0]; rfl
  rw [h8, Real.norm_eq_abs] at h6
  have h9 := (abs_le.1 h6).1
  nlinarith

/-- A map with derivative of norm at most two moves by at most twice the distance. -/
lemma norm_sub_zero_le {f : E 2 → E 4} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ x ∈ Metric.ball (0 : E 2) ρ, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ Metric.ball (0 : E 2) ρ, ‖fderiv ℝ f x‖ ≤ 2) {x : E 2}
    (hx : x ∈ Metric.ball (0 : E 2) ρ) : ‖f x - f 0‖ ≤ 2 * ‖x‖ := by
  have h := (convex_ball (0 : E 2) ρ).norm_image_sub_le_of_norm_fderiv_le hf hb
    (Metric.mem_ball_self hρ) hx
  rwa [sub_zero] at h

/-- At the centre of normal coordinates the metric is the standard one. -/
lemma tenForm_center {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold (𝓡 2) ∞ M] {g : Met M} {φ : OpenPartialHomeomorph M (E 2)} {p : M} {R : ℝ}
    (h : IsNormalChart g φ p R) (v : E 2) :
    tenForm (fun p => g.inner p : Ten M) φ 0 v v = ‖v‖ ^ 2 := by
  rw [tenForm_eq_sum, ← metMat_eq_tenMat, h.mat.center, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one,
    Matrix.one_apply_ne one_ne_zero, Real.norm_eq_abs, sq_abs]
  ring

end LinearPatch

open LinearPatch in
/-- The change of a strictly short map to a contracted linear isometry near a centre. The embeddedness of
the lift comes from the criterion for monotone changes. -/
theorem linearPatch (hm : Paper.MonotoneModification.{u}) : Paper.LinearPatch.{u} := by
  intro M _ _ _ _ _ _ g F k u φ p R hu hlift hN hshort ε hε
  have hF : Smooth F := hlift.1.1
  have hφ := hN.mem
  have hball : ∀ x ∈ Metric.ball (0 : E 2) R, x ∈ φ.target := fun x hx =>
    hN.closedBall_subset (Metric.ball_subset_closedBall hx)
  have h0R : (0 : E 2) ∈ Metric.ball (0 : E 2) R := Metric.mem_ball_self hN.pos
  have h0t := hball 0 h0R
  have hp : φ.symm 0 = p := by rw [← hN.center, φ.left_inv hN.source]
  let f : E 2 → E 4 := F ∘ φ.symm
  let T := tenForm (fun p => g.inner p : Ten M) φ
  have hf0 : f 0 = F p := congrArg F hp
  have hfs : ContDiffOn ℝ ∞ f φ.target := contDiffOn_read hF hφ
  have hfa : ∀ x ∈ φ.target, ContDiffAt ℝ ∞ f x := fun x hx =>
    hfs.contDiffAt (φ.open_target.mem_nhds hx)
  have hsh : ∀ x ∈ Metric.ball (0 : E 2) R, ∀ v : E 2, v ≠ 0 → ‖fderiv ℝ f x v‖ ^ 2 < T x v v :=
    fun x hx => (short_iff_read hF g hφ (hball x hx)).1 (hshort _ (mem_image_of_mem _ hx))
  -- the frame at the centre
  let B := fderiv ℝ f 0
  have hBinj : Function.Injective B := fun v w hvw => by
    have h1 : dmap F (φ.symm 0) (mfderiv (𝓡 2) (𝓡 2) φ.symm 0 v) =
        dmap F (φ.symm 0) (mfderiv (𝓡 2) (𝓡 2) φ.symm 0 w) := by
      rw [← fderiv_read hF hφ h0t, ← fderiv_read hF hφ h0t]
      exact hvw
    exact (mdifferentiable_of_mem hφ).symm.mfderiv_injective h0t (hlift.1.2 _ h1)
  obtain ⟨b, hb1, hb2, hBb⟩ := exists_norm_bound (B := B) fun v hv => by
    have h1 := hsh 0 h0R v hv
    rwa [show T 0 v v = ‖v‖ ^ 2 from tenForm_center hN v] at h1
  obtain ⟨A, hdet, c, hc, hBc⟩ := exists_frame hBinj
  have hL := norm_frame A
  -- the tolerance
  let κ := min ((1 - b) / 16) (min c (1 / 2) / 8)
  have hc' : 0 < min c (1 / 2) := lt_min hc (by norm_num)
  have hκ : 0 < κ := lt_min (by linarith) (by linarith)
  have hκb : κ ≤ (1 - b) / 16 := min_le_left _ _
  have hκc : κ ≤ min c (1 / 2) / 8 := min_le_right _ _
  have hκc1 : 4 * κ < c := by linarith [min_le_left c (1 / 2)]
  have hκc2 : 4 * κ < 1 / 2 := by linarith [min_le_right c (1 / 2)]
  have hν : ((1 + b) / 2) ^ 2 < 1 := by nlinarith
  -- the ball on which the derivative is almost constant
  obtain ⟨ρ, hρ, hρR, hρx⟩ := exists_radius (T := T) (hfa 0 h0t)
    (((isSmoothSym_met g).contDiffOn_tenForm hφ).contDiffAt (φ.open_target.mem_nhds h0t))
    (tenForm_center hN) hκ hν (half_pos hN.pos)
  have hρt : ∀ x ∈ Metric.ball (0 : E 2) ρ, x ∈ Metric.ball (0 : E 2) R := fun x hx =>
    Metric.ball_subset_ball (by linarith [hN.pos]) hx
  have hfd : ∀ x ∈ Metric.ball (0 : E 2) ρ, DifferentiableAt ℝ f x := fun x hx =>
    (hfa x (hball x (hρt x hx))).differentiableAt (by simp)
  have hBn : ‖B‖ ≤ 1 := B.opNorm_le_bound zero_le_one fun v =>
    (hBb v).trans (mul_le_mul_of_nonneg_right hb2.le (norm_nonneg v))
  have hfx : ∀ x ∈ Metric.ball (0 : E 2) ρ, ‖f x - F p‖ ≤ 2 * ‖x‖ := fun x hx => by
    rw [← hf0]
    refine norm_sub_zero_le hρ hfd (fun z hz => ?_) hx
    have h1 := norm_add_le (fderiv ℝ f z - B) B
    rw [sub_add_cancel] at h1
    linarith [(hρx z hz).1]
  -- the old derivative has positive part along the frame
  have hpos0 : ∀ x ∈ Metric.ball (0 : E 2) ρ, ∀ v : E 2, v ≠ 0 →
      0 < inner ℝ v (ContinuousLinearMap.adjoint (frame A) (fderiv ℝ (F ∘ φ.symm) x v)) :=
    fun x hx v hv => by
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hn := pow_pos (norm_pos_iff.2 hv) 2
    have h1 := abs_real_inner_le_norm (frame A v) ((fderiv ℝ f x - B) v)
    have h2 := mul_le_mul_of_nonneg_left ((fderiv ℝ f x - B).le_of_opNorm_le (hρx x hx).1 v)
      (norm_nonneg v)
    rw [sub_apply, inner_sub_right, hL] at h1
    have h3 := (abs_le.1 h1).1
    have h4 := hBc v
    have h5 : 0 < (c - κ) * ‖v‖ ^ 2 := mul_pos (by linarith) hn
    change 0 < inner ℝ (frame A v) (fderiv ℝ f x v)
    rw [sub_apply] at h2
    linarith
  obtain ⟨ε', hε', hmon⟩ := hm M F k u φ (ContinuousLinearMap.adjoint (frame A)) ρ (ρ / 2) hu hlift hφ
    (half_pos hρ) (half_lt_self hρ)
    ((Metric.closedBall_subset_closedBall (by linarith [hN.pos])).trans hN.closedBall_subset) hpos0
  -- the cutoff and the new map
  let ρ₁ := min (ρ / 2) (min ε ε' / 4)
  have hρ₁ : 0 < ρ₁ := lt_min (half_pos hρ) (by have := lt_min hε hε'; linarith)
  have hρ₁ρ : ρ₁ ≤ ρ / 2 := min_le_left _ _
  have hρ₁ε : 3 * ρ₁ < min ε ε' := by
    have h1 : ρ₁ ≤ min ε ε' / 4 := min_le_right _ _
    have h2 := lt_min hε hε'
    linarith
  obtain ⟨χ, r, hr, hrρ, hχ, hχ0, hχ1, hχr, hχρ, hχd⟩ := exists_cutoff hρ₁ hκ
  let G := mix f χ (F p) (frame A)
  have hsub : Metric.closedBall (0 : E 2) ρ₁ ⊆ Metric.ball 0 ρ :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨F', hF', hF'g, hF'0⟩ := exists_glue hF hφ
    (fun x hx => hball x (hρt x (hsub hx))) (contDiffOn_mix (y := F p) (L := frame A) hfs hχ)
    fun x _ hx => mix_of_zero (hχρ x hx)
  have hdG : ∀ x ∈ φ.target, fderiv ℝ (F' ∘ φ.symm) x = fderiv ℝ G x := fun x hx => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [φ.open_target.mem_nhds hx] with z hz using hF'g z hz
  have hest : ∀ x ∈ Metric.ball (0 : E 2) ρ, ∀ v,
      ‖fderiv ℝ G x v - ((1 - χ x) • B v + χ x • (1 / 2 : ℝ) • frame A v)‖ ≤ 4 * κ * ‖v‖ :=
    fun x hx v => norm_fderiv_mix_sub_le (hfd x hx) (hχ.differentiable (by simp) x) hL (hfx x hx)
      (hχ0 x) (hχ1 x) (hρx x hx).1 (hχd x) v
  have hclose : ∀ q, dist (F' q) (F q) < min ε ε' := fun q => by
    by_cases hq : q ∈ φ.symm '' Metric.closedBall 0 ρ₁
    · obtain ⟨x, hx, rfl⟩ := hq
      rw [hF'g x (hball x (hρt x (hsub hx)))]
      have h1 := dist_mix_le (y := F p) hL (hfx x (hsub hx)) (hχ0 x) (hχ1 x)
      have h2 : ‖x‖ ≤ ρ₁ := mem_closedBall_zero_iff.1 hx
      exact h1.trans_lt (by linarith)
    · rw [hF'0 q hq, dist_self]
      exact lt_min hε hε'
  have hoff : ∀ s : ℝ, ρ₁ ≤ s → ∀ q ∉ φ.symm '' Metric.closedBall 0 s, F' q = F q :=
    fun s hs q hq => hF'0 q fun h => hq (image_mono (Metric.closedBall_subset_closedBall hs) h)
  have hemb := hmon F' hF' (hoff _ hρ₁ρ) (fun q => (hclose q).trans_le (min_le_right _ _))
    fun x hx v hv => by
      rw [ContinuousLinearMap.adjoint_inner_right, hdG x (hball x (hρt x hx))]
      exact inner_fderiv_mix_pos hL hBc hκc1 hκc2 (hχ0 x) (hχ1 x) hv (hest x hx v)
  refine ⟨F', 1 / 2, r, A, by norm_num, by norm_num, hr, by linarith [hN.pos], hdet, hemb.1, hemb.2,
    fun q => (hclose q).trans_le (min_le_left _ _), hoff _ (by linarith), ?_, fun x hx => ?_⟩
  · -- the new map is strictly short
    rintro q ⟨x, hx, rfl⟩
    refine (short_iff_read hF' g hφ (hball x hx)).2 fun v hv => ?_
    rw [hdG x (hball x hx)]
    by_cases hxρ : x ∈ Metric.ball (0 : E 2) ρ
    · have h1 := norm_fderiv_mix_le hL hBb hb1 (hχ0 x) (hχ1 x) (hest x hxρ v)
      have hn := norm_pos_iff.2 hv
      have h2 : ‖fderiv ℝ G x v‖ < (1 + b) / 2 * ‖v‖ :=
        h1.trans_lt (mul_lt_mul_of_pos_right (by linarith) hn)
      have h3 := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
      rw [mul_pow] at h3
      exact h3.trans_le ((hρx x hxρ).2 v)
    · have h1 : G =ᶠ[𝓝 x] f := by
        have h2 : x ∈ (Metric.closedBall (0 : E 2) ρ₁)ᶜ := fun h => hxρ (hsub h)
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h2] with z hz
        exact mix_of_zero (hχρ z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le)
      rw [h1.fderiv_eq]
      exact hsh x hx v hv
  · -- the new map near the centre
    have h1 : ‖x‖ ≤ r := mem_closedBall_zero_iff.1 hx
    have h2 : x ∈ Metric.closedBall (0 : E 2) ρ₁ := mem_closedBall_zero_iff.2 (h1.trans hrρ.le)
    rw [hF'g x (hball x (hρt x (hsub h2)))]
    refine (mix_of_one (hχr x h1)).trans ?_
    rw [frame_apply, incl_smul, map_smul]

end SurfaceEmbedding
