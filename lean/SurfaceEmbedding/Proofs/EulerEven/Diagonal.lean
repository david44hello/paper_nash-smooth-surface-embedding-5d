-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.EulerEven.Local

@[expose] public section

/-!
# Solutions of `G y' - G y = t w` near the diagonal

Let `G` be an immersion near `y₀`. For small `t > 0` there are solutions near `(y₀, y₀)` only if `w` is
tangent at `y₀`. If `w = G'(y₀) δ₀` and the derivative of `(y, δ) ↦ G'(y) δ` at `(y₀, δ₀)` is bijective,
then there is exactly one solution. With `y' = y + t δ` the equation is
`(G (y + t δ) - G y) / t = w`, and the left side tends to `G'(y) δ` with its first derivatives.
-/

namespace SurfaceEmbedding.EulerEven

open Set Topology Filter Module
open scoped ContDiff

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {G : Y → Z} {y₀ δ₀ : Y} {w : Z}

/-- The tangent map. -/
noncomputable def tang (G : Y → Z) (z : Y × Y) : Z := fderiv ℝ G z.1 z.2

/-- The limits of the solutions as `t` tends to zero. -/
def LimSet (G : Y → Z) (w : Z) : Set (Y × Y) :=
  {x | (x.1 ≠ x.2 ∧ G x.1 = G x.2) ∨ (x.1 = x.2 ∧ w ∈ range (fderiv ℝ G x.1))}

omit [FiniteDimensional ℝ Z] in
/-- An injective linear map is bounded below. -/
theorem exists_below {B : Y →L[ℝ] Z} (hB : Function.Injective B) :
    ∃ m > 0, ∀ v, m * ‖v‖ ≤ ‖B v‖ := by
  obtain ⟨K, hK, h⟩ := LinearMap.exists_antilipschitzWith B.toLinearMap (LinearMap.ker_eq_bot.mpr hB)
  have hK' : (0 : ℝ) < K := hK
  refine ⟨(K : ℝ)⁻¹, by positivity, fun v => ?_⟩
  have h1 := h.le_mul_dist v 0
  simp only [dist_eq_norm, map_zero, sub_zero, ContinuousLinearMap.coe_coe] at h1
  rw [inv_mul_le_iff₀ hK']
  exact h1

omit [FiniteDimensional ℝ Z] in
/-- If `B δ` is close to `w` relative to `δ`, then it is close to `w`. -/
theorem exists_rel {B : Y →L[ℝ] Z} (hB : Function.Injective B) (w : Z) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > 0, ∀ δ, ‖B δ - w‖ ≤ ε * ‖δ‖ → ‖B δ - w‖ ≤ ρ := by
  obtain ⟨m, hm, h⟩ := exists_below hB
  have hw : 0 < ‖w‖ + 1 := by positivity
  refine ⟨min (m / 2) (ρ * m / (2 * (‖w‖ + 1))), by positivity, fun δ hδ => ?_⟩
  set ε := min (m / 2) (ρ * m / (2 * (‖w‖ + 1))) with hε
  have h1 : ε ≤ m / 2 := min_le_left _ _
  have h2 : ε ≤ ρ * m / (2 * (‖w‖ + 1)) := min_le_right _ _
  have h3 : ‖B δ‖ ≤ ‖B δ - w‖ + ‖w‖ := by simpa using norm_add_le (B δ - w) w
  have h4 : m * ‖δ‖ ≤ 2 * ‖w‖ := by nlinarith [h δ, norm_nonneg δ]
  have h5 : ρ * m / (2 * (‖w‖ + 1)) * ‖δ‖ ≤ ρ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg w]
  exact hδ.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h5)

section Near

variable (hG : ContDiffAt ℝ ∞ G y₀) (hB : Function.Injective (fderiv ℝ G y₀))

include hG hB

omit [FiniteDimensional ℝ Z] in
/-- The rescaled differences of solutions near `y₀` are nearly solutions of `G'(y₀) δ = w`. -/
theorem exists_nhds_rel (w : Z) {ρ : ℝ} (hρ : 0 < ρ) : ∃ O ∈ 𝓝 y₀, InjOn G O ∧
    (∀ y ∈ O, ∀ δ, fderiv ℝ G y δ = w → ‖fderiv ℝ G y₀ δ - w‖ ≤ ρ) ∧
    ∀ y ∈ O, ∀ y' ∈ O, ∀ t : ℝ, 0 < t → G y' - G y = t • w →
      ‖fderiv ℝ G y₀ (t⁻¹ • (y' - y)) - w‖ ≤ ρ := by
  obtain ⟨ε, hε, h1⟩ := exists_rel hB w hρ
  obtain ⟨m, hm, h2⟩ := exists_below hB
  have h3 := (hG.hasStrictFDerivAt (by simp)).isLittleO.def (lt_min hε (half_pos hm))
  have h4 : ContinuousAt (fderiv ℝ G) y₀ := (hG.fderiv_right (m := 1) (by simp)).continuousAt
  have h5 : ∀ᶠ y in 𝓝 y₀, ‖fderiv ℝ G y₀ - fderiv ℝ G y‖ ≤ ε := by
    have h6 := (Metric.tendsto_nhds.1 h4) ε hε
    filter_upwards [h6] with y hy
    rw [← dist_eq_norm, dist_comm]
    exact hy.le
  obtain ⟨O, hO, hOO⟩ := mem_nhds_prod_iff'.1 h3 |> fun ⟨u, v, hu, hu0, hv, hv0, huv⟩ =>
    (⟨u ∩ v, inter_mem (hu.mem_nhds hu0) (hv.mem_nhds hv0), fun y hy y' hy' =>
      huv (mk_mem_prod hy.1 hy'.2)⟩ : ∃ O ∈ 𝓝 y₀, ∀ y ∈ O, ∀ y' ∈ O,
        ‖G y - G y' - fderiv ℝ G y₀ (y - y')‖ ≤ min ε (m / 2) * ‖y - y'‖)
  refine ⟨O ∩ {y | ‖fderiv ℝ G y₀ - fderiv ℝ G y‖ ≤ ε}, inter_mem hO h5, ?_, ?_, ?_⟩
  · intro y hy y' hy' hyy
    have h6 := hOO y hy.1 y' hy'.1
    rw [hyy, sub_self, zero_sub, norm_neg] at h6
    have h7 := (h2 (y - y')).trans (h6.trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)))
    have h8 : ‖y - y'‖ ≤ 0 := by nlinarith [norm_nonneg (y - y')]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h8)
  · intro y hy δ hδ
    refine h1 δ ?_
    have h6 := (fderiv ℝ G y₀ - fderiv ℝ G y).le_of_opNorm_le hy.2 δ
    rwa [_root_.sub_apply, hδ] at h6
  · intro y hy y' hy' t ht h6
    refine h1 _ ?_
    have h7 := hOO y' hy'.1 y hy.1
    have h8 : fderiv ℝ G y₀ (t⁻¹ • (y' - y)) - w =
        -(t⁻¹ • (G y' - G y - fderiv ℝ G y₀ (y' - y))) := by
      rw [h6, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, neg_sub]
    rw [h8, norm_neg, norm_smul, norm_smul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (h7.trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)

omit [FiniteDimensional ℝ Z] in
/-- If `w` is not tangent at `y₀`, there are no solutions near `(y₀, y₀)`. -/
theorem no_solution (hw : w ∉ range (fderiv ℝ G y₀)) : ∃ U ∈ 𝓝 (y₀, y₀), LimSet G w ∩ U = ∅ ∧
    ∀ t : ℝ, 0 < t → {x : Y × Y | G x.1 - G x.2 = t • w} ∩ U = ∅ := by
  have hcl : IsClosed (range (fderiv ℝ G y₀)) :=
    Submodule.closed_of_finiteDimensional (fderiv ℝ G y₀).range
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl w hw
  have hfar : ∀ δ, ¬ ‖fderiv ℝ G y₀ δ - w‖ ≤ ρ / 2 := fun δ hδ =>
    hball (by rw [Metric.mem_ball, dist_eq_norm]; linarith : fderiv ℝ G y₀ δ ∈ Metric.ball w ρ)
      (mem_range_self δ)
  obtain ⟨O, hO, hinj, h1, h2⟩ := exists_nhds_rel hG hB w (half_pos hρ)
  refine ⟨O ×ˢ O, prod_mem_nhds hO hO, eq_empty_of_forall_notMem ?_, fun t ht =>
    eq_empty_of_forall_notMem fun x hx => hfar _ (h2 x.2 hx.2.2 x.1 hx.2.1 t ht hx.1)⟩
  rintro x ⟨h3 | h3, h4⟩
  · exact h3.1 (hinj h4.1 h4.2 h3.2)
  · obtain ⟨δ, hδ⟩ := h3.2
    exact hfar δ (h1 _ h4.1 δ hδ)

end Near

section Tangent

/-- The rescaled difference. -/
noncomputable def quot (G : Y → Z) (t : ℝ) (z : Y × Y) : Z := t⁻¹ • (G (z.1 + t • z.2) - G z.1)

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] in
theorem hasFDerivAt_quot {t : ℝ} {z : Y × Y} (h1 : DifferentiableAt ℝ G (z.1 + t • z.2))
    (h2 : DifferentiableAt ℝ G z.1) : HasFDerivAt (quot G t)
      (t⁻¹ • ((fderiv ℝ G (z.1 + t • z.2)).comp
        (ContinuousLinearMap.fst ℝ Y Y + t • ContinuousLinearMap.snd ℝ Y Y) -
        (fderiv ℝ G z.1).comp (ContinuousLinearMap.fst ℝ Y Y))) z := by
  have h3 : HasFDerivAt (fun z : Y × Y => z.1 + t • z.2)
      (ContinuousLinearMap.fst ℝ Y Y + t • ContinuousLinearMap.snd ℝ Y Y) z :=
    hasFDerivAt_fst.add (hasFDerivAt_snd.const_smul t)
  exact ((h1.hasFDerivAt.comp z h3).sub (h2.hasFDerivAt.comp z hasFDerivAt_fst)).const_smul t⁻¹

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] in
theorem contDiffAt_tang (hG : ContDiffAt ℝ ∞ G y₀) (δ₀ : Y) : ContDiffAt ℝ 1 (tang G) (y₀, δ₀) :=
  (ContDiffAt.comp (g := fderiv ℝ G) (f := Prod.fst) (y₀, δ₀) (hG.fderiv_right (m := 1) (by simp))
    contDiffAt_fst).clm_apply contDiffAt_snd

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] in
theorem fderiv_tang (hG : ContDiffAt ℝ ∞ G y₀) (δ₀ : Y) (q : Y × Y) :
    fderiv ℝ (tang G) (y₀, δ₀) q = fderiv ℝ (fderiv ℝ G) y₀ δ₀ q.1 + fderiv ℝ G y₀ q.2 := by
  have h1 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) y₀) (y₀, δ₀).1 :=
    ((hG.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (tang G) _ (y₀, δ₀) :=
    (h1.comp (y₀, δ₀) hasFDerivAt_fst).clm_apply hasFDerivAt_snd
  rw [h2.fderiv, hG.isSymmSndFDerivAt (by simp) δ₀ q.1]
  simp [add_comm]

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] in
/-- The rescaled difference tends to the tangent map with its first derivatives. -/
theorem eventually_fderiv_quot (hG : ContDiffAt ℝ ∞ G y₀) (δ₀ : Y) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ q : ℝ × (Y × Y) in 𝓝[>] 0 ×ˢ 𝓝 (y₀, δ₀), DifferentiableAt ℝ (quot G q.1) q.2 ∧
      ‖fderiv ℝ (quot G q.1) q.2 - fderiv ℝ (tang G) (y₀, δ₀)‖ ≤ c := by
  set S := fderiv ℝ (fderiv ℝ G) y₀ with hS
  have hG1 : ContDiffAt ℝ 1 (fderiv ℝ G) y₀ := hG.fderiv_right (by simp)
  let ε := c / (‖δ₀‖ + 3)
  have hε : 0 < ε := by positivity
  have hl : 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (y₀, δ₀) ≤ 𝓝 ((0 : ℝ), (y₀, δ₀)) := by
    have hle := Filter.prod_mono (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
      (le_refl (𝓝 (y₀, δ₀)))
    rwa [← nhds_prod_eq (x := (0 : ℝ)) (y := (y₀, δ₀))] at hle
  have ht1 : Tendsto (fun q : ℝ × (Y × Y) => q.2.1 + q.1 • q.2.2) (𝓝[>] 0 ×ˢ 𝓝 (y₀, δ₀)) (𝓝 y₀) := by
    have h1 : Continuous fun q : ℝ × (Y × Y) => q.2.1 + q.1 • q.2.2 := by fun_prop
    have h2 := (h1.tendsto (0, (y₀, δ₀))).mono_left hl
    simpa using h2
  have ht2 : Tendsto (fun q : ℝ × (Y × Y) => q.2.1) (𝓝[>] 0 ×ˢ 𝓝 (y₀, δ₀)) (𝓝 y₀) :=
    ((continuous_fst.comp continuous_snd).tendsto (0, (y₀, δ₀))).mono_left hl
  have ht3 : Tendsto (fun q : ℝ × (Y × Y) => q.2.2) (𝓝[>] 0 ×ˢ 𝓝 (y₀, δ₀)) (𝓝 δ₀) :=
    ((continuous_snd.comp continuous_snd).tendsto (0, (y₀, δ₀))).mono_left hl
  have h1 := (hG1.hasStrictFDerivAt (by simp)).isLittleO.def hε
  have h2 := (ht1.prodMk_nhds ht2).eventually h1
  have h3 : ∀ᶠ q : ℝ × (Y × Y) in 𝓝[>] 0 ×ˢ 𝓝 (y₀, δ₀),
      ‖fderiv ℝ G (q.2.1 + q.1 • q.2.2) - fderiv ℝ G y₀‖ ≤ ε := by
    have h4 := (hG1.continuousAt.tendsto.comp ht1).eventually (Metric.closedBall_mem_nhds _ hε)
    exact h4.mono fun q hq => (dist_eq_norm _ _).symm.trans_le hq
  have h4 : ∀ᶠ q : ℝ × (Y × Y) in 𝓝[>] 0 ×ˢ 𝓝 (y₀, δ₀), ‖S q.2.2 - S δ₀‖ ≤ ε := by
    have h5 := ((S.continuous.tendsto δ₀).comp ht3).eventually (Metric.closedBall_mem_nhds _ hε)
    exact h5.mono fun q hq => (dist_eq_norm _ _).symm.trans_le hq
  have h5 : ∀ᶠ q : ℝ × (Y × Y) in 𝓝[>] 0 ×ˢ 𝓝 (y₀, δ₀), ‖q.2.2‖ ≤ ‖δ₀‖ + 1 :=
    (ht3.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun q hq => le_of_lt hq
  have h6 : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ G y :=
    ((hG.of_le two_le_infty).eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have h7 : ∀ᶠ q : ℝ × (Y × Y) in 𝓝[>] 0 ×ˢ 𝓝 (y₀, δ₀), 0 < q.1 :=
    tendsto_fst.eventually self_mem_nhdsWithin
  filter_upwards [h2, h3, h4, h5, ht1.eventually h6, ht2.eventually h6, h7]
    with ⟨t, y, δ⟩ g2 g3 g4 g5 g6 g7 g8
  dsimp only at g2 g3 g4 g5 g6 g7 g8 ⊢
  have hd := hasFDerivAt_quot (t := t) (z := (y, δ)) g6 g7
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ hc.le fun q => ?_
  set A := fderiv ℝ G (y + t • δ)
  set A' := fderiv ℝ G y
  have hsplit : (t⁻¹ • (A.comp (ContinuousLinearMap.fst ℝ Y Y + t • ContinuousLinearMap.snd ℝ Y Y) -
      A'.comp (ContinuousLinearMap.fst ℝ Y Y)) - fderiv ℝ (tang G) (y₀, δ₀)) q =
      (t⁻¹ • (A - A' - S (y + t • δ - y))) q.1 + (S δ - S δ₀) q.1 + (A - fderiv ℝ G y₀) q.2 := by
    rw [_root_.sub_apply, fderiv_tang hG]
    simp only [_root_.smul_apply, _root_.sub_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_add, map_smul,
      add_sub_cancel_left, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ g8.ne', one_smul]
    abel
  rw [hsplit]
  have hq1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
  have hq2 : ‖q.2‖ ≤ ‖q‖ := norm_snd_le q
  have e1 : ‖t⁻¹ • (A - A' - S (y + t • δ - y))‖ ≤ ε * (‖δ₀‖ + 1) := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg g8.le, inv_mul_le_iff₀ g8]
    refine g2.trans ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg g8.le]
    calc ε * (t * ‖δ‖) = t * (ε * ‖δ‖) := by ring
      _ ≤ t * (ε * (‖δ₀‖ + 1)) := by gcongr
  have b1 := (t⁻¹ • (A - A' - S (y + t • δ - y))).le_of_opNorm_le e1 q.1
  have b2 := (S δ - S δ₀).le_of_opNorm_le g4 q.1
  have b3 := (A - fderiv ℝ G y₀).le_of_opNorm_le g3 q.2
  refine (norm_add₃_le).trans ?_
  have hsum : ε * (‖δ₀‖ + 1) * ‖q‖ + ε * ‖q‖ + ε * ‖q‖ = c * ‖q‖ := by
    have : ε * (‖δ₀‖ + 3) = c := div_mul_cancel₀ _ (by positivity)
    rw [← this]
    ring
  rw [← hsum]
  refine add_le_add (add_le_add (b1.trans ?_) (b2.trans ?_)) (b3.trans ?_)
  · exact mul_le_mul_of_nonneg_left hq1 (by positivity)
  · exact mul_le_mul_of_nonneg_left hq1 hε.le
  · exact mul_le_mul_of_nonneg_left hq2 hε.le

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] in
theorem tendsto_quot (hG : ContDiffAt ℝ ∞ G y₀) (δ₀ : Y) :
    Tendsto (fun t => quot G t (y₀, δ₀)) (𝓝[>] 0) (𝓝 (fderiv ℝ G y₀ δ₀)) := by
  have h1 : Tendsto (fun t : ℝ => ‖t⁻¹‖) (𝓝[>] 0) atTop :=
    tendsto_norm_atTop_atTop.comp tendsto_inv_nhdsGT_zero
  have h2 := (hG.differentiableAt (by simp)).hasFDerivAt.lim δ₀ h1
  simpa only [inv_inv, quot] using h2

/-- If the derivative of the tangent map is bijective, there is one solution for each small `t`. -/
theorem locPar_diag (hdim : finrank ℝ (Y × Y) = finrank ℝ Z) (hG : ContDiffAt ℝ ∞ G y₀)
    (hB : Function.Injective (fderiv ℝ G y₀)) (hw : fderiv ℝ G y₀ δ₀ = w)
    (hA : Function.Injective (fderiv ℝ (tang G) (y₀, δ₀))) :
    LocPar (fun t : ℝ => {x : Y × Y | G x.1 - G x.2 = t • w}) (𝓝[>] 0) (LimSet G w) (y₀, y₀) 1 := by
  obtain ⟨A, hAe⟩ := exists_equiv _ hdim hA
  obtain ⟨m, hm, hbelow⟩ := exists_below hB
  -- the tangent map is injective near `(y₀, δ₀)`
  have hT := contDiffAt_tang hG δ₀
  have hT' : HasFDerivAt (tang G) (A : Y × Y →L[ℝ] Z) (y₀, δ₀) := by
    rw [hAe]
    exact (hT.differentiableAt (by simp)).hasFDerivAt
  let h := hT.toOpenPartialHomeomorph (tang G) hT' (by simp)
  have hsrc : h.source ∈ 𝓝 (y₀, δ₀) :=
    h.open_source.mem_nhds (hT.mem_toOpenPartialHomeomorph_source hT' (by simp))
  have hTinj : InjOn (tang G) h.source := h.injOn
  -- the rescaled differences are close to a linear equivalence
  obtain ⟨N, hN⟩ : ∃ N, N = A.toNonlinearRightInverse.nnnorm := ⟨_, rfl⟩
  by_cases hN0 : N = 0
  · -- the space is trivial
    have hz : ∀ z : Z, z = 0 := fun z => by
      have h1 := A.toNonlinearRightInverse.bound' z
      rw [← hN, hN0, NNReal.coe_zero, zero_mul] at h1
      have h2 := A.toNonlinearRightInverse.right_inv' z
      rw [norm_le_zero_iff.1 h1, map_zero] at h2
      exact h2.symm
    have hY : ∀ q : Y × Y, q = 0 := fun q => A.injective ((hz _).trans (hz _).symm)
    have hY' : ∀ q r : Y × Y, q = r := fun q r => (hY q).trans (hY r).symm
    intro V hV
    refine ⟨V, hV, subset_rfl, fun x _ => hY' _ _, Eventually.of_forall fun t => ?_⟩
    have h1 : {x : Y × Y | G x.1 - G x.2 = t • w} ∩ V = {(y₀, y₀)} := by
      ext x
      refine ⟨fun _ => hY' _ _, fun _ => ⟨(hz _).trans (hz _).symm, ?_⟩⟩
      rw [hY' x (y₀, y₀)]
      exact mem_of_mem_nhds hV
    rw [h1]
    exact par_singleton _
  have hNpos : 0 < N := pos_iff_ne_zero.2 hN0
  let c : NNReal := N⁻¹ / 2
  have hc : 0 < c := by positivity
  have hcN : c < N⁻¹ := NNReal.half_lt_self (inv_pos.2 hNpos).ne'
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.mem_prod_iff.1
    (eventually_fderiv_quot hG δ₀ (c := c) (by exact_mod_cast hc))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hQ hsrc)
  have happ : ∀ t ∈ P, ApproximatesLinearOn (quot G t) (A : Y × Y →L[ℝ] Z)
      (Metric.ball (y₀, δ₀) r) c := by
    intro t ht x hx y hy
    have h1 : ∀ z ∈ Metric.ball (y₀, δ₀) r, DifferentiableAt ℝ (quot G t) z ∧
        ‖fderiv ℝ (quot G t) z - fderiv ℝ (tang G) (y₀, δ₀)‖ ≤ c := fun z hz =>
      hPQ (mk_mem_prod ht (hball hz).1)
    rw [hAe]
    exact (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le' (fun z hz => (h1 z hz).1)
      (fun z hz => (h1 z hz).2) hy hx
  intro V hV
  obtain ⟨V₁, hV₁, V₂, hV₂, hVV⟩ := mem_nhds_prod_iff.1 hV
  -- solutions near the diagonal have rescaled differences near `δ₀`
  obtain ⟨O, hO, hOinj, hO1, hO2⟩ := exists_nhds_rel hG hB w (ρ := m * (r / 2)) (by positivity)
  have hδ : ∀ δ, ‖fderiv ℝ G y₀ δ - w‖ ≤ m * (r / 2) → δ ∈ Metric.ball δ₀ r := by
    intro δ h1
    rw [← hw, ← map_sub] at h1
    have h2 := le_of_mul_le_mul_left ((hbelow _).trans h1) hm
    rw [mem_ball_iff_norm]
    linarith
  let O' : Set Y := O ∩ Metric.ball y₀ r ∩ (V₁ ∩ V₂)
  have hO' : O' ∈ 𝓝 y₀ :=
    inter_mem (inter_mem hO (Metric.ball_mem_nhds _ hr)) (inter_mem hV₁ hV₂)
  have hz : ∀ y ∈ O', ∀ δ, ‖fderiv ℝ G y₀ δ - w‖ ≤ m * (r / 2) →
      (y, δ) ∈ Metric.ball (y₀, δ₀) r := by
    intro y hy δ h1
    rw [← ball_prod_same]
    exact ⟨hy.1.2, hδ δ h1⟩
  refine ⟨O' ×ˢ O', prod_mem_nhds hO' hO', fun x hx => hVV ⟨hx.1.2.1, hx.2.2.2⟩, ?_, ?_⟩
  · rintro x ⟨h1 | h1, h2⟩
    · exact absurd (hOinj h2.1.1.1 h2.2.1.1 h1.2) h1.1
    · obtain ⟨δ, h3⟩ := h1.2
      have h4 := hz x.1 h2.1 δ (hO1 _ h2.1.1.1 δ h3)
      have h5 : (x.1, δ) = (y₀, δ₀) := by
        refine hTinj (hball h4).2 (hball (Metric.mem_ball_self hr)).2 ?_
        change fderiv ℝ G x.1 δ = fderiv ℝ G y₀ δ₀
        rw [h3, hw]
      have h6 : x.1 = y₀ := congrArg Prod.fst h5
      exact Prod.ext h6 (h1.1.symm.trans h6)
  · -- the radius of the smaller ball
    have h1 : ∀ᶠ q : ℝ × (Y × Y) in 𝓝[>] 0 ×ˢ 𝓝 (y₀, δ₀), q.2.1 + q.1 • q.2.2 ∈ O' ∧ q.2.1 ∈ O' := by
      have hl : 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (y₀, δ₀) ≤ 𝓝 ((0 : ℝ), (y₀, δ₀)) := by
        have hle := Filter.prod_mono (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
          (le_refl (𝓝 (y₀, δ₀)))
        rwa [← nhds_prod_eq (x := (0 : ℝ)) (y := (y₀, δ₀))] at hle
      have h2 : Continuous fun q : ℝ × (Y × Y) => q.2.1 + q.1 • q.2.2 := by fun_prop
      have h3 := (h2.tendsto (0, (y₀, δ₀))).mono_left hl
      have h4 := ((continuous_fst.comp continuous_snd).tendsto (0, (y₀, δ₀))).mono_left hl
      simp only [zero_smul, add_zero] at h3
      exact (h3.eventually hO').and (h4.eventually hO')
    obtain ⟨P', hP', Q', hQ', hPQ'⟩ := Filter.mem_prod_iff.1 h1
    obtain ⟨r', hr', hball'⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem hQ' (Metric.ball_mem_nhds (y₀, δ₀) hr))
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), w ∈ Metric.closedBall (quot G t (y₀, δ₀))
        (((N : ℝ)⁻¹ - c) * r') := by
      have h3 : 0 < ((N : ℝ)⁻¹ - c) * r' := by
        refine mul_pos (sub_pos.2 ?_) hr'
        exact_mod_cast hcN
      have h4 := (tendsto_quot hG δ₀).eventually (Metric.closedBall_mem_nhds _ h3)
      filter_upwards [h4] with t ht
      rw [hw] at ht
      rwa [Metric.mem_closedBall, dist_comm]
    filter_upwards [hP, hP', h2, self_mem_nhdsWithin] with t ht ht' ht2 ht0
    have ht0 : 0 < t := ht0
    have hquot : ∀ z : Y × Y, quot G t z = w ↔ G (z.1 + t • z.2) - G z.1 = t • w := by
      intro z
      rw [quot, inv_smul_eq_iff₀ ht0.ne']
    have hsurj := (happ t ht).surjOn_closedBall_of_nonlinearRightInverse A.toNonlinearRightInverse
      hr'.le (fun z hz => (hball' hz).2)
    rw [← hN] at hsurj
    obtain ⟨⟨y, δ⟩, hzb, hzw⟩ := hsurj ht2
    have hyO := hPQ' (mk_mem_prod ht' (hball' hzb).1)
    have hset : {x : Y × Y | G x.1 - G x.2 = t • w} ∩ O' ×ˢ O' = {(y + t • δ, y)} := by
      ext x
      constructor
      · rintro ⟨h3, h4⟩
        have h5 := hz x.2 h4.2 _ (hO2 x.2 h4.2.1.1 x.1 h4.1.1.1 t ht0 h3)
        have h6 : x.2 + t • (t⁻¹ • (x.1 - x.2)) = x.1 := by
          rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, add_sub_cancel]
        have h7 : (x.2, t⁻¹ • (x.1 - x.2)) = (y, δ) := by
          refine (happ t ht).injOn (Or.inr ?_) h5 (hball' hzb).2 ?_
          · exact hcN.trans_eq (congrArg _ hN)
          · rw [hzw, hquot]
            dsimp only
            rw [h6]
            exact h3
        have h8 : x.2 = y := congrArg Prod.fst h7
        have h9 : t⁻¹ • (x.1 - x.2) = δ := congrArg Prod.snd h7
        rw [h9, h8] at h6
        exact Prod.ext h6.symm h8
      · rintro rfl
        exact ⟨(hquot (y, δ)).1 hzw, hyO.1, hyO.2⟩
    rw [hset]
    exact par_singleton _

end Tangent

end SurfaceEmbedding.EulerEven
