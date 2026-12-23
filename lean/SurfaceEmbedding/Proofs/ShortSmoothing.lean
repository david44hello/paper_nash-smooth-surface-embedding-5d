-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.TensorBasics
public import SurfaceEmbedding.Proofs.ShortSmoothing.Convolution
public import SurfaceEmbedding.Proofs.ShortSmoothing.MetricForm
public import SurfaceEmbedding.Proofs.ShortSmoothing.Gluing

@[expose] public section

/-!
# Smoothing of distance-nonincreasing maps
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

namespace ShortSmoothing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  (g : Met M) {m : ℕ} {f₀ : M → E m}

/-- A distance-nonincreasing map is continuous. -/
theorem continuous_of_nonexp (hf₀ : Nonexp g f₀) : Continuous f₀ := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hφ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  set φ := chartAt (E 2) p
  have hp : p ∈ φ.source := mem_chart_source (E 2) p
  obtain ⟨R, hR, hsub, hcmp⟩ := exists_compare g hφ (φ.map_source hp) one_lt_two
  have h1 : ContinuousOn (f₀ ∘ φ.symm) (Metric.closedBall (φ p) R) :=
    continuousOn_of_diff (N := fun v => 2 * len g φ (φ p) v)
      (continuous_const.mul (continuous_len g φ (φ p)))
      (by simpa using len_smul g φ (φ p) 0 0) fun x hx y hy =>
        norm_read_sub_le g hφ hf₀ hsub (fun z hz v => (hcmp z hz v).1) zero_le_two hx hy
  have h2 := (h1.continuousAt (Metric.closedBall_mem_nhds _ hR)).comp (φ.continuousAt hp)
  refine h2.congr ?_
  filter_upwards [φ.open_source.mem_nhds hp] with q hq
  simp [φ.left_inv hq]

/-- Smoothing near a point, with a derivative that is almost nonexpanding. -/
theorem exists_local (hf₀ : Nonexp g f₀) {κ : ℝ} (hκ : 1 < κ) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ δ > 0, ∃ h : M → E m,
      (∀ q ∈ U, ContMDiffAt (𝓡 2) (𝓡 m) ∞ h q) ∧ (∀ q ∈ U, ‖h q - f₀ q‖ ≤ δ) ∧
      ∀ q ∈ U, ∀ v : TangentSpace (𝓡 2) q, ‖dmap h q v‖ ≤ κ * √(g.inner q v v) := by
  have hφ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  set φ := chartAt (E 2) p
  have hp : p ∈ φ.source := mem_chart_source (E 2) p
  have hκ1 : 1 < √κ := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  have hκ0 : 0 ≤ √κ := Real.sqrt_nonneg κ
  obtain ⟨R, hR, hsub, hcmp⟩ := exists_compare g hφ (φ.map_source hp) hκ1
  have hR2 : 2 * (R / 2) = R := by ring
  have hball : Metric.ball (φ p) (R / 2) ⊆ Metric.closedBall (φ p) R :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ p) (R / 2), φ.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hp, Metric.mem_ball_self (half_pos hR)⟩, fun δ hδ => ?_⟩
  obtain ⟨h, hsm, hclose, hder⟩ := exists_smooth_near (F := f₀ ∘ φ.symm) (x₀ := φ p)
    (N := fun v => √κ * len g φ (φ p) v) (half_pos hR)
    (continuous_const.mul (continuous_len g φ (φ p)))
    (fun v => mul_nonneg hκ0 (len_nonneg g φ _ v))
    (fun t v => by rw [len_smul]; ring)
    (by
      rw [hR2]
      exact fun x hx y hy =>
        norm_read_sub_le g hφ hf₀ hsub (fun z hz v => (hcmp z hz v).1) hκ0 hx hy) hδ
  have hφs : ∀ q ∈ φ.source, ContMDiffAt (𝓡 2) (𝓡 2) ∞ φ q := fun q hq =>
    (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hq)
  refine ⟨h ∘ φ, fun q hq => ?_, fun q hq => ?_, fun q hq v => ?_⟩
  · exact hsm.contMDiff.contMDiffAt.comp q (hφs q hq.1)
  · simpa [φ.left_inv hq.1] using hclose (φ q) hq.2
  · have h1 : MDifferentiableAt (𝓡 2) (𝓡 m) h (φ q) :=
      (hsm.contMDiff (φ q)).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp q h1 ((hφs q hq.1).mdifferentiableAt (by simp))
    have h3 : dmap (h ∘ φ) q v = fderiv ℝ h (φ q) (mfderiv (𝓡 2) (𝓡 2) φ q v) := by
      rw [dmap, h2, mfderiv_eq_fderiv]
      rfl
    rw [h3, ← len_mfderiv g hφ hq.1 v]
    refine (hder (φ q) hq.2 _).trans ?_
    calc √κ * len g φ (φ p) (mfderiv (𝓡 2) (𝓡 2) φ q v)
        ≤ √κ * (√κ * len g φ (φ q) (mfderiv (𝓡 2) (𝓡 2) φ q v)) :=
          mul_le_mul_of_nonneg_left (hcmp (φ q) (hball hq.2) _).2 hκ0
      _ = κ * len g φ (φ q) (mfderiv (𝓡 2) (𝓡 2) φ q v) := by
          rw [← mul_assoc, Real.mul_self_sqrt (by linarith)]

/-- On a closed surface a distance-nonincreasing map is a uniform limit of smooth maps that are
almost nonexpanding. -/
theorem exists_global [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    (hf₀ : Nonexp g f₀) {κ : ℝ} (hκ : 1 < κ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : M → E m, Smooth f ∧ (∀ q, ‖f q - f₀ q‖ ≤ δ) ∧
      ∀ (q : M) (v : TangentSpace (𝓡 2) q), ‖dmap f q v‖ ≤ κ * √(g.inner q v v) := by
  let κ' := (1 + κ) / 2
  have hκ' : 1 < κ' := by simp only [κ']; linarith
  choose U hU hpU hloc using exists_local g hf₀ hκ'
  obtain ⟨t, χ, hχ, hχ0, hχ1, hχU⟩ := exists_finite_partition hU hpU
  obtain ⟨C, hC, hCb⟩ := exists_bound_deriv_family g hχ
  let n : ℝ := Fintype.card t
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let δ' := min δ ((κ - κ') / (n * C + 1))
  have hκκ : 0 < κ - κ' := by simp only [κ']; linarith
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  have hδ1 : n * C * δ' ≤ κ - κ' := by
    have h1 : δ' * (n * C + 1) ≤ κ - κ' :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  choose h hsm hclose hder using fun p => hloc p δ' hδ'
  refine ⟨fun p => ∑ i, χ i p • h i p, ?_, fun q => ?_, fun q v => ?_⟩
  · refine contMDiff_finsetSum fun i _ => contMDiff_of_tsupport fun q hq => ?_
    exact (hχ i q).smul (hsm i q (hχU i (tsupport_smul_subset_left _ _ hq)))
  · have h1 : ∑ i, χ i q • h i q - f₀ q = ∑ i, χ i q • (h i q - f₀ q) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hχ1 q, one_smul]
    rw [h1]
    calc ‖∑ i, χ i q • (h i q - f₀ q)‖ ≤ ∑ i, χ i q * δ' := by
          refine norm_sum_le_of_le _ fun i _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (hχ0 i q)]
          by_cases hq : q ∈ tsupport (χ i)
          · exact mul_le_mul_of_nonneg_left (hclose i q (hχU i hq)) (hχ0 i q)
          · simp [image_eq_zero_of_notMem_tsupport hq]
      _ = δ' := by rw [← Finset.sum_mul, hχ1 q, one_mul]
      _ ≤ δ := min_le_left _ _
  · set S := √(g.inner q v v)
    have hS : 0 ≤ S := Real.sqrt_nonneg _
    rw [dmap_glue hχ hχ1 (fun i hq => (hsm i q (hχU i hq)).mdifferentiableAt (by simp)) (f₀ q) v]
    calc ‖∑ i, (χ i q • dmap (h i) q v + mvfderiv (𝓡 2) (χ i) q v • (h i q - f₀ q))‖
        ≤ ∑ i, (χ i q * (κ' * S) + C * S * δ') := by
          refine norm_sum_le_of_le _ fun i _ => (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_of_nonneg (hχ0 i q)]
            by_cases hq : q ∈ tsupport (χ i)
            · exact mul_le_mul_of_nonneg_left (hder i q (hχU i hq) v) (hχ0 i q)
            · simp [image_eq_zero_of_notMem_tsupport hq]
          · rw [norm_smul, Real.norm_eq_abs]
            by_cases hq : q ∈ tsupport (χ i)
            · exact mul_le_mul (hCb i q v) (hclose i q (hχU i hq)) (norm_nonneg _)
                (mul_nonneg hC hS)
            · rw [mvfderiv_eq_zero hq v, abs_zero, zero_mul]
              positivity
      _ = κ' * S + n * C * δ' * S := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hχ1 q, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          ring
      _ ≤ κ' * S + (κ - κ') * S := by gcongr
      _ = κ * S := by ring

end ShortSmoothing

open ShortSmoothing in
/-- On a closed surface a distance-nonincreasing map is a uniform limit of smooth strictly short
maps. -/
theorem exists_short_near {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] (g : Met M)
    {m : ℕ} {f₀ : M → E m} (hf₀ : Nonexp g f₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : M → E m, Short g f ∧ ∀ p, dist (f p) (f₀ p) < ε := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_of_nonexp g hf₀).continuousOn
  let b := max B 0
  have hb0 : 0 ≤ b := le_max_right _ _
  have hb : ∀ p, ‖f₀ p‖ ≤ b := fun p => (hB p (mem_univ p)).trans (le_max_left _ _)
  let a := min (1 / 2) (ε / (4 * (b + 1)))
  have ha0 : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1 / 2 := min_le_left _ _
  have hab : a * b ≤ ε / 4 := by
    have h1 : a * (4 * (b + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  obtain ⟨f, hf, hclose, hder⟩ := exists_global g hf₀ (κ := 1 + a) (by linarith)
    (δ := ε / 4) (by positivity)
  have hc0 : 0 < 1 - a := by linarith
  refine ⟨fun p => (1 - a) • f p, ⟨hf.const_mul _, fun p v hv => ?_⟩, fun p => ?_⟩
  · have h1 := g.pos p v hv
    have h2 : 0 < √(g.inner p v v) := Real.sqrt_pos.mpr h1
    have h3 : ‖dmap (fun p => (1 - a) • f p) p v‖ < √(g.inner p v v) := by
      rw [hf.dmap_const_mul]
      change ‖(1 - a) • dmap f p v‖ < _
      rw [norm_smul, Real.norm_of_nonneg hc0.le]
      calc (1 - a) * ‖dmap f p v‖ ≤ (1 - a) * ((1 + a) * √(g.inner p v v)) :=
            mul_le_mul_of_nonneg_left (hder p v) hc0.le
        _ = √(g.inner p v v) - a ^ 2 * √(g.inner p v v) := by ring
        _ < √(g.inner p v v) := sub_lt_self _ (by positivity)
    rw [real_inner_self_eq_norm_sq]
    exact (Real.lt_sqrt (norm_nonneg _)).mp h3
  · have h1 : (1 - a) • f p - f₀ p = (1 - a) • (f p - f₀ p) - a • f₀ p := by module
    rw [dist_eq_norm, h1]
    calc ‖(1 - a) • (f p - f₀ p) - a • f₀ p‖ ≤ (1 - a) * ‖f p - f₀ p‖ + a * ‖f₀ p‖ := by
          refine (norm_sub_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc0.le, Real.norm_of_nonneg ha0.le]
      _ ≤ 1 * (ε / 4) + a * b := by
          gcongr
          · linarith
          · exact hclose p
          · exact hb p
      _ < ε := by linarith

end SurfaceEmbedding
