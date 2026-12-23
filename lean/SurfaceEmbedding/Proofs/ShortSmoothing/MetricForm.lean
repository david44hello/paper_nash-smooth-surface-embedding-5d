-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.TensorBasics

@[expose] public section

/-!
# Lengths of vectors in a chart and the Riemannian distance

Near a point the lengths of a vector at two positions of a chart differ by a factor close to 1. The
distance of two points of a small ball of a chart is at most the length of the segment.
-/

namespace SurfaceEmbedding.ShortSmoothing

open Set Metric MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff Manifold ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The tangent vector with coordinates `v` at the point with coordinates `x`. -/
noncomputable def push (φ : OpenPartialHomeomorph M (E 2)) (x v : E 2) :
    TangentSpace (𝓡 2) (φ.symm x) :=
  mfderiv (𝓡 2) (𝓡 2) φ.symm x v

theorem push_smul (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) (t : ℝ) (v : E 2) :
    push φ x (t • v) = t • push φ x v :=
  (mfderiv (𝓡 2) (𝓡 2) φ.symm x).map_smul t v

theorem push_eq (φ : OpenPartialHomeomorph M (E 2)) (x v : E 2) :
    push φ x v = v 0 • coordVec φ 0 x + v 1 • coordVec φ 1 x := by
  have h1 : v = v 0 • e 0 + v 1 • e 1 := by
    ext i
    fin_cases i <;> simp [e]
  have h2 := (mfderiv (𝓡 2) (𝓡 2) φ.symm x).map_add (v 0 • e 0) (v 1 • e 1)
  have h3 := (mfderiv (𝓡 2) (𝓡 2) φ.symm x).map_smul (v 0) (e 0)
  have h4 := (mfderiv (𝓡 2) (𝓡 2) φ.symm x).map_smul (v 1) (e 1)
  exact (congrArg (mfderiv (𝓡 2) (𝓡 2) φ.symm x) h1).trans
    (h2.trans (congrArg₂ (· + ·) h3 h4))

variable [IsManifold (𝓡 2) ∞ M]

/-- The square of the length of the vector with coordinates `v` at the position `x`. -/
noncomputable def sqLen (g : Met M) (φ : OpenPartialHomeomorph M (E 2)) (x v : E 2) : ℝ :=
  g.inner (φ.symm x) (push φ x v) (push φ x v)

/-- The length of the vector with coordinates `v` at the position `x`. -/
noncomputable def len (g : Met M) (φ : OpenPartialHomeomorph M (E 2)) (x v : E 2) : ℝ :=
  √(sqLen g φ x v)

theorem inner_self_nonneg (g : Met M) (p : M) (v : TangentSpace (𝓡 2) p) : 0 ≤ g.inner p v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos p v hv).le

variable (g : Met M) (φ : OpenPartialHomeomorph M (E 2))

theorem sqLen_nonneg (x v : E 2) : 0 ≤ sqLen g φ x v := inner_self_nonneg g _ _

theorem len_nonneg (x v : E 2) : 0 ≤ len g φ x v := Real.sqrt_nonneg _

theorem sqLen_smul (x : E 2) (t : ℝ) (v : E 2) : sqLen g φ x (t • v) = t ^ 2 * sqLen g φ x v := by
  rw [sqLen, push_smul]
  simp only [map_smul, smul_apply, smul_eq_mul, sqLen]
  ring

theorem len_smul (x : E 2) (t : ℝ) (v : E 2) : len g φ x (t • v) = |t| * len g φ x v := by
  rw [len, sqLen_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, len]

theorem len_sub_comm (x v w : E 2) : len g φ x (v - w) = len g φ x (w - v) := by
  have h := len_smul g φ x (-1) (w - v)
  simpa using h

/-- The square of the length in terms of the matrix of the metric. -/
theorem sqLen_eq (x v : E 2) : sqLen g φ x v =
    ∑ i, ∑ j, v i * v j * tenMat (fun p => g.inner p : Ten M) φ x i j := by
  rw [sqLen, push_eq]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, Fin.sum_univ_two, tenMat, Matrix.of_apply]
  ring

theorem continuous_sqLen (x : E 2) : Continuous (sqLen g φ x) := by
  have h : sqLen g φ x = fun v : E 2 =>
      ∑ i, ∑ j, v i * v j * tenMat (fun p => g.inner p : Ten M) φ x i j :=
    funext (sqLen_eq g φ x)
  rw [h]
  fun_prop

theorem continuous_len (x : E 2) : Continuous (len g φ x) := (continuous_sqLen g φ x).sqrt

variable {φ} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
include hφ

theorem sqLen_pos {x v : E 2} (hx : x ∈ φ.target) (hv : v ≠ 0) : 0 < sqLen g φ x v := by
  refine g.pos _ _ fun h0 => hv ?_
  exact (mdifferentiable_of_mem hφ).symm.mfderiv_injective hx
    (h0.trans (mfderiv (𝓡 2) (𝓡 2) φ.symm x).map_zero.symm)

/-- The length at one position is bounded below by a multiple of the coordinate length. -/
theorem exists_lower_bound {x : E 2} (hx : x ∈ φ.target) :
    ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ sqLen g φ x v := by
  have hne : (sphere (0 : E 2) 1).Nonempty := ⟨e 0, by simp [e]⟩
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : E 2) 1).exists_isMinOn hne
    (continuous_sqLen g φ x).continuousOn
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  refine ⟨sqLen g φ x w, sqLen_pos g hφ hx hw0, fun v => ?_⟩
  by_cases hv : v = 0
  · simpa [hv] using sqLen_nonneg g φ x 0
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have h1 : ‖v‖⁻¹ • v ∈ sphere (0 : E 2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have h2 : sqLen g φ x w ≤ sqLen g φ x (‖v‖⁻¹ • v) := hmin h1
    rw [sqLen_smul] at h2
    calc sqLen g φ x w * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ ^ 2 * sqLen g φ x v * ‖v‖ ^ 2 := by gcongr
      _ = sqLen g φ x v := by field_simp

/-- Near a position the squares of the lengths change by a small multiple of the square of the
coordinate length. -/
theorem eventually_sqLen_sub {x₀ : E 2} (hx₀ : x₀ ∈ φ.target) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x in 𝓝 x₀, ∀ v, |sqLen g φ x v - sqLen g φ x₀ v| ≤ a * ‖v‖ ^ 2 := by
  have h1 : ∀ i j, ∀ᶠ x in 𝓝 x₀, |tenMat (fun p => g.inner p : Ten M) φ x i j -
      tenMat (fun p => g.inner p : Ten M) φ x₀ i j| < a / 4 := by
    intro i j
    have h2 := (((isSmoothSym_met g).2 φ hφ i j).continuousOn.continuousAt
      (φ.open_target.mem_nhds hx₀)).tendsto
    have h3 := Metric.tendsto_nhds.mp h2 (a / 4) (by positivity)
    simpa only [Real.dist_eq] using h3
  have h4 := eventually_all.mpr fun i => eventually_all.mpr (h1 i)
  filter_upwards [h4] with x hx v
  rw [sqLen_eq, sqLen_eq, ← Finset.sum_sub_distrib]
  have h5 : ∀ i j : Fin 2, |v i * v j * tenMat (fun p => g.inner p : Ten M) φ x i j -
      v i * v j * tenMat (fun p => g.inner p : Ten M) φ x₀ i j| ≤ ‖v‖ ^ 2 * (a / 4) := by
    intro i j
    rw [← mul_sub, abs_mul, abs_mul, sq]
    have h6 : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
    have h7 : |v j| ≤ ‖v‖ := PiLp.norm_apply_le v j
    have h8 := (hx i j).le
    gcongr
  calc |∑ i, (∑ j, v i * v j * tenMat (fun p => g.inner p : Ten M) φ x i j -
        ∑ j, v i * v j * tenMat (fun p => g.inner p : Ten M) φ x₀ i j)|
      ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, ‖v‖ ^ 2 * (a / 4) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h5 i j)
    _ = a * ‖v‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- In a small ball of a chart the lengths of a vector at a point and at the centre differ by a
factor at most `κ`. -/
theorem exists_compare {x₀ : E 2} (hx₀ : x₀ ∈ φ.target) {κ : ℝ} (hκ : 1 < κ) :
    ∃ R > 0, closedBall x₀ R ⊆ φ.target ∧ ∀ x ∈ closedBall x₀ R, ∀ v,
      len g φ x v ≤ κ * len g φ x₀ v ∧ len g φ x₀ v ≤ κ * len g φ x v := by
  obtain ⟨c, hc, hlow⟩ := exists_lower_bound g hφ hx₀
  have hκ0 : 0 < κ := by linarith
  have hκ2 : 1 < κ ^ 2 := one_lt_pow₀ hκ two_ne_zero
  have hs : 0 < 1 - (κ ^ 2)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hκ2)
  have h1 := (eventually_sqLen_sub g hφ hx₀ (mul_pos hs hc)).and (φ.open_target.mem_nhds hx₀)
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.mp h1
  refine ⟨R, hR, fun x hx => (hball hx).2, fun x hx v => ?_⟩
  have h2 : |sqLen g φ x v - sqLen g φ x₀ v| ≤ (1 - (κ ^ 2)⁻¹) * sqLen g φ x₀ v := by
    refine ((hball hx).1 v).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlow v) hs.le
  have h3 := sqLen_nonneg g φ x₀ v
  have h4 := abs_le.mp h2
  have h5 : κ ^ 2 * (κ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have h6 : 0 < (κ ^ 2)⁻¹ := by positivity
  have key : ∀ s t : ℝ, s ≤ κ ^ 2 * t → √s ≤ κ * √t := fun s t hst => by
    calc √s ≤ √(κ ^ 2 * t) := Real.sqrt_le_sqrt hst
      _ = κ * √t := by rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ0.le]
  refine ⟨key _ _ ?_, key _ _ ?_⟩
  · have h7 : 2 - (κ ^ 2)⁻¹ ≤ κ ^ 2 := by nlinarith [sq_nonneg (κ ^ 2 - 1)]
    nlinarith [mul_le_mul_of_nonneg_right h7 h3]
  · have h8 : (κ ^ 2)⁻¹ * sqLen g φ x₀ v ≤ sqLen g φ x v := by linarith [h4.1]
    have h9 := mul_le_mul_of_nonneg_left h8 (sq_nonneg κ)
    rwa [← mul_assoc, h5, one_mul] at h9

omit hφ in
/-- The norm of the Riemannian bundle of `g`. -/
theorem enorm_eq (p : M) (v : TangentSpace (𝓡 2) p) :
    letI : RiemannianBundle (fun p : M => TangentSpace (𝓡 2) p) := ⟨g.toRiemannianMetric⟩
    ‖v‖ₑ = ENNReal.ofReal √(g.inner p v v) := by
  let _ : RiemannianBundle (fun p : M => TangentSpace (𝓡 2) p) := ⟨g.toRiemannianMetric⟩
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

/-- The segment in a chart, as a path in `M`. -/
theorem mfderiv_segment {x y : E 2} {t : ℝ} (ht : x + t • (y - x) ∈ φ.target) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => φ.symm (x + s • (y - x))) t (1 : ℝ) =
      push φ (x + t • (y - x)) (y - x) := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have h2 := (mdifferentiable_of_mem hφ).mdifferentiableAt_symm ht
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => x + s • (y - x)) t _ :=
    h1.hasFDerivAt.hasMFDerivAt
  have h4 := (HasMFDerivAt.comp t h2.hasMFDerivAt h3).mfderiv
  have h5 := congrArg (fun L => L (1 : ℝ)) h4
  refine h5.trans ?_
  change mfderiv (𝓡 2) (𝓡 2) φ.symm (x + t • (y - x)) ((1 : ℝ) • (y - x)) = _
  rw [one_smul]
  rfl

/-- The distance of two points of a ball in a chart is at most the length of the segment. -/
theorem rdist_le {x₀ : E 2} {R : ℝ} (hsub : closedBall x₀ R ⊆ φ.target) {x y : E 2}
    (hx : x ∈ closedBall x₀ R) (hy : y ∈ closedBall x₀ R) {L : ℝ}
    (hL : ∀ z ∈ closedBall x₀ R, len g φ z (y - x) ≤ L) :
    rdist g (φ.symm x) (φ.symm y) ≤ ENNReal.ofReal L := by
  let _ : RiemannianBundle (fun p : M => TangentSpace (𝓡 2) p) := ⟨g.toRiemannianMetric⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ closedBall x₀ R := fun t ht =>
    (convex_closedBall x₀ R).add_smul_sub_mem hx hy ht
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) 1 (fun s : ℝ => φ.symm (x + s • (y - x))) (Icc 0 1) := by
    have h1 : ContMDiffOn (𝓡 2) (𝓡 2) 1 φ.symm φ.target :=
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).of_le (by simp)
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) 1 (fun s : ℝ => x + s • (y - x)) (Icc 0 1) := by
      have h3 : ContDiff ℝ 1 fun s : ℝ => x + s • (y - x) := by fun_prop
      exact h3.contMDiff.contMDiffOn
    exact h1.comp h2 fun t ht => hsub (hseg t ht)
  refine (Manifold.riemannianEDist_le_pathELength hγ (by simp) (by simp) zero_le_one).trans ?_
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  calc _ ≤ ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal L := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        rw [enorm_eq g]
        refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (hL _ (hseg t ht)))
        exact congrArg (fun w : E 2 => √(g.inner (φ.symm (x + t • (y - x))) w w))
          (mfderiv_segment hφ (hsub (hseg t ht)))
    _ = ENNReal.ofReal L := by simp

/-- A distance-nonincreasing map, read in a small ball of a chart. -/
theorem norm_read_sub_le {m : ℕ} {f₀ : M → E m} (hf₀ : Nonexp g f₀) {x₀ : E 2} {R κ : ℝ}
    (hsub : closedBall x₀ R ⊆ φ.target)
    (hcmp : ∀ x ∈ closedBall x₀ R, ∀ v, len g φ x v ≤ κ * len g φ x₀ v) (hκ : 0 ≤ κ) {x y : E 2}
    (hx : x ∈ closedBall x₀ R) (hy : y ∈ closedBall x₀ R) :
    ‖(f₀ ∘ φ.symm) x - (f₀ ∘ φ.symm) y‖ ≤ κ * len g φ x₀ (x - y) := by
  have h1 := (hf₀ (φ.symm x) (φ.symm y)).trans
    (rdist_le g hφ hsub hx hy fun z hz => hcmp z hz (y - x))
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hκ (len_nonneg g φ _ _)),
    dist_eq_norm] at h1
  rw [len_sub_comm]
  exact h1

/-- The coordinates of a tangent vector have its length. -/
theorem len_mfderiv {q : M} (hq : q ∈ φ.source) (v : TangentSpace (𝓡 2) q) :
    len g φ (φ q) (mfderiv (𝓡 2) (𝓡 2) φ q v) = √(g.inner q v v) := by
  have h1 : (push φ (φ q) (mfderiv (𝓡 2) (𝓡 2) φ q v) : E 2) = v :=
    congrArg (fun L => L v) ((mdifferentiable_of_mem hφ).symm_comp_deriv hq)
  have h2 : ∀ (p : M) (w : E 2), p = q → w = v →
      g.inner p (w : TangentSpace (𝓡 2) p) (w : TangentSpace (𝓡 2) p) = g.inner q v v := by
    rintro p w rfl rfl
    rfl
  exact congrArg Real.sqrt (h2 _ _ (φ.left_inv hq) h1)

end SurfaceEmbedding.ShortSmoothing
