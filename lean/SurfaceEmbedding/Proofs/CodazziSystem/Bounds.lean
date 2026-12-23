-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CodazziSystem.System

@[expose] public section

/-!
# A priori bounds for the diagonal system

On a time interval whose length depends only on bounds for the coefficients, the data and their
derivatives in the direction `x₀`, a solution stays close to its data and has bounded first derivatives.
-/

namespace SurfaceEmbedding.CodazziSystem

open Set Topology Filter
open scoped ContDiff

theorem norm_le_add_abs (v : E 2) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  apply Real.sqrt_le_iff.2
  constructor
  · positivity
  · rw [Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]

theorem abs_apply_le_norm (v : E 2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v i

theorem eq_smul_e_add (v : E 2) : v = v 0 • e 0 + v 1 • e 1 := by
  ext i
  fin_cases i <;> simp [e]

theorem norm_clm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (L : E 2 →L[ℝ] X) :
    ‖L‖ ≤ ‖L (e 0)‖ + ‖L (e 1)‖ := by
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  calc ‖L v‖ = ‖v 0 • L (e 0) + v 1 • L (e 1)‖ := by
        rw [← map_smul, ← map_smul, ← map_add, ← eq_smul_e_add]
    _ ≤ |v 0| * ‖L (e 0)‖ + |v 1| * ‖L (e 1)‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖v‖ * ‖L (e 0)‖ + ‖v‖ * ‖L (e 1)‖ := by
        gcongr <;> exact abs_apply_le_norm v _
    _ = _ := by ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bounds for `p` and its derivative on a compact set. -/
theorem exists_bound_p [ProperSpace F] {p : F × E 2 → E 2} (hp : ContDiff ℝ ∞ p) (B : ℝ) :
    ∃ M > 0, ∀ c v, ‖c‖ ≤ B → ‖v‖ ≤ B → ‖p (c, v)‖ ≤ M ∧ ‖fderiv ℝ p (c, v)‖ ≤ M := by
  have hK : IsCompact (Metric.closedBall (0 : F) B ×ˢ Metric.closedBall (0 : E 2) B) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M₁, h₁⟩ := hK.exists_bound_of_continuousOn hp.continuous.continuousOn
  obtain ⟨M₂, h₂⟩ := hK.exists_bound_of_continuousOn (hp.continuous_fderiv (by simp)).continuousOn
  refine ⟨max (max M₁ M₂) 1, by positivity, fun c v hc hv => ?_⟩
  have h : (c, v) ∈ Metric.closedBall (0 : F) B ×ˢ Metric.closedBall (0 : E 2) B := by
    simpa using ⟨hc, hv⟩
  exact ⟨(h₁ _ h).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (h₂ _ h).trans ((le_max_right _ _).trans (le_max_left _ _))⟩

section Step

variable {p : F × E 2 → E 2} {hp : ContDiff ℝ ∞ p} {C : Coef F} {J : Set ℝ} {u : ℝ → E 2 → E 2}
variable {B M Y : ℝ} (hM : ∀ c v, ‖c‖ ≤ B → ‖v‖ ≤ 2 * Y → ‖p (c, v)‖ ≤ M ∧ ‖fderiv ℝ p (c, v)‖ ≤ M)
variable (hJ : IsOpen J) (hu : (sys p hp C).IsSolution J u)
include hM hJ hu

omit hM hJ hu in
theorem norm_u_le {q : ℝ × E 2} (h : ∀ i, |cmp u i q| ≤ Y) : ‖u q.1 q.2‖ ≤ 2 * Y :=
  (norm_le_add_abs _).trans (by have := h 0; have := h 1; simp only [cmp] at *; linarith)

/-- The time derivative of the components. -/
theorem abs_time_cmp_le {q : ℝ × E 2} (hq : q.1 ∈ J) (hC : ‖C.c q.1 q.2‖ ≤ B)
    (h0 : ∀ i, |cmp u i q| ≤ Y) (h1 : ∀ i, |dcmp u 0 i q| ≤ Y) (i : Fin 2) :
    |fderiv ℝ (cmp u i) q (1, 0)| ≤ Y * Y + M := by
  rw [time_cmp hJ hu hq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (h0 _) (h1 _) (abs_nonneg _) ((abs_nonneg _).trans (h0 0))
  · exact (abs_apply_le_norm _ _).trans (hM _ _ hC (norm_u_le h0)).1

/-- The time derivative of the space derivatives, where the function is critical in space. -/
theorem abs_time_dcmp_le {q : ℝ × E 2} (hq : q.1 ∈ J) (hC : ‖C.c q.1 q.2‖ ≤ B) {Z D : ℝ} (j i : Fin 2)
    (hD : ‖fderiv ℝ (fun q : ℝ × E 2 => C.c q.1 q.2) q (0, e j)‖ ≤ D)
    (h0 : ∀ i, |cmp u i q| ≤ Y) (h1 : ∀ i, |dcmp u 0 i q| ≤ Y) (h2 : ∀ i, |dcmp u j i q| ≤ Z)
    (hcrit : fderiv ℝ (dcmp u j i) q (0, e 0) = 0) :
    |fderiv ℝ (dcmp u j i) q (1, 0)| ≤ Z * Y + M * (D + 2 * Z) := by
  have hM' := (hM _ _ hC (norm_u_le h0)).2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM'
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans (h2 0)
  rw [time_dcmp hJ hu hq, hcrit, mul_zero, zero_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (h2 _) (h1 _) (abs_nonneg _) hZ0
  · refine (abs_apply_le_norm _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    refine mul_le_mul hM' ?_ (norm_nonneg _) hM0
    have h3 : ‖fderiv ℝ (fun q : ℝ × E 2 => u q.1 q.2) q (0, e j)‖ ≤ 2 * Z := by
      refine (norm_le_add_abs _).trans ?_
      rw [← fderiv_cmp hJ hu.smooth hq, ← fderiv_cmp hJ hu.smooth hq]
      have := h2 0
      have := h2 1
      simp only [dcmp] at *
      linarith
    rw [Prod.norm_def]
    exact max_le (by linarith) (by linarith)

end Step

/-- The a priori bounds. -/
theorem exists_apriori [ProperSpace F] {p : F × E 2 → E 2} (hp : ContDiff ℝ ∞ p) {B ε : ℝ} (hB : 0 < B)
    (hε : 0 < ε) : ∃ T₀ > 0, T₀ ≤ 1 ∧ ∀ (C : Coef F) (f : E 2 → E 2),
      (∀ t ∈ Icc (-1 : ℝ) 1, ∀ x, ‖C.c t x‖ ≤ B ∧
        ‖fderiv ℝ (fun q : ℝ × E 2 => C.c q.1 q.2) (t, x) (0, e 0)‖ ≤ B) →
      (∀ x, ‖f x‖ ≤ B ∧ ‖fderiv ℝ f x (e 0)‖ ≤ B) →
      ∀ b, 0 < b → b ≤ T₀ → ∀ u, (sys p hp C).IsSolution (Ioo (-b) b) u → u 0 = f →
        (∀ t ∈ Ioo (-b) b, ∀ x i, |u t x i - f x i| ≤ ε) ∧
        ∃ K, ∀ t ∈ Ioo (-b) b, ∀ x, ‖u t x‖ ≤ K ∧ ‖fderiv ℝ (u t) x‖ ≤ K := by
  set Y : ℝ := B + 1 with hY
  obtain ⟨M, hM0, hM⟩ := exists_bound_p hp (2 * Y)
  replace hM : ∀ c v, ‖c‖ ≤ B → ‖v‖ ≤ 2 * Y → ‖p (c, v)‖ ≤ M ∧ ‖fderiv ℝ p (c, v)‖ ≤ M :=
    fun c v hc hv => hM c v (by linarith) hv
  set k : ℝ := Y * Y + M * (B + 2 * Y) + M + 1 with hk
  have hY0 : 0 < Y := by positivity
  have hk0 : 0 < k := by positivity
  refine ⟨min 1 (min (1 / (2 * k)) (ε / k)), by positivity, min_le_left _ _, ?_⟩
  intro C f hC hf b hb hbT u hu hu0
  set J : Set ℝ := Ioo (-b) b with hJdef
  have hJ : IsOpen J := isOpen_Ioo
  have hb1 : b ≤ 1 := hbT.trans (min_le_left _ _)
  have hbk : k * b ≤ 1 / 2 := by
    have := hbT.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hbε : k * b ≤ ε := by
    have := hbT.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have h0J : (0 : ℝ) ∈ J := ⟨by linarith, hb⟩
  have hJ1 {t : ℝ} (ht : t ∈ J) : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have habs {t : ℝ} (ht : t ∈ J) : |t| < b := abs_lt.2 ht
  have hdat (j i : Fin 2) (x : E 2) : dcmp u j i (0, x) = fderiv ℝ f x (e j) i := by
    rw [← fderiv_slice_apply hJ hu.smooth h0J, hu0]
  -- values and derivatives in the direction `x₀`
  have hylt {t : ℝ} (ht : t ∈ J) : B + 1 / 2 + k * |t| ≤ Y := by
    have : k * |t| ≤ k * b := mul_le_mul_of_nonneg_left (habs ht).le hk0.le
    linarith
  have step1 := barrier (b := b) (w := Sum.elim (cmp u) (dcmp u 0)) (y := fun t => B + 1 / 2 + k * t)
    (y' := fun _ => k)
    (by
      rintro (i | i) t ht x
      · exact (contDiffAt_cmp hJ hu.smooth (q := (t, x)) ht i).differentiableAt (by simp)
      · exact (contDiffAt_dcmp hJ hu.smooth (q := (t, x)) ht 0 i).differentiableAt (by simp))
    (by
      rintro (i | i) t ht
      · exact unitPeriodic_cmp hu.periodic ht i
      · exact unitPeriodic_dcmp hJ hu.periodic ht 0 i)
    (fun t => by simpa using ((hasDerivAt_id t).const_mul k).const_add (B + 1 / 2))
    (by
      rintro (i | i) x
      · have h1 : cmp u i (0, x) = f x i := by simp [cmp, hu0]
        have := (abs_apply_le_norm (f x) i).trans (hf x).1
        simp only [Sum.elim_inl, h1]
        linarith
      · have := (abs_apply_le_norm (fderiv ℝ f x (e 0)) i).trans (hf x).2
        simp only [Sum.elim_inr, hdat]
        linarith)
    (by
      intro t ht i x h1 h2
      have h3 (i : Fin 2) : |cmp u i (t, x)| ≤ Y := (h1 (Sum.inl i) x).trans (hylt ht)
      have h4 (i : Fin 2) : |dcmp u 0 i (t, x)| ≤ Y := (h1 (Sum.inr i) x).trans (hylt ht)
      have h5 : 0 < M * (B + 2 * Y) := by positivity
      rcases i with i | i
      · refine (abs_time_cmp_le hM hJ hu (q := (t, x)) ht (hC t (hJ1 ht) x).1 h3 h4 i).trans_lt ?_
        linarith
      · refine (abs_time_dcmp_le hM hJ hu (q := (t, x)) ht (hC t (hJ1 ht) x).1 0 i
          (hC t (hJ1 ht) x).2 h3 h4 h4 (h2 (e 0))).trans_lt ?_
        linarith)
  have hv (t : ℝ) (ht : t ∈ J) (x : E 2) (i : Fin 2) : |cmp u i (t, x)| ≤ Y :=
    (step1 t ht (Sum.inl i) x).le.trans (hylt ht)
  have hd0 (t : ℝ) (ht : t ∈ J) (x : E 2) (i : Fin 2) : |dcmp u 0 i (t, x)| ≤ Y :=
    (step1 t ht (Sum.inr i) x).le.trans (hylt ht)
  refine ⟨fun t ht x i => ?_, ?_⟩
  · -- distance to the data
    have hder : ∀ s ∈ J, HasDerivWithinAt (fun s => cmp u i (s, x)) (fderiv ℝ (cmp u i) (s, x) (1, 0)) J s := by
      intro s hs
      have h1 : HasDerivAt (fun t : ℝ => (t, x)) ((1 : ℝ), (0 : E 2)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
      exact (((contDiffAt_cmp hJ hu.smooth (q := (s, x)) hs i).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt s h1).hasDerivWithinAt
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := k) hder (fun s hs => by
      rw [Real.norm_eq_abs]
      have h5 : 0 < M * (B + 2 * Y) := by positivity
      refine (abs_time_cmp_le hM hJ hu (q := (s, x)) hs (hC s (hJ1 hs) x).1 (hv s hs x) (hd0 s hs x) i).trans ?_
      linarith) (convex_Ioo _ _) h0J ht
    have h2 : cmp u i (0, x) = f x i := by simp [cmp, hu0]
    rw [h2, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h1
    refine h1.trans (le_trans ?_ hbε)
    exact mul_le_mul_of_nonneg_left (habs ht).le hk0.le
  · -- derivatives in the direction `x₁`
    obtain ⟨D, hD0, hD⟩ := exists_bound_of_periodic
      (f := fun t x => fderiv ℝ (fun q : ℝ × E 2 => C.c q.1 q.2) (t, x) (0, e 1))
      ((C.smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
      (fun t => unitPeriodic_fderiv isOpen_univ (g := fun q : ℝ × E 2 => C.c q.1 q.2)
        (fun t _ => C.periodic t) (mem_univ t) _) (-1) 1
    have hA (i : Fin 2) : ∃ A > 0, ∀ x, |dcmp u 1 i (0, x)| ≤ A := by
      obtain ⟨A, hA0, hA⟩ := exists_bound_of_periodic (f := fun _ x => dcmp u 1 i (0, x))
        (continuous_iff_continuousAt.2 fun q =>
          ContinuousAt.comp (f := fun q : ℝ × E 2 => ((0 : ℝ), q.2)) (g := dcmp u 1 i)
            (contDiffAt_dcmp hJ hu.smooth (q := (0, q.2)) h0J 1 i).continuousAt (by fun_prop))
        (fun _ => unitPeriodic_dcmp hJ hu.periodic h0J 1 i) 0 0
      exact ⟨A, hA0, fun x => hA 0 (by simp) x⟩
    obtain ⟨A₀, hA₀, hA₀'⟩ := hA 0
    obtain ⟨A₁, hA₁, hA₁'⟩ := hA 1
    set A : ℝ := A₀ + A₁ + 1 with hAdef
    have hA1 : 1 ≤ A := by linarith
    set m : ℝ := Y + M * D + 2 * M + 1 with hm
    have hm0 : 0 < m := by positivity
    have hy1 (t : ℝ) : 1 ≤ A * Real.exp (m * |t|) := by
      have h1 : (1 : ℝ) ≤ Real.exp (m * |t|) := Real.one_le_exp (by positivity)
      nlinarith
    have step2 := barrier (b := b) (w := dcmp u 1) (y := fun t => A * Real.exp (m * t))
      (y' := fun t => m * (A * Real.exp (m * t)))
      (fun i t ht x => (contDiffAt_dcmp hJ hu.smooth (q := (t, x)) ht 1 i).differentiableAt (by simp))
      (fun i t ht => unitPeriodic_dcmp hJ hu.periodic ht 1 i)
      (fun t => by
        have h1 := (((hasDerivAt_id t).const_mul m).exp).const_mul A
        simp only [id_eq, mul_one] at h1
        convert h1 using 1
        ring)
      (by
        intro i x
        simp only [mul_zero, Real.exp_zero, mul_one]
        fin_cases i
        · exact (hA₀' x).trans_lt (by linarith)
        · exact (hA₁' x).trans_lt (by linarith))
      (by
        intro t ht i x h1 h2
        refine (abs_time_dcmp_le hM hJ hu (q := (t, x)) ht (hC t (hJ1 ht) x).1 1 i
          (hD t (hJ1 ht) x) (hv t ht x) (hd0 t ht x) (fun i => h1 i x) (h2 (e 0))).trans_lt ?_
        have h3 := hy1 t
        set z := A * Real.exp (m * |t|)
        have h4 : M * D * 1 ≤ M * D * z := mul_le_mul_of_nonneg_left h3 (by positivity)
        rw [hm]
        nlinarith)
    set Z : ℝ := A * Real.exp m with hZ
    have hd1 (t : ℝ) (ht : t ∈ J) (x : E 2) (i : Fin 2) : |dcmp u 1 i (t, x)| ≤ Z := by
      refine (step2 t ht i x).le.trans ?_
      have h1 : m * |t| ≤ m := by
        have := (habs ht).le.trans hb1
        nlinarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (by linarith)
    have hZ0 : 0 < Z := by positivity
    refine ⟨2 * Y + 2 * Z, fun t ht x => ⟨?_, ?_⟩⟩
    · have := norm_u_le (q := (t, x)) (hv t ht x)
      dsimp only at this
      linarith
    · refine (norm_clm_le _).trans (add_le_add ?_ ?_)
      · refine (norm_le_add_abs _).trans ?_
        rw [fderiv_slice_apply hJ hu.smooth ht, fderiv_slice_apply hJ hu.smooth ht]
        linarith [hd0 t ht x 0, hd0 t ht x 1]
      · refine (norm_le_add_abs _).trans ?_
        rw [fderiv_slice_apply hJ hu.smooth ht, fderiv_slice_apply hJ hu.smooth ht]
        linarith [hd1 t ht x 0, hd1 t ht x 1]

end SurfaceEmbedding.CodazziSystem
