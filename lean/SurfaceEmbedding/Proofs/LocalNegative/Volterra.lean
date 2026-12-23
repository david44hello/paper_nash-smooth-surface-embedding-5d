-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# Linear equations on the unit interval with a parameter

The equation `y' = a(t) y`, `y(0) = y₀`, is solved as a fixed point in the space of continuous paths. For small
coefficients the solution is an analytic function of the coefficient path. A smooth function of `(t, q)` gives a
smooth function of `q` with values in the space of paths. So the solution is a smooth function of parameters.
-/

namespace SurfaceEmbedding.LocalNegative

open Set Topology Filter
open scoped ContDiff

/-- The unit interval as a type. -/
abbrev I01 := ↥(Icc (0 : ℝ) 1)

section Curve

variable {Q W : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {φ : ℝ × Q → W} {O : Set (ℝ × Q)} {U : Set Q} {q : Q}

open Classical in
/-- The path `t ↦ φ (t, q)` on the unit interval. -/
noncomputable def curve (φ : ℝ × Q → W) (q : Q) : C(I01, W) :=
  if h : Continuous fun t : I01 => φ (t, q) then ⟨_, h⟩ else 0

omit [NormedSpace ℝ Q] [NormedSpace ℝ W] in
lemma continuous_slice (hφ : ContinuousOn φ O) (hq : ∀ t ∈ Icc (0 : ℝ) 1, (t, q) ∈ O) :
    Continuous fun t : I01 => φ (t, q) :=
  hφ.comp_continuous (by fun_prop) fun t => hq t t.2

omit [NormedSpace ℝ Q] [NormedSpace ℝ W] in
lemma curve_apply (hφ : ContinuousOn φ O) (hq : ∀ t ∈ Icc (0 : ℝ) 1, (t, q) ∈ O) (t : I01) :
    curve φ q t = φ (t, q) := by
  rw [curve, dite_eq_left (continuous_slice hφ hq)]
  rfl

/-- A path of linear maps as a linear map into the space of paths. -/
noncomputable def swapL : C(I01, Q →L[ℝ] W) →L[ℝ] Q →L[ℝ] C(I01, W) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (a : C(I01, Q →L[ℝ] W)) (v : Q) =>
        (⟨fun t => a t v, by have := a.continuous; fun_prop⟩ : C(I01, W)))
      (fun a b v => by ext t; simp) (fun c a v => by ext t; simp)
      (fun a v w => by ext t; simp) (fun c a v => by ext t; simp)) 1 (by
    intro a v
    rw [one_mul, ContinuousMap.norm_le _ (by positivity)]
    intro t
    exact ((a t).le_opNorm v).trans (by gcongr; exact a.norm_coe_le_norm t))

@[simp] lemma swapL_apply (a : C(I01, Q →L[ℝ] W)) (v : Q) (t : I01) : swapL a v t = a t v := rfl

/-- The partial derivative in the parameter. -/
noncomputable def parD (φ : ℝ × Q → W) (z : ℝ × Q) : Q →L[ℝ] W :=
  (fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ ℝ Q)

lemma hasFDerivAt_parD (hO : IsOpen O) (hφ : ContDiffOn ℝ 1 φ O) {t : ℝ} (h : (t, q) ∈ O) :
    HasFDerivAt (fun q => φ (t, q)) (parD φ (t, q)) q := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ (t, q)) (t, q) :=
    ((hφ.contDiffAt (hO.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
  exact h1.comp q (hasFDerivAt_prodMk_right t q)

lemma contDiffOn_parD {n : WithTop ℕ∞} (hO : IsOpen O) (hφ : ContDiffOn ℝ (n + 1) φ O) :
    ContDiffOn ℝ n (parD φ) O :=
  (hφ.fderiv_of_isOpen hO le_rfl).clm_comp contDiffOn_const

lemma hasFDerivAt_curve (hO : IsOpen O) (hφ : ContDiffOn ℝ 1 φ O) (hU : IsOpen U)
    (hUO : ∀ q ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (t, q) ∈ O) (hq : q ∈ U) :
    HasFDerivAt (curve φ) (swapL (curve (parD φ) q)) q := by
  have hφ' : ContinuousOn (parD φ) O := (contDiffOn_parD (n := 0) hO (by simpa using hφ)).continuousOn
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have h1 : ∀ᶠ q' in 𝓝 q, ∀ t ∈ Icc (0 : ℝ) 1, ‖parD φ (t, q') - parD φ (t, q)‖ < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h2 : ContinuousAt (fun z : Q × ℝ => ‖parD φ (z.2, z.1) - parD φ (z.2, q)‖) (q, t) := by
      have h3 : ContinuousAt (parD φ) (t, q) := hφ'.continuousAt (hO.mem_nhds (hUO q hq t ht))
      have h4 : ContinuousAt (fun z : Q × ℝ => parD φ (z.2, z.1)) (q, t) :=
        ContinuousAt.comp (f := fun z : Q × ℝ => (z.2, z.1)) (x := (q, t)) h3 (by fun_prop)
      have h5 : ContinuousAt (fun z : Q × ℝ => parD φ (z.2, q)) (q, t) :=
        ContinuousAt.comp (f := fun z : Q × ℝ => (z.2, q)) (x := (q, t)) h3 (by fun_prop)
      exact (h4.sub h5).norm
    exact h2.eventually_lt continuousAt_const (by simpa using hε)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (hU.mem_nhds hq))
  filter_upwards [Metric.ball_mem_nhds q hρ] with q' hq'
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  have h2 := (convex_ball q ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun q => φ (t, q)) (f' := fun q => parD φ (t, q)) (φ := parD φ (t, q)) (C := ε)
    (fun x hx => (hasFDerivAt_parD hO hφ (hUO x (hball x hx).2 t t.2)).hasFDerivWithinAt)
    (fun x hx => ((hball x hx).1 t t.2).le) (Metric.mem_ball_self hρ) hq'
  simpa [curve_apply hφ.continuousOn (hUO q' (hball q' hq').2), curve_apply hφ.continuousOn (hUO q hq),
    curve_apply hφ' (hUO q hq)] using h2

lemma contDiffOn_curve_nat (hO : IsOpen O) (hU : IsOpen U)
    (hUO : ∀ q ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (t, q) ∈ O) (n : ℕ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {φ : ℝ × Q → W},
      ContDiffOn ℝ ∞ φ O → ContDiffOn ℝ n (curve φ) U := by
  induction n with
  | zero =>
    intro W _ _ φ hφ
    refine contDiffOn_zero.2 fun q hq => ?_
    exact (hasFDerivAt_curve hO (hφ.of_le (by simp)) hU hUO hq).continuousAt.continuousWithinAt
  | succ n ih =>
    intro W _ _ φ hφ
    have hd := fun q hq => hasFDerivAt_curve hO (hφ.of_le (by simp)) hU hUO (q := q) hq
    push_cast
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun q hq => (hd q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have h1 : ContDiffOn ℝ n (curve (parD φ)) U := ih (contDiffOn_parD hO (by simpa using hφ))
    exact (ContDiff.comp_contDiffOn (g := ⇑(swapL (Q := Q) (W := W))) (by fun_prop) h1).congr
      fun q hq => (hd q hq).fderiv

/-- A smooth function of `(t, q)` is a smooth function of `q` with values in the space of paths. -/
theorem contDiffOn_curve (hO : IsOpen O) (hU : IsOpen U)
    (hUO : ∀ q ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (t, q) ∈ O) (hφ : ContDiffOn ℝ ∞ φ O) :
    ContDiffOn ℝ ∞ (curve φ) U :=
  contDiffOn_infty.2 fun n => contDiffOn_curve_nat hO hU hUO n hφ

end Curve

section Volterra

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The extension of a path to the real line, constant outside the interval. -/
noncomputable def ext01 (u : C(I01, V)) : ℝ → V := IccExtend zero_le_one u

omit [NormedSpace ℝ V] in
lemma continuous_ext01 (u : C(I01, V)) : Continuous (ext01 u) := u.continuous.Icc_extend'

omit [NormedSpace ℝ V] in
lemma ext01_coe (u : C(I01, V)) (t : I01) : ext01 u t = u t := IccExtend_val _ _ _

omit [NormedSpace ℝ V] in
lemma ext01_of_mem (u : C(I01, V)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ext01 u t = u ⟨t, ht⟩ :=
  IccExtend_of_mem _ _ ht

omit [NormedSpace ℝ V] in
lemma norm_ext01_le (u : C(I01, V)) (t : ℝ) : ‖ext01 u t‖ ≤ ‖u‖ := u.norm_coe_le_norm _

omit [NormedSpace ℝ V] in
lemma intervalIntegrable_ext01 (u : C(I01, V)) (a b : ℝ) :
    IntervalIntegrable (ext01 u) MeasureTheory.volume a b :=
  (continuous_ext01 u).intervalIntegrable a b

/-- The integral of a path from `0`. -/
noncomputable def volterra : C(I01, V) →L[ℝ] C(I01, V) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun t => ∫ s in (0 : ℝ)..t, ext01 u s,
        (intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_ext01 u a b) 0).comp
          continuous_subtype_val⟩
      map_add' := fun u v => by
        ext t
        exact intervalIntegral.integral_add (intervalIntegrable_ext01 u _ _)
          (intervalIntegrable_ext01 v _ _)
      map_smul' := fun c u => by
        ext t
        exact intervalIntegral.integral_smul c _ } 1 (by
    intro u
    rw [one_mul, ContinuousMap.norm_le _ (by positivity)]
    intro t
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ‖u‖) fun s _ => norm_ext01_le u s).trans ?_
    rw [sub_zero, abs_of_nonneg t.2.1]
    exact mul_le_of_le_one_right (norm_nonneg u) t.2.2)

lemma volterra_apply (u : C(I01, V)) (t : I01) : volterra u t = ∫ s in (0 : ℝ)..t, ext01 u s := rfl

lemma norm_volterra_le (u : C(I01, V)) : ‖volterra u‖ ≤ ‖u‖ := by
  have h := (volterra (V := V)).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) u
  rwa [one_mul] at h

/-- A path with a given derivative is the integral of the derivative. -/
lemma eq_const_add_volterra [CompleteSpace V] {z : ℝ → V} {u g : C(I01, V)} (hu : ∀ t : I01, u t = z t)
    (hz : ContinuousOn z (Icc 0 1))
    (hd : ∀ t (ht : t ∈ Ioo (0 : ℝ) 1), HasDerivAt z (g ⟨t, Ioo_subset_Icc_self ht⟩) t) :
    u = ContinuousMap.const _ (z 0) + volterra g := by
  ext t
  have h1 : ∫ s in (0 : ℝ)..t, ext01 g s = z t - z 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1
      (hz.mono (Icc_subset_Icc_right t.2.2)) (fun s hs => ?_) (intervalIntegrable_ext01 g _ _)
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le t.2.2⟩
    rw [ext01_of_mem g (Ioo_subset_Icc_self hs')]
    exact hd s hs'
  rw [hu]
  change z t = z 0 + ∫ s in (0 : ℝ)..t, ext01 g s
  rw [h1]
  abel

lemma hasDerivAt_const_add_volterra [CompleteSpace V] (c : V) (g : C(I01, V)) (t : ℝ) :
    HasDerivAt (fun t => c + ∫ s in (0 : ℝ)..t, ext01 g s) (ext01 g t) t :=
  ((continuous_ext01 g).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add c

/-- The pointwise action of a path of operators on a path. -/
noncomputable def mulL : C(I01, V →L[ℝ] V) →L[ℝ] C(I01, V) →L[ℝ] C(I01, V) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (a : C(I01, V →L[ℝ] V)) (u : C(I01, V)) =>
        (⟨fun t => a t (u t), by have := a.continuous; have := u.continuous; fun_prop⟩ : C(I01, V)))
      (fun a b v => by ext t; simp) (fun c a v => by ext t; simp)
      (fun a v w => by ext t; simp) (fun c a v => by ext t; simp)) 1 (by
    intro a u
    rw [one_mul, ContinuousMap.norm_le _ (by positivity)]
    intro t
    exact ((a t).le_opNorm (u t)).trans
      (mul_le_mul (a.norm_coe_le_norm t) (u.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg a)))

@[simp] lemma mulL_apply (a : C(I01, V →L[ℝ] V)) (u : C(I01, V)) (t : I01) :
    mulL a u t = a t (u t) := rfl

lemma norm_mulL_le (a : C(I01, V →L[ℝ] V)) (u : C(I01, V)) : ‖mulL a u‖ ≤ ‖a‖ * ‖u‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  exact ((a t).le_opNorm (u t)).trans
    (mul_le_mul (a.norm_coe_le_norm t) (u.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg a))

/-- The integral operator of the linear equation with coefficients `a`. -/
noncomputable def volt (a : C(I01, V →L[ℝ] V)) : C(I01, V) →L[ℝ] C(I01, V) := volterra.comp (mulL a)

lemma volt_apply (a : C(I01, V →L[ℝ] V)) (u : C(I01, V)) : volt a u = volterra (mulL a u) := rfl

lemma norm_volt_apply_le (a : C(I01, V →L[ℝ] V)) (u : C(I01, V)) : ‖volt a u‖ ≤ ‖a‖ * ‖u‖ :=
  (norm_volterra_le _).trans (norm_mulL_le a u)

lemma norm_volt_le (a : C(I01, V →L[ℝ] V)) : ‖volt a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) (norm_volt_apply_le a)

lemma eq_zero_of_eq_volt {a : C(I01, V →L[ℝ] V)} (ha : ‖a‖ ≤ 1 / 2) {u : C(I01, V)}
    (hu : u = volt a u) : u = 0 := by
  have h1 := norm_volt_apply_le a u
  rw [← hu] at h1
  have h2 : ‖u‖ ≤ 1 / 2 * ‖u‖ := h1.trans (by gcongr)
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg u])

/-- The solution of `y' = a y`, `y(0) = y₀`, for small coefficients. -/
noncomputable def solve (a : C(I01, V →L[ℝ] V)) (y₀ : V) : C(I01, V) :=
  Ring.inverse (1 - volt a) (ContinuousMap.const _ y₀)

variable [CompleteSpace V]

lemma isUnit_one_sub_volt {a : C(I01, V →L[ℝ] V)} (ha : ‖a‖ ≤ 1 / 2) : IsUnit (1 - volt a) :=
  have h : ‖volt a‖ < 1 := (norm_volt_le a).trans_lt (by linarith)
  isUnit_one_sub_of_norm_lt_one (R := C(I01, V) →L[ℝ] C(I01, V)) h

lemma solve_eq {a : C(I01, V →L[ℝ] V)} (ha : ‖a‖ ≤ 1 / 2) (y₀ : V) :
    solve a y₀ = ContinuousMap.const _ y₀ + volt a (solve a y₀) := by
  have h1 : (1 - volt a) (solve a y₀) = ContinuousMap.const _ y₀ := by
    have h2 := Ring.mul_inverse_cancel _ (isUnit_one_sub_volt ha)
    exact congrArg (fun T : C(I01, V) →L[ℝ] C(I01, V) => T (ContinuousMap.const _ y₀)) h2
  rw [← h1]
  change _ = (solve a y₀ - volt a (solve a y₀)) + _
  abel

lemma norm_solve_le {a : C(I01, V →L[ℝ] V)} (ha : ‖a‖ ≤ 1 / 2) (y₀ : V) :
    ‖solve a y₀‖ ≤ 2 * ‖y₀‖ := by
  have h1 := norm_add_le (ContinuousMap.const I01 y₀) (volt a (solve a y₀))
  rw [← solve_eq ha y₀] at h1
  have h2 := norm_volt_apply_le a (solve a y₀)
  have h3 : ‖a‖ * ‖solve a y₀‖ ≤ 1 / 2 * ‖solve a y₀‖ := by gcongr
  have h4 : ‖ContinuousMap.const I01 y₀‖ ≤ ‖y₀‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl
  linarith

lemma norm_solve_sub_le {a : C(I01, V →L[ℝ] V)} (ha : ‖a‖ ≤ 1 / 2) (y₀ : V) (t : I01) :
    ‖solve a y₀ t - y₀‖ ≤ 2 * ‖a‖ * ‖y₀‖ := by
  have h1 : solve a y₀ t - y₀ = volt a (solve a y₀) t := by
    conv_lhs => rw [solve_eq ha y₀]
    simp
  rw [h1]
  calc _ ≤ ‖volt a (solve a y₀)‖ := ContinuousMap.norm_coe_le_norm _ t
    _ ≤ ‖a‖ * ‖solve a y₀‖ := norm_volt_apply_le a _
    _ ≤ ‖a‖ * (2 * ‖y₀‖) := by gcongr; exact norm_solve_le ha y₀
    _ = _ := by ring

lemma contDiffOn_solve {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {U : Set Q}
    {a : Q → C(I01, V →L[ℝ] V)} (ha : ContDiffOn ℝ ∞ a U) (hU : ∀ q ∈ U, ‖a q‖ ≤ 1 / 2) (y₀ : V) :
    ContDiffOn ℝ ∞ (fun q => solve (a q) y₀) U := by
  have h1 : ContDiffOn ℝ ∞ (fun q => 1 - volt (a q)) U :=
    contDiffOn_const.sub (contDiffOn_const.clm_comp
      (ContDiff.comp_contDiffOn (g := ⇑(mulL (V := V))) (by fun_prop) ha))
  have h2 : ContDiffOn ℝ ∞ (fun q => Ring.inverse (1 - volt (a q))) U := by
    intro q hq
    obtain ⟨T, hT⟩ := isUnit_one_sub_volt (hU q hq)
    have h3 := contDiffAt_ringInverse ℝ (n := ∞) (R := C(I01, V) →L[ℝ] C(I01, V)) T
    rw [hT] at h3
    exact h3.comp_contDiffWithinAt q (h1 q hq)
  exact h2.clm_apply contDiffOn_const

end Volterra

end SurfaceEmbedding.LocalNegative
