-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All
public import SurfaceEmbedding.Proofs.LocalNegative.Volterra

@[expose] public section

/-!
# Total linear systems on a disk with a parameter

The system `∂ᵥF = Ω(δ, x)(v) F`, `F(0) = y₀`, with a coefficient form `Ω` that satisfies the compatibility
condition, has a solution on a small disk that is smooth in position and parameter. The solution is
constructed along the rays from the centre.
-/

namespace SurfaceEmbedding.LocalNegative

open Set Topology Filter
open scoped ContDiff

section Unique

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A function that vanishes at the centre and whose derivative is bounded by its value is zero. -/
lemma eq_zero_of_norm_fderiv_le {Z : E 2 → W} {Z' : E 2 → E 2 →L[ℝ] W} {r C : ℝ} (h0 : Z 0 = 0)
    (hd : ∀ x ∈ Metric.ball (0 : E 2) r, HasFDerivAt Z (Z' x) x)
    (hb : ∀ x ∈ Metric.ball (0 : E 2) r, ‖Z' x‖ ≤ C * ‖Z x‖) :
    ∀ x ∈ Metric.ball (0 : E 2) r, Z x = 0 := by
  intro x hx
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ Metric.ball (0 : E 2) r := by
    intro t ht
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hx
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => Z (t • x)) (Z' (t • x) x) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => t • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    exact (hd _ (hmem t ht)).comp_hasDerivAt t h1
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun t : ℝ => Z (t • x))
    (f' := fun t => Z' (t • x) x) (K := C * ‖x‖) (a := 0) (b := 1)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simpa using h0)
    (fun t ht => ?_) 1 (by simp)
  · simpa using h
  · calc ‖Z' (t • x) x‖ ≤ ‖Z' (t • x)‖ * ‖x‖ := (Z' (t • x)).le_opNorm x
      _ ≤ C * ‖Z (t • x)‖ * ‖x‖ := by
          gcongr
          exact hb _ (hmem t (Ico_subset_Icc_self ht))
      _ = _ := by ring

end Unique

section Radial

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set ℝ} {r C : ℝ}
  {Ω : ℝ × E 2 → E 2 →L[ℝ] V →L[ℝ] V}

/-- The coefficients of the equation along the rays, as a function of the time and of the pair of the
parameter and the end point. -/
noncomputable def radial (Ω : ℝ × E 2 → E 2 →L[ℝ] V →L[ℝ] V) (z : ℝ × (ℝ × E 2)) : V →L[ℝ] V :=
  Ω (z.2.1, z.1 • z.2.2) z.2.2

/-- The domain of the coefficients along the rays. -/
def rayDom (S : Set ℝ) (r : ℝ) : Set (ℝ × (ℝ × E 2)) :=
  (fun z : ℝ × (ℝ × E 2) => (z.2.1, z.1 • z.2.2)) ⁻¹' (S ×ˢ Metric.ball 0 r)

lemma isOpen_rayDom (hS : IsOpen S) : IsOpen (rayDom S r) :=
  (hS.prod Metric.isOpen_ball).preimage (by fun_prop)

lemma smul_mem_ball {x : E 2} (hx : x ∈ Metric.ball (0 : E 2) r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • x ∈ Metric.ball (0 : E 2) r := by
  rw [mem_ball_zero_iff] at hx ⊢
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hx

lemma mem_rayDom {q : ℝ × E 2} (hq : q ∈ S ×ˢ Metric.ball 0 r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t, q) ∈ rayDom S r := ⟨hq.1, smul_mem_ball hq.2 ht⟩

lemma contDiffOn_radial (hΩ : ContDiffOn ℝ ∞ Ω (S ×ˢ Metric.ball 0 r)) :
    ContDiffOn ℝ ∞ (radial Ω) (rayDom S r) := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × (ℝ × E 2) => (z.2.1, z.1 • z.2.2) := by fun_prop
  have h2 : ContDiff ℝ ∞ fun z : ℝ × (ℝ × E 2) => z.2.2 := by fun_prop
  exact (hΩ.comp h1.contDiffOn fun z hz => hz).clm_apply h2.contDiffOn

lemma parD_radial (hS : IsOpen S) (hΩ : ContDiffOn ℝ ∞ Ω (S ×ˢ Metric.ball 0 r)) {t δ : ℝ} {x : E 2}
    (h : (t, (δ, x)) ∈ rayDom S r) (v : E 2) :
    parD (radial Ω) (t, (δ, x)) (0, v) = t • parD Ω (δ, t • x) v x + Ω (δ, t • x) v := by
  have h1 := hasFDerivAt_parD (isOpen_rayDom hS) ((contDiffOn_radial hΩ).of_le (by simp)) h
  have h2 : HasFDerivAt Ω (fderiv ℝ Ω (δ, t • x)) (δ, t • x) :=
    ((hΩ.contDiffAt ((hS.prod Metric.isOpen_ball).mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
  let Λ : ℝ × E 2 →L[ℝ] ℝ × E 2 :=
    (ContinuousLinearMap.fst ℝ ℝ (E 2)).prod (t • ContinuousLinearMap.snd ℝ ℝ (E 2))
  have h3 : HasFDerivAt (fun q : ℝ × E 2 => Ω (q.1, t • q.2)) ((fderiv ℝ Ω (δ, t • x)).comp Λ) (δ, x) :=
    HasFDerivAt.comp (g := Ω) (f := fun q : ℝ × E 2 => (q.1, t • q.2)) (δ, x) h2 Λ.hasFDerivAt
  have h4 := h3.clm_apply (ContinuousLinearMap.snd ℝ ℝ (E 2)).hasFDerivAt
  have h5 := congrArg (fun T : ℝ × E 2 →L[ℝ] V →L[ℝ] V => T (0, v)) (h1.unique h4)
  have h6 : ((0 : ℝ), t • v) = t • ((0 : ℝ), v) := by simp
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_snd'] at h5
  rw [h5]
  have h7 : Λ (0, v) = t • ((0 : ℝ), v) := by simp [Λ]
  rw [h7, map_smul]
  simp [parD, add_comm]

lemma norm_curve_radial_le (hΩ : ContDiffOn ℝ ∞ Ω (S ×ˢ Metric.ball 0 r))
    (hC : ∀ δ ∈ S, ∀ y ∈ Metric.ball (0 : E 2) r, ‖Ω (δ, y)‖ ≤ C) {q : ℝ × E 2}
    (hq : q ∈ S ×ˢ Metric.ball 0 r) : ‖curve (radial Ω) q‖ ≤ C * ‖q.2‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg (Ω (q.1, q.2))).trans (hC q.1 hq.1 q.2 hq.2)
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [curve_apply (contDiffOn_radial hΩ).continuousOn (fun t ht => mem_rayDom hq ht)]
  exact ((Ω (q.1, (t : ℝ) • q.2)).le_opNorm q.2).trans
    (by gcongr; exact hC _ hq.1 _ (smul_mem_ball hq.2 t.2))

/-- The compatibility condition of the system. -/
def Flat (Ω : ℝ × E 2 → E 2 →L[ℝ] V →L[ℝ] V) (z : ℝ × E 2) : Prop :=
  ∀ (u v : E 2) (y : V), parD Ω z u v y + Ω z v (Ω z u y) = parD Ω z v u y + Ω z u (Ω z v y)

variable [CompleteSpace V]

/-- The end point of the unit interval. -/
def one01 : I01 := ⟨1, zero_le_one, le_rfl⟩

lemma coe_one01 : ((one01 : I01) : ℝ) = 1 := rfl

/-- The solution along the rays. -/
noncomputable def raySol (Ω : ℝ × E 2 → E 2 →L[ℝ] V →L[ℝ] V) (y₀ : V) (q : ℝ × E 2) : C(I01, V) :=
  solve (curve (radial Ω) q) y₀

/-- The derivative of the solution along the rays in the direction `v` is `t Ω(δ, t x)(v) y(t)`. -/
lemma fderiv_raySol (hS : IsOpen S) (hΩ : ContDiffOn ℝ ∞ Ω (S ×ˢ Metric.ball 0 r))
    (hC : ∀ δ ∈ S, ∀ y ∈ Metric.ball (0 : E 2) r, ‖Ω (δ, y)‖ ≤ C) (hC0 : 0 ≤ C) (hCr : C * r ≤ 1 / 2)
    (hflat : ∀ z ∈ S ×ˢ Metric.ball (0 : E 2) r, Flat Ω z) (y₀ : V) {δ : ℝ} {x : E 2}
    (hq : (δ, x) ∈ S ×ˢ Metric.ball (0 : E 2) r) (v : E 2) (t : I01) :
    fderiv ℝ (raySol Ω y₀) (δ, x) (0, v) t =
      (t : ℝ) • Ω (δ, (t : ℝ) • x) v (raySol Ω y₀ (δ, x) t) := by
  have hUo : IsOpen (S ×ˢ Metric.ball (0 : E 2) r) := hS.prod Metric.isOpen_ball
  have hUO : ∀ q ∈ S ×ˢ Metric.ball (0 : E 2) r, ∀ t ∈ Icc (0 : ℝ) 1, (t, q) ∈ rayDom S r :=
    fun q hq t ht => mem_rayDom hq ht
  have hrad := contDiffOn_radial hΩ
  have hsmall : ∀ q ∈ S ×ˢ Metric.ball (0 : E 2) r, ‖curve (radial Ω) q‖ ≤ 1 / 2 := by
    intro q hq
    refine (norm_curve_radial_le hΩ hC hq).trans (le_trans ?_ hCr)
    have := (mem_ball_zero_iff.1 hq.2).le
    gcongr
  have hsol : ContDiffOn ℝ ∞ (raySol Ω y₀) (S ×ˢ Metric.ball (0 : E 2) r) :=
    contDiffOn_solve (contDiffOn_curve (isOpen_rayDom hS) hUo hUO hrad) hsmall y₀
  set y := raySol Ω y₀ (δ, x) with hy
  set a := curve (radial Ω) (δ, x) with ha
  set D := fderiv ℝ (raySol Ω y₀) (δ, x) with hD
  have hDd : HasFDerivAt (raySol Ω y₀) D (δ, x) :=
    ((hsol.contDiffAt (hUo.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hAd := hasFDerivAt_curve (isOpen_rayDom hS) (hrad.of_le (by simp)) hUo hUO hq
  set A := swapL (curve (parD (radial Ω)) (δ, x)) with hA
  -- the differentiated integral equation
  have h1 : D (0, v) = volterra (mulL (A (0, v)) y + mulL a (D (0, v))) := by
    have h2 : HasFDerivAt (fun q => mulL (curve (radial Ω) q)) (mulL.comp A) (δ, x) :=
      HasFDerivAt.comp (g := ⇑(mulL (V := V))) (f := curve (radial Ω)) (δ, x)
        (mulL (V := V)).hasFDerivAt hAd
    have h3 := ((volterra (V := V)).hasFDerivAt.comp (δ, x) (h2.clm_apply hDd)).const_add
      (ContinuousMap.const I01 y₀)
    have h4 : raySol Ω y₀ =ᶠ[𝓝 (δ, x)] fun q => ContinuousMap.const I01 y₀ +
        (volterra ∘ fun q => mulL (curve (radial Ω) q) (raySol Ω y₀ q)) q := by
      filter_upwards [hUo.mem_nhds hq] with q hq
      exact solve_eq (hsmall q hq) y₀
    have h5 := congrArg (fun T : ℝ × E 2 →L[ℝ] C(I01, V) => T (0, v))
      (hDd.unique (h3.congr_of_eventuallyEq h4))
    refine h5.trans ?_
    change volterra (mulL a (D (0, v)) + mulL (A (0, v)) y) = _
    rw [add_comm]
  -- the candidate
  have hslice : ∀ t ∈ Icc (0 : ℝ) 1, (δ, t • x) ∈ S ×ˢ Metric.ball (0 : E 2) r :=
    fun t ht => ⟨hq.1, smul_mem_ball hq.2 ht⟩
  have hΩt : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Ω (δ, t • x)) (parD Ω (δ, t • x) x) t := by
    intro t ht
    have h2 := hasFDerivAt_parD hUo (hΩ.of_le (by simp)) (hslice t ht)
    have h3 : HasDerivAt (fun t : ℝ => t • x) x t := by simpa using (hasDerivAt_id t).smul_const x
    exact HasFDerivAt.comp_hasDerivAt (l := fun y => Ω (δ, y)) (f := fun t : ℝ => t • x) t h2 h3
  let Y : ℝ → V := fun t => y₀ + ∫ s in (0 : ℝ)..t, ext01 (mulL a y) s
  have hYd : ∀ t, HasDerivAt Y (ext01 (mulL a y) t) t :=
    hasDerivAt_const_add_volterra y₀ (mulL a y)
  have hYy : ∀ t : I01, y t = Y t := by
    intro t
    have h2 : y = _ := solve_eq (hsmall _ hq) y₀
    conv_lhs => rw [h2]
    rfl
  let z : ℝ → V := fun t => t • Ω (δ, t • x) v (Y t)
  have hzd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (t • (Ω (δ, t • x) v (ext01 (mulL a y) t) +
      parD Ω (δ, t • x) x v (Y t)) + Ω (δ, t • x) v (Y t)) t := by
    intro t ht
    have h2 : HasDerivAt (fun t : ℝ => Ω (δ, t • x) v) (parD Ω (δ, t • x) x v) t := by
      simpa using (hΩt t ht).clm_apply (hasDerivAt_const t v)
    refine ((hasDerivAt_id' t).fun_smul (h2.clm_apply (hYd t))).congr_deriv ?_
    rw [one_smul, add_comm (parD Ω (δ, t • x) x v (Y t))]
  have hzc : ContinuousOn z (Icc 0 1) := fun t ht => (hzd t ht).continuousAt.continuousWithinAt
  let ζ : C(I01, V) := ⟨fun t => z t, hzc.comp_continuous continuous_subtype_val fun t => t.2⟩
  have hatt : ∀ t : I01, a t = Ω (δ, (t : ℝ) • x) x := fun t =>
    curve_apply hrad.continuousOn (hUO _ hq) t
  have hAt : ∀ t : I01, A (0, v) t = (t : ℝ) • parD Ω (δ, (t : ℝ) • x) v x + Ω (δ, (t : ℝ) • x) v := by
    intro t
    rw [hA, swapL_apply, curve_apply (contDiffOn_parD (n := ∞) (isOpen_rayDom hS)
      (by simpa using hrad)).continuousOn (hUO _ hq)]
    exact parD_radial hS hΩ (hUO _ hq t t.2) v
  have h6 : ζ = volterra (mulL (A (0, v)) y + mulL a ζ) := by
    have h7 := eq_const_add_volterra (z := z) (u := ζ) (g := mulL (A (0, v)) y + mulL a ζ)
      (fun t => rfl) hzc (fun t ht => ?_)
    · have h8 : z 0 = 0 := zero_smul _ _
      rw [h8] at h7
      exact h7.trans (zero_add _)
    · have ht' := Ioo_subset_Icc_self ht
      convert hzd t ht' using 1
      have h8 := hflat _ (hslice t ht') x v (y ⟨t, ht'⟩)
      rw [ext01_of_mem _ ht', ContinuousMap.add_apply, mulL_apply, mulL_apply, mulL_apply, hAt, hatt]
      change (t • parD Ω (δ, t • x) v x + Ω (δ, t • x) v) (y ⟨t, ht'⟩) +
        Ω (δ, t • x) x (t • Ω (δ, t • x) v (Y t)) = _
      rw [← hYy ⟨t, ht'⟩]
      simp only [add_apply, smul_apply, map_smul]
      rw [add_comm (Ω (δ, t • x) v _) (parD Ω (δ, t • x) x v _), h8, smul_add]
      abel
  have h9 : D (0, v) - ζ = 0 := by
    refine eq_zero_of_eq_volt (hsmall _ hq) ?_
    rw [map_sub, volt_apply, volt_apply]
    conv_lhs => rw [h1, h6]
    rw [map_add, map_add]
    abel
  rw [sub_eq_zero.1 h9, hYy]
  rfl

/-- **Total linear systems.** A compatible linear system has a solution on a small disk, smooth in position
and parameter and close to the initial value. -/
theorem exists_total_solution (hS : IsOpen S) (hr : 0 < r)
    (hΩ : ContDiffOn ℝ ∞ Ω (S ×ˢ Metric.ball 0 r))
    (hC : ∀ δ ∈ S, ∀ y ∈ Metric.ball (0 : E 2) r, ‖Ω (δ, y)‖ ≤ C) (hC0 : 0 ≤ C) (hCr : C * r ≤ 1 / 2)
    (hflat : ∀ z ∈ S ×ˢ Metric.ball (0 : E 2) r, Flat Ω z) (y₀ : V) :
    ∃ F : ℝ → E 2 → V, ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => F q.1 q.2) (S ×ˢ Metric.ball 0 r) ∧
      ∀ δ ∈ S, F δ 0 = y₀ ∧ ∀ x ∈ Metric.ball (0 : E 2) r,
        HasFDerivAt (F δ) ((Ω (δ, x)).flip (F δ x)) x ∧ ‖F δ x - y₀‖ ≤ 2 * (C * r) * ‖y₀‖ := by
  have hUo : IsOpen (S ×ˢ Metric.ball (0 : E 2) r) := hS.prod Metric.isOpen_ball
  have hnorm : ∀ q ∈ S ×ˢ Metric.ball (0 : E 2) r, ‖curve (radial Ω) q‖ ≤ C * r := by
    intro q hq
    refine (norm_curve_radial_le hΩ hC hq).trans ?_
    have := (mem_ball_zero_iff.1 hq.2).le
    gcongr
  have hsol : ContDiffOn ℝ ∞ (raySol Ω y₀) (S ×ˢ Metric.ball (0 : E 2) r) :=
    contDiffOn_solve (contDiffOn_curve (isOpen_rayDom hS) hUo (fun q hq t ht => mem_rayDom hq ht)
      (contDiffOn_radial hΩ)) (fun q hq => (hnorm q hq).trans hCr) y₀
  let ev : C(I01, V) →L[ℝ] V := ContinuousMap.evalCLM ℝ one01
  refine ⟨fun δ x => ev (raySol Ω y₀ (δ, x)),
    ContDiff.comp_contDiffOn (g := ⇑ev) (by fun_prop) hsol, fun δ hδ => ⟨?_, fun x hx => ⟨?_, ?_⟩⟩⟩
  · have hq : (δ, (0 : E 2)) ∈ S ×ˢ Metric.ball (0 : E 2) r := ⟨hδ, Metric.mem_ball_self hr⟩
    have h1 := norm_curve_radial_le hΩ hC hq
    have h2 := norm_solve_sub_le ((hnorm _ hq).trans hCr) y₀ one01
    have h3 : ‖curve (radial Ω) (δ, (0 : E 2))‖ = 0 :=
      le_antisymm (by simpa using h1) (norm_nonneg _)
    rw [h3] at h2
    simp only [mul_zero, zero_mul] at h2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  · have hq : (δ, x) ∈ S ×ˢ Metric.ball (0 : E 2) r := ⟨hδ, hx⟩
    have h1 : HasFDerivAt (raySol Ω y₀) (fderiv ℝ (raySol Ω y₀) (δ, x)) (δ, x) :=
      ((hsol.contDiffAt (hUo.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun x => raySol Ω y₀ (δ, x)) _ x :=
      h1.comp x (hasFDerivAt_prodMk_right δ x)
    have h3 : HasFDerivAt (fun x => ev (raySol Ω y₀ (δ, x))) _ x :=
      HasFDerivAt.comp (g := ⇑ev) x ev.hasFDerivAt h2
    refine h3.congr_fderiv ?_
    ext v
    have h4 := fderiv_raySol hS hΩ hC hC0 hCr hflat y₀ hq v one01
    rw [coe_one01, one_smul, one_smul] at h4
    exact h4
  · have h1 : ‖curve (radial Ω) (δ, x)‖ ≤ C * r := hnorm (δ, x) ⟨hδ, hx⟩
    have h2 := norm_solve_sub_le (h1.trans hCr) y₀ one01
    refine le_trans h2 ?_
    gcongr

end Radial

end SurfaceEmbedding.LocalNegative
