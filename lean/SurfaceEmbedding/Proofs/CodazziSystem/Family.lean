-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CodazziSystem.Periodic

@[expose] public section

/-!
# Local solutions of the diagonal system with a parameter

The coefficients `C(δ, x)` and the data `D(C(δ, x₀, 0))` depend smoothly on a parameter `δ`. The time is `x₁`. The
size of the domain and the solution at parameter `0` depend only on the coefficients at parameter `0`.
-/

namespace SurfaceEmbedding.CodazziSystem

open Set Topology Filter
open scoped ContDiff

/-- The point with coordinates `a` and `b`. -/
noncomputable def pt (a b : ℝ) : E 2 := a • e 0 + b • e 1

@[simp] theorem pt_zero (a b : ℝ) : pt a b 0 = a := by simp [pt, e]
@[simp] theorem pt_one (a b : ℝ) : pt a b 1 = b := by simp [pt, e]

theorem pt_eta (x : E 2) : pt (x 0) (x 1) = x := (eq_smul_e_add x).symm

theorem contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ fun x : E 2 => x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- The closed square of half side `η`. -/
def square (η : ℝ) : Set (E 2) := {x | |x 0| ≤ η ∧ |x 1| ≤ η}

theorem square_subset_ball {R : ℝ} (hR : 0 < R) : square (R / 2) ⊆ Metric.ball 0 R := by
  rintro x ⟨h0, h1⟩
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' hR,
    Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]

theorem isCompact_square {R : ℝ} (hR : 0 < R) : IsCompact (square (R / 2)) := by
  refine (isCompact_closedBall (0 : E 2) R).of_isClosed_subset ?_
    ((square_subset_ball hR).trans Metric.ball_subset_closedBall)
  exact (isClosed_le (contDiff_coord 0).continuous.abs continuous_const).inter
    (isClosed_le (contDiff_coord 1).continuous.abs continuous_const)

/-- A derivative along a line. -/
theorem fderiv_eq_of_line {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {g : X → Y} {q v : X} {g' : Y} (hg : DifferentiableAt ℝ g q)
    (h : HasDerivAt (fun s : ℝ => g (q + s • v)) g' 0) : fderiv ℝ g q v = g' := by
  rw [← hg.lineDeriv_eq_fderiv]
  exact HasLineDerivAt.lineDeriv h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Good

/-- The substitution `(t, z) ↦ (φ(z₁), ψ(z₀), ψ(t))`. -/
noncomputable def subst (φ ψ : ℝ → ℝ) (q : ℝ × E 2) : ℝ × E 2 := (φ (q.2 1), pt (ψ (q.2 0)) (ψ q.1))

variable {φ ψ : ℝ → ℝ}

theorem contDiff_subst (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (subst φ ψ) :=
  (hφ.comp ((contDiff_coord 1).comp contDiff_snd)).prodMk
    (((hψ.comp ((contDiff_coord 0).comp contDiff_snd)).smul contDiff_const).add
      ((hψ.comp contDiff_fst).smul contDiff_const))

theorem fderiv_subst (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (q : ℝ × E 2) :
    fderiv ℝ (subst φ ψ) q (0, e 0) = deriv ψ (q.2 0) • (0, e 0) := by
  refine fderiv_eq_of_line ((contDiff_subst hφ hψ).differentiable (by simp) q) ?_
  have h1 : (fun s : ℝ => subst φ ψ (q + s • (0, e 0))) =
      fun s => (φ (q.2 1), ψ (q.2 0 + s) • e 0 + ψ q.1 • e 1) := by
    funext s
    simp [subst, pt, e]
  rw [h1]
  have h2 : HasDerivAt (fun s : ℝ => ψ (q.2 0 + s)) (deriv ψ (q.2 0)) 0 := by
    have h3 := ((hψ.differentiable (by simp)) (q.2 0 + 0)).hasDerivAt
    rw [add_zero] at h3
    have h4 : HasDerivAt ψ (deriv ψ (q.2 0)) (q.2 0 + 0) := by rwa [add_zero]
    exact h4.comp_const_add (q.2 0) 0
  have h5 := (hasDerivAt_const (0 : ℝ) (φ (q.2 1))).prodMk ((h2.smul_const (e 0)).add_const (ψ q.1 • e 1))
  convert h5 using 1
  simp

/-- Families of coefficients with uniform bounds, for the parameters in the range of `φ`. -/
structure Good (η B : ℝ) (V : Set (ℝ × E 2)) (C : ℝ × E 2 → F) (φ : ℝ → ℝ) : Prop where
  isOpen : IsOpen V
  smooth : ContDiffOn ℝ ∞ C V
  smooth_φ : ContDiff ℝ ∞ φ
  periodic : ∀ s, φ (s + 1) = φ s
  mem : ∀ τ, ∀ x ∈ square η, (φ τ, x) ∈ V
  bound : ∀ τ, ∀ x ∈ square η, ‖C (φ τ, x)‖ ≤ B
  bound_deriv : ∀ τ, ∀ x ∈ square η, ‖fderiv ℝ C (φ τ, x) (0, e 0)‖ ≤ B

variable {η B : ℝ} {V : Set (ℝ × E 2)} {C : ℝ × E 2 → F}

theorem subst_mem_square (hψb : ∀ s, |ψ s| ≤ η) (q : ℝ × E 2) : (subst φ ψ q).2 ∈ square η := by
  simp [subst, square, hψb]

theorem Good.subst_mem (h : Good η B V C φ) (hψb : ∀ s, |ψ s| ≤ η) (q : ℝ × E 2) : subst φ ψ q ∈ V :=
  h.mem _ _ (subst_mem_square (φ := φ) hψb q)

/-- The periodic coefficients. -/
noncomputable def Good.coef (h : Good η B V C φ) (hψ : ContDiff ℝ ∞ ψ) (hψp : ∀ s, ψ (s + 1) = ψ s)
    (hψb : ∀ s, |ψ s| ≤ η) : Coef F where
  c t z := C (subst φ ψ (t, z))
  smooth := contDiff_iff_contDiffAt.2 fun q =>
    (h.smooth.contDiffAt (h.isOpen.mem_nhds (h.subst_mem hψb q))).comp q
      (contDiff_subst h.smooth_φ hψ).contDiffAt
  periodic t z i := by
    fin_cases i <;> simp [subst, h.periodic, hψp]

variable (h : Good η B V C φ) (hψ : ContDiff ℝ ∞ ψ) (hψp : ∀ s, ψ (s + 1) = ψ s) (hψb : ∀ s, |ψ s| ≤ η)

theorem Good.norm_coef_le (t : ℝ) (z : E 2) : ‖(h.coef hψ hψp hψb).c t z‖ ≤ B :=
  h.bound _ _ (subst_mem_square (φ := φ) hψb (t, z))

theorem Good.norm_fderiv_coef_le {M : ℝ} (hM : ∀ s, |deriv ψ s| ≤ M) (q : ℝ × E 2) :
    ‖fderiv ℝ (fun q : ℝ × E 2 => (h.coef hψ hψp hψb).c q.1 q.2) q (0, e 0)‖ ≤ M * B := by
  have h1 := (h.smooth.contDiffAt (h.isOpen.mem_nhds (h.subst_mem hψb q))).differentiableAt (by simp)
  have h2 := h1.hasFDerivAt.comp q ((contDiff_subst h.smooth_φ hψ).differentiable (by simp) q).hasFDerivAt
  have h3 : fderiv ℝ (fun q : ℝ × E 2 => (h.coef hψ hψp hψb).c q.1 q.2) q = _ := h2.fderiv
  rw [h3, ContinuousLinearMap.comp_apply, fderiv_subst h.smooth_φ hψ, map_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hM _) (h.bound_deriv _ _ (subst_mem_square (φ := φ) hψb q)) (norm_nonneg _)
    ((abs_nonneg _).trans (hM 0))

end Good

/-- Solutions for all good families on the same time interval. -/
theorem exists_solution_good [ProperSpace F] (hE : HyperbolicExistence) (hU : HyperbolicUniqueness)
    (hC : HyperbolicContinuation) {p : F × E 2 → E 2} (hp : ContDiff ℝ ∞ p) {D : F → E 2} (hD : ContDiff ℝ ∞ D)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψp : ∀ s, ψ (s + 1) = ψ s) {η : ℝ} (hψb : ∀ s, |ψ s| ≤ η)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ T > 0, ∀ (V : Set (ℝ × E 2)) (C : ℝ × E 2 → F) (φ : ℝ → ℝ) (h : Good η B V C φ),
      ∃ u, (sys p hp (h.coef hψ hψp hψb)).IsSolution (Ioo (-T) T) u ∧
        (u 0 = fun z => D ((h.coef hψ hψp hψb).c 0 z)) ∧
        ∀ t ∈ Ioo (-T) T, ∀ z i, |u t z i - D ((h.coef hψ hψp hψb).c 0 z) i| ≤ ε := by
  obtain ⟨M, hM0, hM⟩ := exists_deriv_bound hψ hψp
  obtain ⟨M₁, h₁⟩ := (isCompact_closedBall (0 : F) B).exists_bound_of_continuousOn hD.continuous.continuousOn
  obtain ⟨M₂, h₂⟩ := (isCompact_closedBall (0 : F) B).exists_bound_of_continuousOn
    (hD.continuous_fderiv (by simp)).continuousOn
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (h₁ 0 (by simp [hB.le]))
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (h₂ 0 (by simp [hB.le]))
  have hMB : 0 ≤ M * B := by positivity
  have hMB₂ : 0 ≤ M₂ * (M * B) := by positivity
  obtain ⟨T, hT, hsol⟩ := exists_solution hE hU hC hp (B := B + M * B + M₁ + M₂ * (M * B)) (ε := ε)
    (by positivity) hε
  refine ⟨T, hT, fun V C φ h => ?_⟩
  set c := h.coef hψ hψp hψb with hc
  have hc1 (t : ℝ) (z : E 2) : ‖c.c t z‖ ≤ B := h.norm_coef_le hψ hψp hψb t z
  have hc2 (q : ℝ × E 2) := h.norm_fderiv_coef_le hψ hψp hψb hM q
  have hslice : ContDiff ℝ ∞ fun z : E 2 => c.c 0 z := c.smooth.comp (contDiff_const.prodMk contDiff_id)
  refine hsol c (fun z => D (c.c 0 z)) (hD.comp hslice) (fun z i => ?_) (fun t _ z => ⟨?_, ?_⟩)
    (fun z => ⟨?_, ?_⟩)
  · dsimp only
    rw [c.periodic 0 z i]
  · linarith [hc1 t z]
  · linarith [hc2 (t, z)]
  · linarith [h₁ (c.c 0 z) (by simpa using hc1 0 z)]
  · have h3 : HasFDerivAt (fun z : E 2 => c.c 0 z) _ z :=
      ((c.smooth.differentiable (by simp)) (0, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right 0 z)
    have h4 : HasFDerivAt (fun z : E 2 => D (c.c 0 z)) _ z :=
      ((hD.differentiable (by simp)) (c.c 0 z)).hasFDerivAt.comp z h3
    rw [h4.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (h₂ (c.c 0 z) (by simpa using hc1 0 z)) (hc2 (0, z)) (norm_nonneg _) hM₂)).trans ?_
    linarith

/-- Uniform estimates near parameter `0`. -/
theorem exists_good {η B : ℝ} (hK : IsCompact (square η)) {V : Set (ℝ × E 2)} (hV : IsOpen V)
    {C : ℝ × E 2 → F} (hC : ContDiffOn ℝ ∞ C V) (h0 : ∀ x ∈ square η, (0, x) ∈ V)
    (h1 : ∀ x ∈ square η, ‖C (0, x)‖ < B) (h2 : ∀ x ∈ square η, ‖fderiv ℝ C (0, x) (0, e 0)‖ < B)
    {N : Set F} (hN : IsOpen N) (h3 : ∀ x ∈ square η, C (0, x) ∈ N) :
    ∃ φ : ℝ → ℝ, Good η B V C φ ∧ (∀ τ, ∀ x ∈ square η, C (φ τ, x) ∈ N) ∧
      ∃ ρ > 0, ∀ s, |s| < ρ → φ s = s := by
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ x ∈ square η, (δ, x) ∈ V ∧ ‖C (δ, x)‖ < B ∧
      ‖fderiv ℝ C (δ, x) (0, e 0)‖ < B ∧ C (δ, x) ∈ N := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have hn := hV.mem_nhds (h0 x hx)
    have hc := hC.contDiffAt hn
    have hc' : ContinuousAt (fun q => fderiv ℝ C q (0, e 0)) (0, x) :=
      ((hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).continuousAt
    filter_upwards [hn, hc.continuousAt.norm.eventually_lt continuousAt_const (h1 x hx),
      hc'.norm.eventually_lt continuousAt_const (h2 x hx),
      hc.continuousAt.eventually_mem (hN.mem_nhds (h3 x hx))] with q a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  obtain ⟨a, ha, ha'⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨φ, hφ, hφp, hφb, ρ, hρ, hρ'⟩ := exists_periodic_id (half_pos ha)
  have hφa (τ : ℝ) : dist (φ τ) 0 < a := by
    rw [Real.dist_eq, sub_zero]
    linarith [hφb τ]
  exact ⟨φ, ⟨hV, hC, hφ, hφp, fun τ x hx => (ha' (hφa τ) x hx).1, fun τ x hx => (ha' (hφa τ) x hx).2.1.le,
    fun τ x hx => (ha' (hφa τ) x hx).2.2.1.le⟩, fun τ x hx => (ha' (hφa τ) x hx).2.2.2, ρ, hρ, hρ'⟩

end SurfaceEmbedding.CodazziSystem
