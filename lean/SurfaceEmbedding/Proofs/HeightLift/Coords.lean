-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.HeightLift.Model

@[expose] public section

/-!
# Calculus in the coordinates at a saddle

In the coordinates `(x, y)` the function is `c ± A(x) B(y)` with increasing functions `A` and `B`. A
function of `(x, y)` is an immersion along the levels if a determinant is not zero.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

/-- An increasing function that vanishes at `0`, near `0`. -/
theorem exists_mono {A : ℝ → ℝ} (hA : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ A t) (h0 : A 0 = 0)
    (hd : 0 < deriv A 0) : ∃ r > 0, ∀ r' ≤ r, StrictMonoOn A (Ioo (-r') r') ∧
      (∀ t ∈ Ioo (-r') r', 0 < deriv A t) ∧ (∀ t ∈ Ioo (-r') r', 0 < t → 0 < A t) ∧
      ∀ t ∈ Ioo (-r') r', t < 0 → A t < 0 := by
  have h1 : ContinuousAt (deriv A) 0 :=
    ((hA.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt).clm_apply continuousAt_const
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.mp (hA.and (h1.eventually_mem (Ioi_mem_nhds hd)))
  have h3 : ∀ t ∈ Ioo (-r) r, ContDiffAt ℝ ∞ A t ∧ 0 < deriv A t := fun t ht =>
    h2 (by rw [Real.dist_eq, sub_zero]; exact abs_lt.mpr ht)
  refine ⟨r, hr, fun r' hr' => ?_⟩
  have h4 : ∀ t ∈ Ioo (-r') r', t ∈ Ioo (-r) r := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hm : StrictMonoOn A (Ioo (-r') r') := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t ht =>
      (h3 t (h4 t ht)).1.continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ioo] at ht
    exact (h3 t (h4 t ht)).2
  refine ⟨hm, fun t ht => (h3 t (h4 t ht)).2, fun t ht htp => ?_, fun t ht htn => ?_⟩
  · have := hm ⟨by linarith [ht.2], by linarith [ht.2]⟩ ht htp
    rwa [h0] at this
  · have := hm ht ⟨by linarith [ht.1], by linarith [ht.1]⟩ htn
    rwa [h0] at this

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

section Coord

variable [IsManifold (𝓡 2) ∞ M] {h : M → ℝ} {c : ℝ} {s : M}
  {x y : M → ℝ} {A B : ℝ → ℝ} {σ : ℝ} {K₀ : Set M} {β : Fin 2 → ℝ → M}

theorem SadData.tendsto (D : SadData h c s x y A B σ K₀ β) :
    Tendsto (fun q => (x q, y q)) (𝓝 s) (𝓝 0) := by
  have h1 := D.xs.self_of_nhds.continuousAt.prodMk D.ys.self_of_nhds.continuousAt
  have h2 : Tendsto (fun q => (x q, y q)) (𝓝 s) (𝓝 (x s, y s)) := h1
  rwa [D.x0, D.y0] at h2

theorem SadData.inj (D : SadData h c s x y A B σ K₀ β) :
    ∀ᶠ z : M × M in 𝓝 (s, s), x z.1 = x z.2 → y z.1 = y z.2 → z.1 = z.2 := by
  obtain ⟨φ, -, hs, G, -, hG⟩ := D.chart
  have h1 := hG.and (φ.open_source.mem_nhds hs)
  filter_upwards [(continuous_fst.tendsto (s, s)).eventually h1,
    (continuous_snd.tendsto (s, s)).eventually h1] with z a b e1 e2
  refine φ.injOn a.2 b.2 ?_
  rw [← a.1, ← b.1, e1, e2]

/-- A function of `(x, y)` is an immersion along the levels if this determinant is not zero. -/
theorem SadData.nice_jac (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) (D : SadData h c s x y A B σ K₀ β) :
    ∀ᶠ q in 𝓝 s, ∀ (U : ℝ × ℝ → ℝ) (Ux Uy : ℝ),
      (∀ᶠ z in 𝓝 (x q, y q), ContDiffAt ℝ ∞ U z) →
      HasFDerivAt U (Ux • ContinuousLinearMap.fst ℝ ℝ ℝ + Uy • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (x q, y q) →
      deriv A (x q) * B (y q) * Uy - A (x q) * deriv B (y q) * Ux ≠ 0 →
      Nice h (fun _ q => U (x q, y q)) 0 q := by
  obtain ⟨φ, hφ, hs, G, hGs, hG⟩ := D.chart
  have hσσ : σ * σ = 1 := by rcases D.sgn with h | h <;> rw [h] <;> norm_num
  have hxt : Tendsto x (𝓝 s) (𝓝 0) := (continuous_fst.tendsto (0 : ℝ × ℝ)).comp D.tendsto
  have hyt : Tendsto y (𝓝 s) (𝓝 0) := (continuous_snd.tendsto (0 : ℝ × ℝ)).comp D.tendsto
  filter_upwards [D.xs.eventually_nhds, D.ys.eventually_nhds, D.height.eventually_nhds,
    hG.eventually_nhds, φ.open_source.mem_nhds hs, D.tendsto.eventually hGs.eventually_nhds,
    hxt.eventually D.As.eventually_nhds, hyt.eventually D.Bs.eventually_nhds]
    with q k1 k2 k3 k4 k5 k6 k7 k8 U Ux Uy hU hUd hdet
  set z₀ : ℝ × ℝ := (x q, y q) with hz₀
  set Θ : ℝ × ℝ → ℝ × ℝ := fun z => (A z.1 * B z.2, U z) with hΘ
  have hΘs : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ Θ z := by
    filter_upwards [hU, (continuous_fst.tendsto z₀).eventually k7,
      (continuous_snd.tendsto z₀).eventually k8] with z m1 m2 m3
    exact ((m2.comp z contDiffAt_fst).mul (m3.comp z contDiffAt_snd)).prodMk m1
  set P : ℝ × ℝ →L[ℝ] ℝ := (deriv A (x q) * B (y q)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (A (x q) * deriv B (y q)) • ContinuousLinearMap.snd ℝ ℝ ℝ with hP
  set Q : ℝ × ℝ →L[ℝ] ℝ :=
    Ux • ContinuousLinearMap.fst ℝ ℝ ℝ + Uy • ContinuousLinearMap.snd ℝ ℝ ℝ with hQ
  have hd1 : HasFDerivAt (fun z : ℝ × ℝ => A z.1 * B z.2) P z₀ := by
    have a1 : HasFDerivAt (fun z : ℝ × ℝ => A z.1)
        (deriv A (x q) • ContinuousLinearMap.fst ℝ ℝ ℝ) z₀ :=
      HasDerivAt.comp_hasFDerivAt z₀ (h₂ := A) (f := Prod.fst)
        (k7.self_of_nhds.differentiableAt (by simp)).hasDerivAt hasFDerivAt_fst
    have a2 : HasFDerivAt (fun z : ℝ × ℝ => B z.2)
        (deriv B (y q) • ContinuousLinearMap.snd ℝ ℝ ℝ) z₀ :=
      HasDerivAt.comp_hasFDerivAt z₀ (h₂ := B) (f := Prod.snd)
        (k8.self_of_nhds.differentiableAt (by simp)).hasDerivAt hasFDerivAt_snd
    convert a1.mul a2 using 1
    ext <;> simp [hP, hz₀] <;> ring
  have hinj : Function.Injective (P.prod Q).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : deriv A (x q) * B (y q) * v.1 + A (x q) * deriv B (y q) * v.2 = 0 := by
      simpa [hP] using congrArg Prod.fst hv
    have h2 : Ux * v.1 + Uy * v.2 = 0 := by simpa [hQ] using congrArg Prod.snd hv
    refine Prod.ext ((mul_eq_zero.mp (?_ : (deriv A (x q) * B (y q) * Uy -
      A (x q) * deriv B (y q) * Ux) * v.1 = 0)).resolve_left hdet)
      ((mul_eq_zero.mp (?_ : (deriv A (x q) * B (y q) * Uy -
      A (x q) * deriv B (y q) * Ux) * v.2 = 0)).resolve_left hdet)
    · linear_combination Uy * h1 - A (x q) * deriv B (y q) * h2
    · linear_combination deriv A (x q) * B (y q) * h2 - Ux * h1
  set e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveOfFinrankEq (P.prod Q).toLinearMap hinj rfl).toContinuousLinearEquiv
    with he
  have hΘd : HasFDerivAt Θ (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) z₀ := hd1.prodMk hUd
  obtain ⟨Λ, hΛ, hΛ0, -, hΛs⟩ := exists_local_inverse e hΘs hΘd
  have hzt : Tendsto (fun q => (x q, y q)) (𝓝 q) (𝓝 z₀) :=
    k1.self_of_nhds.continuousAt.prodMk k2.self_of_nhds.continuousAt
  have hsnd : Tendsto (fun z : ℝ × M => z.2) (𝓝 ((0 : ℝ), q)) (𝓝 q) := continuousAt_snd
  refine ⟨smF_const ?_, φ, hφ, k5, fun v => G (Λ.symm (σ * (v.2.1 - c), v.2.2)), ?_, ?_⟩
  · filter_upwards [k1, k2, hzt.eventually hU] with q' m1 m2 m3
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) q' (g := U) (f := fun q => (x q, y q))
      m3.contMDiffAt (m1.prodMk_space m2)
  · have hval : (fun v : ℝ × ℝ × ℝ => (σ * (v.2.1 - c), v.2.2)) (0, h q, U (x q, y q)) = Θ z₀ := by
      simp only [hΘ, k3.self_of_nhds, hz₀]
      refine Prod.ext ?_ rfl
      linear_combination (A (x q) * B (y q)) * hσσ
    have c1 : Tendsto (fun v : ℝ × ℝ × ℝ => (σ * (v.2.1 - c), v.2.2)) (𝓝 (0, h q, U (x q, y q)))
        (𝓝 (Θ z₀)) := by
      rw [← hval]
      exact Continuous.continuousAt (by fun_prop)
    have ht : Θ z₀ ∈ Λ.target := by rw [← hΛ]; exact Λ.map_source hΛ0
    have hinv : Λ.symm (Θ z₀) = z₀ := by rw [← hΛ]; exact Λ.left_inv hΛ0
    have c2 : Tendsto Λ.symm (𝓝 (Θ z₀)) (𝓝 z₀) := by
      have := (Λ.continuousAt_symm ht).tendsto
      rwa [hinv] at this
    filter_upwards [c1.eventually (Λ.open_target.mem_nhds ht), (c2.comp c1).eventually k6]
      with v m1 m2
    exact ContDiffAt.comp v (g := G) m2 (ContDiffAt.comp v (g := Λ.symm) (hΛs _ m1) (by fun_prop))
  · filter_upwards [hsnd.eventually (hzt.eventually (Λ.open_source.mem_nhds hΛ0)),
      hsnd.eventually k3, hsnd.eventually k4] with z m1 m2 m3
    have h1 : (σ * (h z.2 - c), U (x z.2, y z.2)) = Λ (x z.2, y z.2) := by
      rw [hΛ, m2]
      refine Prod.ext ?_ rfl
      simp only [hΘ]
      linear_combination (A (x z.2) * B (y z.2)) * hσσ
    rw [h1, Λ.left_inv m1, m3]

/-- The coordinates near the saddle on a small box. -/
theorem SadData.near (D : SadData h c s x y A B σ K₀ β) : ∃ r > 0, r ≤ 1 / 16 ∧
    (StrictMonoOn A (Ioo (-r) r) ∧ (∀ t ∈ Ioo (-r) r, 0 < deriv A t) ∧
      (∀ t ∈ Ioo (-r) r, 0 < t → 0 < A t) ∧ ∀ t ∈ Ioo (-r) r, t < 0 → A t < 0) ∧
    (StrictMonoOn B (Ioo (-r) r) ∧ (∀ t ∈ Ioo (-r) r, 0 < deriv B t) ∧
      (∀ t ∈ Ioo (-r) r, 0 < t → 0 < B t) ∧ ∀ t ∈ Ioo (-r) r, t < 0 → B t < 0) ∧
    ∀ r' > 0, ∀ᶠ q in 𝓝 s, x q ∈ Ioo (-r') r' ∧ y q ∈ Ioo (-r') r' := by
  obtain ⟨r₁, h1, k1⟩ := exists_mono D.As D.A0 D.Ad
  obtain ⟨r₂, h2, k2⟩ := exists_mono D.Bs D.B0 D.Bd
  refine ⟨min (1 / 16) (min r₁ r₂), lt_min (by norm_num) (lt_min h1 h2), min_le_left _ _,
    k1 _ ((min_le_right _ _).trans (min_le_left _ _)), k2 _ ((min_le_right _ _).trans (min_le_right _ _)),
    fun r' hr' => ?_⟩
  have hxt : Tendsto x (𝓝 s) (𝓝 0) := (continuous_fst.tendsto (0 : ℝ × ℝ)).comp D.tendsto
  have hyt : Tendsto y (𝓝 s) (𝓝 0) := (continuous_snd.tendsto (0 : ℝ × ℝ)).comp D.tendsto
  exact (hxt.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hr') hr')).and
    (hyt.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hr') hr'))

end Coord

/-- Signs of the coordinates on the two sides of the level. -/
theorem signs_of_pos {A B : ℝ → ℝ} {r ν x y : ℝ} (hν : ν = 1 ∨ ν = -1)
    (hA : (∀ t ∈ Ioo (-r) r, 0 < t → 0 < A t) ∧ ∀ t ∈ Ioo (-r) r, t < 0 → A t < 0) (hA0 : A 0 = 0)
    (hB : (∀ t ∈ Ioo (-r) r, 0 < t → 0 < B t) ∧ ∀ t ∈ Ioo (-r) r, t < 0 → B t < 0) (hB0 : B 0 = 0)
    (hx : x ∈ Ioo (-r) r) (hy : y ∈ Ioo (-r) r) (h : 0 < ν * (A x * B y)) :
    (0 < x ∧ 0 < ν * y ∧ 0 < A x ∧ 0 < ν * B y) ∨ (x < 0 ∧ ν * y < 0 ∧ A x < 0 ∧ ν * B y < 0) := by
  have hyν : (0 < ν * y → 0 < ν * B y) ∧ (ν * y < 0 → ν * B y < 0) ∧ (ν * y = 0 → ν * B y = 0) := by
    rcases hν with rfl | rfl
    · simp only [one_mul]
      exact ⟨hB.1 y hy, hB.2 y hy, fun h => by rw [h, hB0]⟩
    · refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
      · have := hB.2 y hy (by linarith); linarith
      · have := hB.1 y hy (by linarith); linarith
      · have h2 : y = 0 := by linarith
        rw [h2, hB0]; ring
  have h' : 0 < A x * (ν * B y) := by linarith
  rcases lt_trichotomy x 0 with h1 | h1 | h1
  · have h2 := hA.2 x hx h1
    rcases lt_trichotomy (ν * y) 0 with h3 | h3 | h3
    · exact Or.inr ⟨h1, h3, h2, hyν.2.1 h3⟩
    · rw [hyν.2.2 h3, mul_zero] at h'; exact absurd h' (lt_irrefl _)
    · nlinarith [hyν.1 h3]
  · rw [h1, hA0, zero_mul] at h'; exact absurd h' (lt_irrefl _)
  · have h2 := hA.1 x hx h1
    rcases lt_trichotomy (ν * y) 0 with h3 | h3 | h3
    · nlinarith [hyν.2.1 h3]
    · rw [hyν.2.2 h3, mul_zero] at h'; exact absurd h' (lt_irrefl _)
    · exact Or.inl ⟨h1, h3, h2, hyν.1 h3⟩

/-- Along a branch of the level one coordinate decreases as the other one grows. -/
theorem branch_anti {A B : ℝ → ℝ} {r ν x y x' y' : ℝ} (hν : ν = 1 ∨ ν = -1)
    (hA : StrictMonoOn A (Ioo (-r) r)) (hB : StrictMonoOn B (Ioo (-r) r))
    (hx : x ∈ Ioo (-r) r) (hy : y ∈ Ioo (-r) r) (hx' : x' ∈ Ioo (-r) r) (hy' : y' ∈ Ioo (-r) r)
    (hs : (0 < A x ∧ 0 < ν * B y ∧ 0 < A x' ∧ 0 < ν * B y') ∨
      (A x < 0 ∧ ν * B y < 0 ∧ A x' < 0 ∧ ν * B y' < 0))
    (h : A x * B y = A x' * B y') (hlt : x < x') : ν * y' < ν * y := by
  have h1 := hA hx hx' hlt
  have h2 : A x * (ν * B y) = A x' * (ν * B y') := by linear_combination ν * h
  have h3 : ν * B y' < ν * B y := by
    by_contra h4
    rcases hs with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · nlinarith [not_lt.mp h4]
    · nlinarith [not_lt.mp h4]
  rcases hν with rfl | rfl
  · simp only [one_mul] at h3 ⊢
    exact (hB.lt_iff_lt hy' hy).mp h3
  · have h4 : B y < B y' := by linarith
    have := (hB.lt_iff_lt hy hy').mp h4
    linarith

end SurfaceEmbedding.HeightLift
