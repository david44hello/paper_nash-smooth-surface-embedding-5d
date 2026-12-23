-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Disks

@[expose] public section

/-!
# A function with prescribed transverse derivative along curves

Let `Γ` be a compact set in the plane that is near each point of a compact part `K` the zero set of a
function with nonzero `y`-derivative. Then there is a smooth function that vanishes on `Γ` and has
`y`-derivative one on `K`.
-/

namespace SurfaceEmbedding.LoopConstruction

open Set Topology Filter
open scoped ContDiff

theorem contDiff_pd {g : E 2 → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 2) : ContDiff ℝ ∞ (pd i g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem pd_add' {f k : E 2 → ℝ} {x : E 2} (hf : DifferentiableAt ℝ f x)
    (hk : DifferentiableAt ℝ k x) (i : Fin 2) : pd i (fun y => f y + k y) x = pd i f x + pd i k x := by
  simp only [pd]
  rw [fderiv_fun_add hf hk]
  simp

theorem pd_sub' {f k : E 2 → ℝ} {x : E 2} (hf : DifferentiableAt ℝ f x)
    (hk : DifferentiableAt ℝ k x) (i : Fin 2) : pd i (fun y => f y - k y) x = pd i f x - pd i k x := by
  simp only [pd]
  rw [fderiv_fun_sub hf hk]
  simp

theorem pd_mul' {f k : E 2 → ℝ} {x : E 2} (hf : DifferentiableAt ℝ f x)
    (hk : DifferentiableAt ℝ k x) (i : Fin 2) :
    pd i (fun y => f y * k y) x = f x * pd i k x + pd i f x * k x := by
  simp only [pd]
  rw [fderiv_fun_mul hf hk]
  simp [mul_comm]

/-- The second summand of `h₁ + h₂ (1 - ∂_y h₁)` does not change the derivative where `∂_y h₁ = 1`. If
`h₂` vanishes at a point, the derivative there is `1 - (1 - ∂_y h₁)(1 - ∂_y h₂)`. -/
theorem pd_combine {h₁ h₂ : E 2 → ℝ} (h1 : ContDiff ℝ ∞ h₁) (h2 : ContDiff ℝ ∞ h₂) {x : E 2}
    (h0 : h₂ x = 0) (i : Fin 2) :
    pd i (fun y => h₁ y + h₂ y * (1 - pd i h₁ y)) x = 1 - (1 - pd i h₁ x) * (1 - pd i h₂ x) := by
  have d1 : DifferentiableAt ℝ h₁ x := (h1.differentiable (by simp)) x
  have d2 : DifferentiableAt ℝ h₂ x := (h2.differentiable (by simp)) x
  have d3 : DifferentiableAt ℝ (fun y => 1 - pd i h₁ y) x :=
    ((contDiff_const.sub (contDiff_pd h1 i)).differentiable (by simp)) x
  rw [pd_add' d1 (d2.fun_mul d3), pd_mul' d2 d3, h0]
  ring

/-- The gluing of local functions. -/
theorem exists_transverse_function {Γ K D : Set (E 2)} (hK : IsCompact K) (hKΓ : K ⊆ Γ) (hD : IsOpen D)
    (hKD : K ⊆ D) (hloc : ∀ q ∈ K, ∃ f : E 2 → ℝ, (∀ᶠ x in 𝓝 q, ContDiffAt ℝ ∞ f x) ∧ (∀ᶠ x in 𝓝 q, x ∈ Γ → f x = 0) ∧
      pd 1 f q ≠ 0) :
    ∃ g : E 2 → ℝ, ContDiff ℝ ∞ g ∧ (∀ x ∉ D, g x = 0) ∧ (∀ x ∈ Γ, g x = 0) ∧
      ∀ x ∈ K, pd 1 g x = 1 := by
  refine hK.induction_on (p := fun K' => ∃ g : E 2 → ℝ, ContDiff ℝ ∞ g ∧ (∀ x ∉ D, g x = 0) ∧
    (∀ x ∈ Γ, g x = 0) ∧ ∀ x ∈ K' ∩ Γ, pd 1 g x = 1) ?_ ?_ ?_ ?_ |>.imp fun g hg =>
      ⟨hg.1, hg.2.1, hg.2.2.1, fun x hx => hg.2.2.2 x ⟨hx, hKΓ hx⟩⟩
  · exact ⟨fun _ => 0, contDiff_const, fun _ _ => rfl, fun _ _ => rfl, by simp⟩
  · rintro s t hst ⟨g, h1, h2, h3, h4⟩
    exact ⟨g, h1, h2, h3, fun x hx => h4 x ⟨hst hx.1, hx.2⟩⟩
  · rintro s t ⟨g₁, h1, h2, h3, h4⟩ ⟨g₂, k1, k2, k3, k4⟩
    refine ⟨fun y => g₁ y + g₂ y * (1 - pd 1 g₁ y),
      h1.add (k1.mul (contDiff_const.sub (contDiff_pd h1 1))), fun x hx => ?_, fun x hx => ?_, ?_⟩
    · simp [h2 x hx, k2 x hx]
    · simp [h3 x hx, k3 x hx]
    · rintro x ⟨hx | hx, hxΓ⟩
      · rw [pd_combine h1 k1 (k3 x hxΓ), h4 x ⟨hx, hxΓ⟩]
        ring
      · rw [pd_combine h1 k1 (k3 x hxΓ), k4 x ⟨hx, hxΓ⟩]
        ring
  · intro q hq
    obtain ⟨f, hf, hf0, hf1⟩ := hloc q hq
    have hpf : ∀ᶠ x in 𝓝 q, ContDiffAt ℝ ∞ (pd 1 f) x := hf.mono fun x hx =>
      (hx.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    let k : E 2 → ℝ := fun x => f x * (pd 1 f x)⁻¹
    have e1 : ∀ᶠ x in 𝓝 q, ContDiffAt ℝ ∞ k x := by
      filter_upwards [hf.and hpf, hpf.self_of_nhds.continuousAt.eventually_ne hf1] with x hx hx'
      exact hx.1.mul (hx.2.inv hx')
    have e2 : ∀ᶠ x in 𝓝 q, x ∈ Γ → k x = 0 ∧ pd 1 k x = 1 := by
      filter_upwards [hf0, hf, hpf,
        hpf.self_of_nhds.continuousAt.eventually_ne hf1] with x hx hx1 hx2 hx3 hxΓ
      have h0 := hx hxΓ
      refine ⟨by simp [k, h0], ?_⟩
      change pd 1 (fun y => f y * (pd 1 f y)⁻¹) x = 1
      have h4 : DifferentiableAt ℝ (fun y => (pd 1 f y)⁻¹) x := (hx2.inv hx3).differentiableAt (by simp)
      rw [pd_mul' (hx1.differentiableAt (by simp)) h4, h0, zero_mul, zero_add, mul_inv_cancel₀ hx3]
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((e1.and e2).and (hD.mem_nhds (hKD hq)))
    let χ : ContDiffBump q := ⟨r / 3, r / 2, by positivity, by linarith⟩
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds q (show 0 < r / 3 by positivity)),
      fun x => χ x * k x, ?_, ?_, ?_, ?_⟩
    · rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ Metric.closedBall q r
      · exact χ.contDiff.contDiffAt.mul (hball hx).1.1
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        have h1 : r / 2 ≤ dist y q := by
          have : r < dist y q := not_le.1 hy
          linarith
        rw [χ.zero_of_le_dist h1, zero_mul]
    · intro x hx
      by_cases hx' : x ∈ Metric.closedBall q r
      · exact absurd (hball hx').2 hx
      · have h1 : r / 2 ≤ dist x q := by
          have : r < dist x q := not_le.1 hx'
          linarith
        change χ x * k x = 0
        rw [χ.zero_of_le_dist h1, zero_mul]
    · intro x hxΓ
      by_cases hx' : x ∈ Metric.closedBall q r
      · change χ x * k x = 0
        rw [((hball hx').1.2 hxΓ).1, mul_zero]
      · have h1 : r / 2 ≤ dist x q := by
          have : r < dist x q := not_le.1 hx'
          linarith
        change χ x * k x = 0
        rw [χ.zero_of_le_dist h1, zero_mul]
    · rintro x ⟨hx, hxΓ⟩
      have hx' : x ∈ Metric.closedBall q r :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx)
      have h1 : (fun y => χ y * k y) =ᶠ[𝓝 x] k := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
      have h2 : pd 1 (fun y => χ y * k y) x = pd 1 k x := by simp only [pd, h1.fderiv_eq]
      rw [h2]
      exact ((hball hx').1.2 hxΓ).2

/-- Let `S ⊆ Γ ∪ S` be a compact boundary with a neighbourhood `W₀` in which `Γ` is a curve transverse to
`∂_y` away from `S`. There are a smaller neighbourhood `W` and a function that vanishes off the open set
`D` and on `Γ ∩ W`, with `y`-derivative one on `Γ` off `W`. -/
theorem exists_turn_function {Γ S D W₀ : Set (E 2)} (hΓ : IsCompact Γ) (hS : IsCompact S)
    (hD : IsOpen D) (hDS : IsCompact (D ∪ S)) (hΓD : Γ ⊆ D ∪ S) (hW₀ : IsOpen W₀) (hSW : S ⊆ W₀)
    (hloc : ∀ q ∈ Γ ∩ D ∩ W₀, ∃ f : E 2 → ℝ, (∀ᶠ x in 𝓝 q, ContDiffAt ℝ ∞ f x) ∧ (∀ᶠ x in 𝓝 q, x ∈ Γ → f x = 0) ∧
      pd 1 f q ≠ 0) :
    ∃ (W : Set (E 2)) (h : E 2 → ℝ), IsOpen W ∧ S ⊆ W ∧ W ⊆ W₀ ∧ ContDiff ℝ ∞ h ∧ (∀ x ∉ D, h x = 0) ∧
      (∀ x ∈ Γ ∩ W, h x = 0) ∧ ∀ x ∈ Γ \ W, pd 1 h x = 1 := by
  obtain ⟨W₂, hW₂, hSW₂, hW₂'⟩ := normal_exists_closure_subset hS.isClosed hW₀ hSW
  obtain ⟨W₁, hW₁, hSW₁, hW₁'⟩ := normal_exists_closure_subset hS.isClosed hW₂ hSW₂
  have hsub : ∀ x ∈ Γ, x ∉ W₁ → x ∈ D := fun x hx hxW =>
    (hΓD hx).resolve_right fun hxS => hxW (hSW₁ hxS)
  obtain ⟨g, hg, hgD, hgΓ, hg1⟩ := exists_transverse_function (Γ := Γ) (K := (Γ ∩ closure W₂) \ W₁)
    ((hΓ.inter_right isClosed_closure).diff hW₁) (fun x hx => hx.1.1) hD
    (fun x hx => hsub x hx.1.1 hx.2)
    (fun q hq => hloc q ⟨⟨hq.1.1, hsub q hq.1.1 hq.2⟩, hW₂' hq.1.2⟩)
  have hcl : IsClosed (closure W₁ ∪ Dᶜ) := isClosed_closure.union hD.isClosed_compl
  have hcl' : IsClosed ((D ∪ S) \ W₂) := (hDS.diff hW₂).isClosed
  have hdj : Disjoint (closure W₁ ∪ Dᶜ) ((D ∪ S) \ W₂) := by
    rw [disjoint_left]
    rintro x (hx | hx) hx'
    · exact hx'.2 (hW₁' hx)
    · exact hx'.2 (hSW₂ (hx'.1.resolve_left hx))
  obtain ⟨χ, hχ, hχr, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞)) hcl hcl' hdj
  let y : E 2 → ℝ := fun x => x 1
  have hy : ContDiff ℝ ∞ y := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hy1 : ∀ x, pd 1 y x = 1 := by
    intro x
    have h1 : HasFDerivAt y (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    rw [pd, h1.fderiv]
    simp [e]
  let u : E 2 → ℝ := fun x => χ x * y x
  have hu : ContDiff ℝ ∞ u := hχ.mul hy
  have hu1 : ∀ x ∈ (D ∪ S) \ W₂, pd 1 u x = 1 := by
    intro x hx
    have h1 : χ x = 1 := (hχ1 x).1 hx
    have h2 : IsLocalMax χ x := Eventually.of_forall fun z => by
      rw [h1]
      exact (hχr (mem_range_self z)).2
    have h3 : pd 1 χ x = 0 := by rw [pd, h2.fderiv_eq_zero]; rfl
    change pd 1 (fun x => χ x * y x) x = 1
    rw [pd_mul' (hχ.differentiable (by simp) x) (hy.differentiable (by simp) x), h1, h3, hy1]
    ring
  have hu0 : ∀ x ∈ closure W₁ ∪ Dᶜ, u x = 0 := fun x hx => by
    change χ x * y x = 0
    rw [(hχ0 x).1 hx, zero_mul]
  refine ⟨W₁, fun x => u x + g x * (1 - pd 1 u x), hW₁, hSW₁,
    subset_closure.trans (hW₁'.trans (subset_closure.trans hW₂')),
    hu.add (hg.mul (contDiff_const.sub (contDiff_pd hu 1))), ?_, ?_, ?_⟩
  · intro x hx
    simp [hu0 x (Or.inr hx), hgD x hx]
  · rintro x ⟨hx, hxW⟩
    simp [hu0 x (Or.inl (subset_closure hxW)), hgΓ x hx]
  · rintro x ⟨hx, hxW⟩
    rw [pd_combine hu hg (hgΓ x hx)]
    by_cases hx2 : x ∈ closure W₂
    · rw [hg1 x ⟨⟨hx, hx2⟩, hxW⟩]
      ring
    · rw [hu1 x ⟨hΓD hx, fun h => hx2 (subset_closure h)⟩]
      ring

end SurfaceEmbedding.LoopConstruction
