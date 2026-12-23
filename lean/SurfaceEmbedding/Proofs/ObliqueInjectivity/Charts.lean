-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Tensors

@[expose] public section

/-!
# Maps read in charts, and small linear algebra in the plane

Derivatives of smooth maps read in a chart, the change of the chart, and norms of linear maps on `ℝ²`.
-/

namespace SurfaceEmbedding.Oblique

open Set Topology Manifold Filter
open scoped Manifold ContDiff

section Plane

theorem eq_basis (v : E 2) : v = v 0 • e 0 + v 1 • e 1 := by
  ext i
  fin_cases i <;> simp [e]

/-- The norm of a linear map on `ℝ²` is at most the sum of the norms of its columns. -/
theorem opNorm_le_columns {n : ℕ} (D : E 2 →L[ℝ] E n) : ‖D‖ ≤ ‖D (e 0)‖ + ‖D (e 1)‖ := by
  refine D.opNorm_le_bound (by positivity) fun v => ?_
  have h0 : ‖v 0‖ ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have h1 : ‖v 1‖ ≤ ‖v‖ := PiLp.norm_apply_le v 1
  calc ‖D v‖ = ‖v 0 • D (e 0) + v 1 • D (e 1)‖ := by
        conv_lhs => rw [eq_basis v, map_add, map_smul, map_smul]
    _ ≤ ‖v 0‖ * ‖D (e 0)‖ + ‖v 1‖ * ‖D (e 1)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul]
    _ ≤ ‖v‖ * ‖D (e 0)‖ + ‖v‖ * ‖D (e 1)‖ := by gcongr
    _ = (‖D (e 0)‖ + ‖D (e 1)‖) * ‖v‖ := by ring

/-- An injective linear map of the plane is bounded below. -/
theorem exists_lower_bound {A : E 2 →L[ℝ] E 2} (hA : Function.Injective A) :
    ∃ m > 0, ∀ v, m * ‖v‖ ≤ ‖A v‖ := by
  obtain ⟨K, hK, h⟩ := LinearMap.exists_antilipschitzWith A.toLinearMap
    (LinearMap.ker_eq_bot.mpr hA)
  have hK' : (0 : ℝ) < K := hK
  refine ⟨(K : ℝ)⁻¹, by positivity, fun v => ?_⟩
  have h1 := h.le_mul_dist v 0
  simp only [dist_eq_norm, map_zero, sub_zero, ContinuousLinearMap.coe_coe] at h1
  rw [inv_mul_le_iff₀ hK']
  exact h1

/-- A linear map close to one that is bounded below is injective. -/
theorem injective_of_near {A B : E 2 →L[ℝ] E 2} {m c : ℝ} (hA : ∀ v, m * ‖v‖ ≤ ‖A v‖) (hc : c < m)
    (h : ‖B - A‖ ≤ c) : Function.Injective B := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : ‖A v‖ ≤ c * ‖v‖ := by
    have h2 := (B - A).le_of_opNorm_le h v
    simpa [hv] using h2
  have h3 := (hA v).trans h1
  by_contra hne
  have : 0 < ‖v‖ := norm_pos_iff.mpr hne
  nlinarith

/-- A map whose derivative stays near a linear map that is bounded below is injective on convex
sets. -/
theorem injOn_of_fderiv_near {A : E 2 →L[ℝ] E 2} {m c : ℝ} (hA : ∀ v, m * ‖v‖ ≤ ‖A v‖) (hc : c < m)
    {S : Set (E 2)} (hS : Convex ℝ S) {g : E 2 → E 2} (hg : ∀ x ∈ S, DifferentiableAt ℝ g x)
    (h : ∀ x ∈ S, ‖fderiv ℝ g x - A‖ ≤ c) : InjOn g S := by
  intro x hx y hy hxy
  have h1 := hS.norm_image_sub_le_of_norm_fderiv_le' hg h hx hy
  rw [hxy, sub_self, zero_sub, norm_neg] at h1
  have h2 := (hA (y - x)).trans h1
  by_contra hne
  have : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  nlinarith

end Plane

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

section Read

variable {n : ℕ} {H : M → E n} {φ ψ : OpenPartialHomeomorph M (E 2)}

theorem contDiffOn_read (hH : Smooth H) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) :
    ContDiffOn ℝ ∞ (H ∘ φ.symm) φ.target :=
  contMDiffOn_iff_contDiffOn.mp (hH.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hφ))

theorem differentiableAt_read (hH : Smooth H) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) : DifferentiableAt ℝ (H ∘ φ.symm) x :=
  ((contDiffOn_read hH hφ).contDiffAt (φ.open_target.mem_nhds hx)).differentiableAt (by simp)

theorem continuousOn_fderiv_read (hH : Smooth H) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) :
    ContinuousOn (fderiv ℝ (H ∘ φ.symm)) φ.target :=
  (contDiffOn_read hH hφ).continuousOn_fderiv_of_isOpen φ.open_target (by simp)

/-- The derivative of a map read in a chart, by the chain rule. -/
theorem fderiv_read_apply (hH : Smooth H) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) (v : E 2) :
    fderiv ℝ (H ∘ φ.symm) x v = dmap H (φ.symm x) (mfderiv (𝓡 2) (𝓡 2) φ.symm x v) := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 n) H (φ.symm x) := hH.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) φ.symm x :=
    (contMDiffAt_symm_of_mem_maximalAtlas hφ hx).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp_apply x h1 h2 v
  rw [mfderiv_eq_fderiv] at h3
  exact h3

/-- If the derivative read in a chart is injective, so is the derivative. -/
theorem injective_dmap (hH : Smooth H) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M}
    (hp : p ∈ φ.source) (h : Function.Injective (fderiv ℝ (H ∘ φ.symm) (φ p))) :
    Function.Injective (dmap H p) := by
  have h1 := fderiv_read_apply hH hφ (φ.map_source hp)
  rw [φ.left_inv hp] at h1
  let B : E 2 →ₗ[ℝ] E 2 := (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p)).toLinearMap
  have h2 : ∀ v : E 2, fderiv ℝ (H ∘ φ.symm) (φ p) v = dmap H p (B v) := h1
  have hB : Function.Injective B := fun v w hvw => h (by rw [h2, h2, hvw])
  have hB' : Function.Surjective B := LinearMap.injective_iff_surjective.mp hB
  intro v w hvw
  obtain ⟨v', rfl⟩ := hB' v
  obtain ⟨w', rfl⟩ := hB' w
  rw [← h2, ← h2] at hvw
  rw [h hvw]

/-- In the preferred chart at a point the derivative is the derivative of the map read there. -/
theorem dmap_eq_fderiv (hH : Smooth H) (p : M) (v : E 2) :
    dmap H p v = fderiv ℝ (H ∘ (chartAt (E 2) p).symm) (chartAt (E 2) p p) v := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 n) H p := hH.mdifferentiableAt (by simp)
  have h2 : writtenInExtChartAt (𝓡 2) (𝓡 n) p H = H ∘ (chartAt (E 2) p).symm := by
    ext x
    simp [writtenInExtChartAt, extChartAt]
  have h3 : dmap H p v = fderivWithin ℝ (writtenInExtChartAt (𝓡 2) (𝓡 n) p H) (range (𝓡 2))
      (extChartAt (𝓡 2) p p) v := by
    rw [dmap, mfderiv, ite_eq_left h1]
    rfl
  rw [h3, h2]
  simp [extChartAt]

/-- The change of the chart is smooth on the overlap. -/
theorem contDiffOn_transition (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) :
    ContDiffOn ℝ ∞ (ψ ∘ φ.symm) (φ.symm.trans ψ).source := by
  rw [← contMDiffOn_iff_contDiffOn]
  refine (contMDiffOn_of_mem_maximalAtlas hψ).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono ?_) ?_
  · intro x hx
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hx
    exact hx.1
  · intro x hx
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hx
    exact hx.2

omit [ChartedSpace (E 2) M] in
theorem mem_transition {p : M} (hp : p ∈ φ.source) (hp' : p ∈ ψ.source) :
    φ p ∈ (φ.symm.trans ψ).source := by
  simp [φ.map_source hp, φ.left_inv hp, hp']

/-- The derivatives of one map read in two charts. -/
theorem fderiv_read_change (hH : Smooth H) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M} (hp : p ∈ φ.source) (hp' : p ∈ ψ.source) :
    fderiv ℝ (H ∘ φ.symm) (φ p) =
      (fderiv ℝ (H ∘ ψ.symm) (ψ p)).comp (fderiv ℝ (ψ ∘ φ.symm) (φ p)) := by
  have hmem := mem_transition hp hp'
  have hnhds := (φ.symm.trans ψ).open_source.mem_nhds hmem
  have h1 : H ∘ φ.symm =ᶠ[𝓝 (φ p)] (H ∘ ψ.symm) ∘ (ψ ∘ φ.symm) := by
    filter_upwards [hnhds] with x hx
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hx
    simp only [Function.comp_apply]
    rw [ψ.left_inv hx.2]
  have h2 : (ψ ∘ φ.symm) (φ p) = ψ p := by simp [φ.left_inv hp]
  have h3 : DifferentiableAt ℝ (ψ ∘ φ.symm) (φ p) :=
    ((contDiffOn_transition hφ hψ).contDiffAt hnhds).differentiableAt (by simp)
  have h4 : DifferentiableAt ℝ (H ∘ ψ.symm) ((ψ ∘ φ.symm) (φ p)) := by
    rw [h2]
    exact differentiableAt_read hH hψ (ψ.map_source hp')
  rw [h1.fderiv_eq, fderiv_comp _ h4 h3, h2]

/-- The derivative of the change of the chart is bounded near a point of the overlap. -/
theorem exists_transition_bound (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p₀ : M} (hp : p₀ ∈ φ.source) (hp' : p₀ ∈ ψ.source) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ p in 𝓝 p₀, ‖fderiv ℝ (ψ ∘ φ.symm) (φ p)‖ ≤ C := by
  have hnhds := (φ.symm.trans ψ).open_source.mem_nhds (mem_transition hp hp')
  have h1 : ContinuousAt (fun p => ‖fderiv ℝ (ψ ∘ φ.symm) (φ p)‖) p₀ :=
    (((contDiffOn_transition hφ hψ).continuousOn_fderiv_of_isOpen (φ.symm.trans ψ).open_source
      (by simp)).continuousAt hnhds).norm.comp (φ.continuousAt hp)
  refine ⟨‖fderiv ℝ (ψ ∘ φ.symm) (φ p₀)‖ + 1, by positivity, ?_⟩
  filter_upwards [h1.eventually_lt continuousAt_const (lt_add_one _)] with p hp using hp.le

end Read

end SurfaceEmbedding.Oblique
