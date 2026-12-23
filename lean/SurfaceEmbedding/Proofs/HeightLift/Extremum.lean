-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.HeightLift.SaddleTwo

@[expose] public section

/-!
# The lift at a minimum or maximum

Near a definite critical point the level is this point, and the nearby levels on one side are
star-shaped curves in the chart.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- Near a definite critical point the function grows along the rays. -/
theorem radial_pos {H : E 2 → ℝ} {x₀ : E 2} {σ : ℝ} (hH : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ H x)
    (hd : fderiv ℝ H x₀ = 0) (hpos : ∀ v, v ≠ 0 → 0 < σ * fderiv ℝ (fderiv ℝ H) x₀ v v) :
    ∃ r > 0, ∀ v, ‖v‖ < r → v ≠ 0 → DifferentiableAt ℝ H (x₀ + v) ∧ 0 < σ * fderiv ℝ H (x₀ + v) v := by
  set D := fderiv ℝ (fderiv ℝ H) x₀ with hD
  obtain ⟨κ, hκ, hκv⟩ : ∃ κ > 0, ∀ v, κ * ‖v‖ ^ 2 ≤ σ * D v v := by
    have hc : Continuous fun v : E 2 => σ * D v v :=
      continuous_const.mul (D.continuous.clm_apply continuous_id)
    have hne : (Metric.sphere (0 : E 2) 1).Nonempty := ⟨e 0, by simp [e]⟩
    obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : E 2) 1).exists_isMinOn hne hc.continuousOn
    have hw0 : w ≠ 0 := by
      rintro rfl; simp at hw
    refine ⟨σ * D w w, hpos w hw0, fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h1 : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E 2) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne']
      have h2 : σ * D w w ≤ σ * D (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin h1
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at h2
      have h3 : σ * D v v = ‖v‖ ^ 2 * (σ * (‖v‖⁻¹ * (‖v‖⁻¹ * D v v))) := by field_simp
      rw [h3, mul_comm]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h1 := ((hH.self_of_nhds.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.isLittleO.def (show 0 < κ / (2 * (|σ| + 1)) by positivity)
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.mp (h2.and hH)
  refine ⟨r, hr, fun v hv hv0 => ?_⟩
  obtain ⟨h4, h5⟩ := h3 (y := x₀ + v) (by simpa [dist_eq_norm] using hv)
  refine ⟨h5.differentiableAt (by simp), ?_⟩
  rw [hd, sub_zero, add_sub_cancel_left] at h4
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have h6 : |fderiv ℝ H (x₀ + v) v - D v v| ≤ κ / (2 * (|σ| + 1)) * ‖v‖ * ‖v‖ := by
    have := (fderiv ℝ H (x₀ + v) - D v).le_of_opNorm_le h4 v
    simpa using this
  have h7 : |σ| * |fderiv ℝ H (x₀ + v) v - D v v| ≤ κ / 2 * ‖v‖ ^ 2 := by
    have h8 : |σ| * (κ / (2 * (|σ| + 1)) * ‖v‖ * ‖v‖) ≤ κ / 2 * ‖v‖ ^ 2 := by
      have h9 : |σ| / (|σ| + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have h10 : |σ| * (κ / (2 * (|σ| + 1)) * ‖v‖ * ‖v‖) = (|σ| / (|σ| + 1)) * (κ / 2 * ‖v‖ ^ 2) := by
        field_simp
      rw [h10]
      exact mul_le_of_le_one_left (by positivity) h9
    exact (mul_le_mul_of_nonneg_left h6 (abs_nonneg σ)).trans h8
  rw [← abs_mul] at h7
  have h11 := (abs_le.mp h7).1
  have h12 := hκv v
  have h13 : 0 < κ / 2 * ‖v‖ ^ 2 := by positivity
  linarith [mul_sub σ (fderiv ℝ H (x₀ + v) v) (D v v)]

/-- Along a ray the function is strictly monotone. -/
theorem radial_mono {H : E 2 → ℝ} {x₀ : E 2} {σ r : ℝ}
    (hr : ∀ v, ‖v‖ < r → v ≠ 0 → DifferentiableAt ℝ H (x₀ + v) ∧ 0 < σ * fderiv ℝ H (x₀ + v) v)
    {v : E 2} (hv0 : v ≠ 0) (hv : ‖v‖ < r) {k : ℝ} (hk : 1 < k) (hkv : ‖k • v‖ < r) :
    σ * H (x₀ + v) < σ * H (x₀ + k • v) := by
  have hsub : ∀ τ ∈ Icc (1 : ℝ) k, ‖τ • v‖ < r ∧ τ • v ≠ 0 := by
    intro τ hτ
    have h0 : 0 < τ := by linarith [hτ.1]
    refine ⟨?_, smul_ne_zero h0.ne' hv0⟩
    refine lt_of_le_of_lt ?_ hkv
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg v)
  have hder : ∀ τ ∈ Icc (1 : ℝ) k, HasDerivAt (fun τ : ℝ => σ * H (x₀ + τ • v))
      (σ * fderiv ℝ H (x₀ + τ • v) v) τ := by
    intro τ hτ
    obtain ⟨h1, h2⟩ := hsub τ hτ
    have h3 : HasDerivAt (fun τ : ℝ => x₀ + τ • v) v τ := by
      have := ((hasDerivAt_id τ).smul_const v).const_add x₀
      rw [one_smul] at this
      exact this
    exact ((hr _ h1 h2).1.hasFDerivAt.comp_hasDerivAt τ h3).const_mul σ
  have hm : StrictMonoOn (fun τ : ℝ => σ * H (x₀ + τ • v)) (Icc 1 k) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun τ hτ => (hder τ hτ).continuousAt.continuousWithinAt) fun τ hτ => ?_
    rw [interior_Icc] at hτ
    have hτ' : τ ∈ Icc (1 : ℝ) k := ⟨hτ.1.le, hτ.2.le⟩
    rw [(hder τ hτ').deriv]
    obtain ⟨h1, h2⟩ := hsub τ hτ'
    have h3 := (hr _ h1 h2).2
    rw [map_smul, smul_eq_mul] at h3
    have h0 : 0 < τ := by linarith [hτ.1]
    by_contra h4
    nlinarith [not_lt.mp h4]
  have := hm ⟨le_rfl, hk.le⟩ ⟨hk.le, le_rfl⟩ hk
  simpa only [one_smul] using this

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] {h : M → ℝ} {m : M}

/-- The singular part at a definite critical point. It is also isolated in its level. -/
theorem singPart_definite (hm : IsMorse h) (hd : dfun h m = 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hpos : ∀ v, v ≠ 0 → 0 < σ * fderiv ℝ (fderiv ℝ (h ∘ (chartAt (E 2) m).symm))
      (chartAt (E 2) m m) v v) :
    SingPart h (h m) {m} ∧ ∀ᶠ q in 𝓝 m, h q = h m → q = m := by
  have hh := hm.1
  set φ := chartAt (E 2) m with hφd
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas m
  have hms : m ∈ φ.source := mem_chart_source _ m
  have hT : φ m ∈ φ.target := φ.map_source hms
  have hH : ∀ᶠ x in 𝓝 (φ m), ContDiffAt ℝ ∞ (h ∘ φ.symm) x := by
    filter_upwards [φ.open_target.mem_nhds hT] with x hx
    exact (ContMDiffAt.comp x (hh _) ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds hx))).contDiffAt
  obtain ⟨r, hr, hrad⟩ := radial_pos hH ((fderiv_chart_eq hh m).trans hd) hpos
  set w : M → E 2 := fun q => φ q - φ m with hw
  have hwt : Tendsto w (𝓝 m) (𝓝 0) := by
    have h1 : ContinuousAt w m := (φ.continuousAt hms).sub continuousAt_const
    have h2 : w m = 0 := sub_self _
    have h3 := h1.tendsto
    rwa [h2] at h3
  set P : M → Prop := fun q => q ∈ φ.source ∧ ‖w q‖ < r ∧ φ q ∈ φ.target with hP
  have hPm : ∀ᶠ q in 𝓝 m, P q := by
    have h1 : ∀ᶠ q in 𝓝 m, ‖w q‖ < r := by
      have := hwt.norm
      rw [norm_zero] at this
      exact this.eventually_mem (Iio_mem_nhds hr)
    filter_upwards [φ.open_source.mem_nhds hms, h1] with q a b using ⟨a, b, φ.map_source a⟩
  have hhw : ∀ q, P q → h q = (h ∘ φ.symm) (φ m + w q) := fun q hq => by
    simp [hw, φ.left_inv hq.1]
  have hw0 : ∀ q, P q → w q = 0 → q = m := fun q hq h0 =>
    φ.injOn hq.1 hms (sub_eq_zero.mp h0)
  have hφs : ∀ q ∈ φ.source, ContMDiffAt (𝓡 2) (𝓡 2) ∞ φ q := fun q hq =>
    (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hq)
  -- the function is not constant along rays, so the point is isolated in its level
  have hiso : ∀ q, P q → w q ≠ 0 → σ * h m < σ * h q := by
    intro q hq hq0
    have hc : ContinuousOn (fun τ : ℝ => σ * (h ∘ φ.symm) (φ m + τ • w q)) (Icc 0 1) := by
      intro τ hτ
      refine ContinuousAt.continuousWithinAt (continuousAt_const.mul ?_)
      have h1 : ContinuousAt (h ∘ φ.symm) (φ m + τ • w q) := by
        by_cases h2 : τ • w q = 0
        · rw [h2, add_zero]; exact hH.self_of_nhds.continuousAt
        · refine (hrad _ ?_ h2).1.continuousAt
          rw [norm_smul, Real.norm_of_nonneg hτ.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt hq.2.1
      exact ContinuousAt.comp (g := h ∘ φ.symm) (f := fun τ : ℝ => φ m + τ • w q) h1 (by fun_prop)
    have hm' : StrictMonoOn (fun τ : ℝ => σ * (h ∘ φ.symm) (φ m + τ • w q)) (Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc fun τ hτ => ?_
      rw [interior_Icc] at hτ
      have h2 : τ • w q ≠ 0 := smul_ne_zero hτ.1.ne' hq0
      have h3 : ‖τ • w q‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg hτ.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2.le).trans_lt hq.2.1
      obtain ⟨h4, h5⟩ := hrad _ h3 h2
      have h6 : HasDerivAt (fun τ : ℝ => φ m + τ • w q) (w q) τ := by
        have := ((hasDerivAt_id τ).smul_const (w q)).const_add (φ m)
        rw [one_smul] at this
        exact this
      have h9 : HasDerivAt (fun τ : ℝ => σ * (h ∘ φ.symm) (φ m + τ • w q))
          (σ * fderiv ℝ (h ∘ φ.symm) (φ m + τ • w q) (w q)) τ :=
        (h4.hasFDerivAt.comp_hasDerivAt τ h6).const_mul σ
      rw [h9.deriv]
      rw [map_smul, smul_eq_mul] at h5
      by_contra h7
      nlinarith [not_lt.mp h7, hτ.1]
    have h8 := hm' (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1) one_pos
    simp only [zero_smul, add_zero, one_smul] at h8
    rw [← hhw q hq] at h8
    simpa [φ.left_inv hms] using h8
  have hlev : ∀ᶠ q in 𝓝 m, h q = h m → q = m := by
    filter_upwards [hPm] with q hq he
    by_contra hne
    have := hiso q hq fun h0 => hne (hw0 q hq h0)
    rw [he] at this
    exact lt_irrefl _ this
  refine ⟨?_, hlev⟩
  set X : M → ℝ × ℝ × ℝ := fun q => (w q 0, 0, w q 1) with hX
  have hXs : ∀ q, P q → ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ X q := by
    intro q hq
    have h1 : ContDiff ℝ ∞ fun v : E 2 => (((v - φ m) 0, 0, (v - φ m) 1) : ℝ × ℝ × ℝ) := by fun_prop
    exact ContMDiffAt.comp (I' := 𝓡 2) q
      (g := fun v : E 2 => (((v - φ m) 0, 0, (v - φ m) 1) : ℝ × ℝ × ℝ)) (f := φ)
      h1.contDiffAt.contMDiffAt (hφs q hq.1)
  have hXsm : ∀ᶠ q in 𝓝 m, SmF (fun _ => X) 0 q := by
    filter_upwards [hPm.eventually_nhds] with q hq using smF_const (hq.mono hXs)
  have hwm : w m = 0 := sub_self _
  have hXm : X m = 0 := by simp [hX, hwm]
  have hproj : ∀ q, projA 0 (X q) = (w q 0, w q 1) := fun q => by simp [projA, hX]
  have hproj0 : ∀ q, w q ≠ 0 → projA 0 (X q) ≠ 0 := by
    intro q h1 h2
    rw [hproj] at h2
    refine h1 ?_
    ext i; fin_cases i
    · exact congrArg Prod.fst h2
    · exact congrArg Prod.snd h2
  have hside : ∀ s' : ℝ, SideOK h (h m) s' {m} X := by
    intro s'
    have hne : ∀ q, P q → 0 < s' * (h q - h m) → w q ≠ 0 := by
      intro q hq h1 h0
      rw [hw0 q hq h0, sub_self, mul_zero] at h1
      exact lt_irrefl _ h1
    refine Or.inl ⟨0, ?_, sideData_of hh (m := m) ?_ ?_ ?_ ?_ ?_⟩
    · intro p hp
      rw [mem_singleton_iff] at hp
      rw [hp]
      filter_upwards [hPm] with q hq h1 using hproj0 q (hne q hq h1)
    · exact fun p hp hpm => absurd hp hpm
    · exact fun p hp _ _ hpm => absurd hp hpm
    · filter_upwards [hPm, hXsm] with q hq hsm h1
      have hq0 := hne q hq h1
      have hpq := hproj0 q hq0
      refine nice_of_injective hh hφ hq.1
        (hsm.comp_smooth (f := fun v => nrm (projA 0 v)) (eventually_contDiffAt_nrm_projA hpq)) ?_
      intro v hv1 hv2
      -- the angle has derivative zero only in the radial direction
      set f : E 2 → ℝ × ℝ := fun z => ((z - φ m) 0, (z - φ m) 1) with hf
      have hfq : f (φ q) = projA 0 (X q) := (hproj q).symm
      have hev : ((fun _ : ℝ => fun q => nrm (projA 0 (X q))) 0 ∘ φ.symm) =ᶠ[𝓝 (φ q)] fun z => nrm (f z) := by
        filter_upwards [φ.open_target.mem_nhds hq.2.2] with z hz
        simp only [Function.comp_apply, hproj, hw, hf, φ.right_inv hz]
      rw [hev.fderiv_eq] at hv2
      have hfd : HasFDerivAt f ((EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).prod
          (EuclideanSpace.proj 1 : E 2 →L[ℝ] ℝ)) (φ q) := by
        have a0 : HasFDerivAt (fun z : E 2 => (z - φ m) 0) (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ) (φ q) := by
          have := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub_const (φ m 0) (x := φ q)
          exact this
        have a1 : HasFDerivAt (fun z : E 2 => (z - φ m) 1) (EuclideanSpace.proj 1 : E 2 →L[ℝ] ℝ) (φ q) := by
          have := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.sub_const (φ m 1) (x := φ q)
          exact this
        exact a0.prodMk a1
      set ρ : ℝ × ℝ → ℝ := fun u => √(u.1 ^ 2 + u.2 ^ 2) with hρ
      have hfq0 : f (φ q) ≠ 0 := by rw [hfq]; exact hpq
      have hρpos : 0 < ρ (f (φ q)) := Real.sqrt_pos.mpr (sq_add_sq_pos hfq0)
      have hρd : DifferentiableAt ℝ ρ (f (φ q)) :=
        (ContDiffAt.sqrt (n := ∞) (f := fun u : ℝ × ℝ => u.1 ^ 2 + u.2 ^ 2) (by fun_prop)
          (sq_add_sq_pos hfq0).ne').differentiableAt (by simp)
      have hnd : DifferentiableAt ℝ (fun z => nrm (f z)) (φ q) :=
        ((contDiffAt_nrm hfq0).differentiableAt (by simp)).comp (φ q) hfd.differentiableAt
      have hρd' : DifferentiableAt ℝ (fun z => ρ (f z)) (φ q) := hρd.comp (φ q) hfd.differentiableAt
      -- `f = ρ • nrm f`
      have hprod : f =ᶠ[𝓝 (φ q)] fun z => ρ (f z) • nrm (f z) := by
        filter_upwards [hfd.continuousAt.eventually_ne hfq0] with z hz
        have h2 : ρ (f z) ≠ 0 := (Real.sqrt_pos.mpr (sq_add_sq_pos hz)).ne'
        refine Prod.ext ?_ ?_
        · change (f z).1 = ρ (f z) * ((f z).1 / ρ (f z))
          field_simp
        · change (f z).2 = ρ (f z) * ((f z).2 / ρ (f z))
          field_simp
      have hd2 := (hρd'.hasFDerivAt.smul hnd.hasFDerivAt).congr_of_eventuallyEq hprod
      have hval := congrArg (fun L : E 2 →L[ℝ] ℝ × ℝ => L v) (hfd.unique hd2)
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hv2, smul_zero,
        zero_add, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.prod_apply] at hval
      set a := fderiv ℝ (fun z => ρ (f z)) (φ q) v with ha
      have hvw : v = (a / ρ (f (φ q))) • w q := by
        have h2 : (v 0, v 1) = a • nrm (f (φ q)) := hval
        have h3 := congrArg Prod.fst h2
        have h4 := congrArg Prod.snd h2
        ext i; fin_cases i
        · change v 0 = a / ρ (f (φ q)) * w q 0
          change v 0 = a * (w q 0 / ρ (f (φ q))) at h3
          rw [h3]; ring
        · change v 1 = a / ρ (f (φ q)) * w q 1
          change v 1 = a * (w q 1 / ρ (f (φ q))) at h4
          rw [h4]; ring
      have h5 := (hrad (w q) hq.2.1 hq0).2
      have h6 : φ m + w q = φ q := by simp [hw]
      rw [h6] at h5
      rw [hvw, map_smul, smul_eq_mul] at hv1
      rcases mul_eq_zero.mp hv1 with h7 | h7
      · rw [hvw, h7, zero_smul]
      · rw [h7, mul_zero] at h5
        exact absurd h5 (lt_irrefl _)
    · filter_upwards [(continuous_fst.tendsto (m, m)).eventually hPm,
        (continuous_snd.tendsto (m, m)).eventually hPm] with z h1 h2 hs hz he
      have n1 := hne z.1 h1 hs
      have n2 := hne z.2 h2 (by rw [← hz]; exact hs)
      obtain ⟨k, hk, k1, k2⟩ := exists_pos_of_nrm_eq (hproj0 _ n1) (hproj0 _ n2) he
      rw [hproj, hproj] at k1 k2
      have hkw : w z.2 = k • w z.1 := by
        ext i; fin_cases i
        · exact k1
        · exact k2
      have e1 := hhw z.1 h1
      have e2 := hhw z.2 h2
      rcases lt_trichotomy k 1 with h3 | h3 | h3
      · exfalso
        have h4 : w z.1 = k⁻¹ • w z.2 := by rw [hkw, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
        have h5 := radial_mono hrad n2 h2.2.1 ((one_lt_inv₀ hk).mpr h3) (by rw [← h4]; exact h1.2.1)
        rw [← h4, ← e1, ← e2, hz] at h5
        exact lt_irrefl _ h5
      · rw [h3, one_smul] at hkw
        exact φ.injOn h1.1 h2.1 (sub_left_injective (b := φ m) hkw.symm)
      · exfalso
        have h5 := radial_mono hrad n1 h1.2.1 h3 (by rw [← hkw]; exact h2.2.1)
        rw [← hkw, ← e1, ← e2, hz] at h5
        exact lt_irrefl _ h5
    · exact fun p hp hpm => absurd hp hpm
  refine singPart_of_sides hh isCompact_singleton (X := X) (fun p hp => ?_) (injOn_singleton _ _)
    (fun p hp => ?_) (fun p hp => ?_) (hside 1) (hside (-1))
  · rw [mem_singleton_iff] at hp
    subst hp
    refine ⟨hXsm.self_of_nhds, φ, hφ, hms, fun v => φ p + (!₂[v.2.2.1, v.2.2.2.2] : E 2), ?_, ?_⟩
    · refine Eventually.of_forall fun v => ContDiff.contDiffAt ?_
      refine contDiff_const.add ?_
      rw [contDiff_euclidean]
      intro i; fin_cases i
      · change ContDiff ℝ ∞ fun v : ℝ × ℝ × (ℝ × ℝ × ℝ) => v.2.2.1
        fun_prop
      · change ContDiff ℝ ∞ fun v : ℝ × ℝ × (ℝ × ℝ × ℝ) => v.2.2.2.2
        fun_prop
    · refine Eventually.of_forall fun z => ?_
      ext i; fin_cases i <;> simp [hX, hw]
  · rw [mem_singleton_iff] at hp
    rw [hp, hXm]; norm_num
  · filter_upwards [eventually_reg hm p] with q hq hqc
    rw [mem_singleton_iff] at hp
    exact hq fun h1 => hqc (by rw [h1, hp])

end SurfaceEmbedding.HeightLift
