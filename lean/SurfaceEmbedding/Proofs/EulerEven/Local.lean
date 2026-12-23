-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.EulerEven.Count

@[expose] public section

/-!
# Solutions of `D x = t w` near a point

Near a solution where the derivative of `D` is bijective there is exactly one solution for each `t`. At
a fold there are no or two solutions for each `t ≠ t₀` near `t₀`. The fold condition is written as the
injectivity of the derivative of the system `D x = t w`, `D'(x) v = 0`, `|v|² = c`.
-/

namespace SurfaceEmbedding.EulerEven

open Set Topology Filter Module
open scoped ContDiff

theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

/-- Arbitrarily small neighbourhoods `U` of `x₀` contain, for `t` near the limit, a number of solutions
that is `z` modulo two, and no point of `N` other than `x₀`. -/
def LocPar {X T : Type*} [TopologicalSpace X] (Sol : T → Set X) (l : Filter T) (N : Set X) (x₀ : X)
    (z : ZMod 2) : Prop :=
  ∀ V ∈ 𝓝 x₀, ∃ U ∈ 𝓝 x₀, U ⊆ V ∧ N ∩ U ⊆ {x₀} ∧ ∀ᶠ t in l, Par (Sol t ∩ U) z

/-- Transfer through a chart. -/
theorem LocPar.of_chart {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] {l : Filter T}
    {Sol : T → Set X} {Sol' : T → Set Y} {N : Set X} {N' : Set Y} {z : ZMod 2}
    (χ : OpenPartialHomeomorph Y X) {y₀ : Y} (hy₀ : y₀ ∈ χ.source)
    (hS : ∀ t, ∀ y ∈ χ.source, y ∈ Sol' t ↔ χ y ∈ Sol t) (hN : ∀ y ∈ χ.source, y ∈ N' → χ y ∈ N)
    (h : LocPar Sol l N (χ y₀) z) : LocPar Sol' l N' y₀ z := by
  intro V hV
  have h1 : χ.target ∩ χ.symm ⁻¹' (χ.source ∩ V) ∈ 𝓝 (χ y₀) := by
    refine inter_mem (χ.open_target.mem_nhds (χ.map_source hy₀)) ?_
    refine χ.continuousAt_symm (χ.map_source hy₀) ?_
    rw [χ.left_inv hy₀]
    exact inter_mem (χ.open_source.mem_nhds hy₀) hV
  obtain ⟨U, hU, hUV, hUN, hP⟩ := h _ h1
  refine ⟨χ.source ∩ χ ⁻¹' U, inter_mem (χ.open_source.mem_nhds hy₀) (χ.continuousAt hy₀ hU),
    fun y hy => ?_, fun y hy => ?_, ?_⟩
  · have h2 := (hUV hy.2).2.2
    rwa [χ.left_inv hy.1] at h2
  · exact χ.injOn hy.2.1 hy₀ (hUN ⟨hN y hy.2.1 hy.1, hy.2.2⟩)
  · filter_upwards [hP] with t ht
    have h2 : Sol' t ∩ (χ.source ∩ χ ⁻¹' U) = χ.symm '' (Sol t ∩ U) := by
      ext y
      constructor
      · rintro ⟨h3, h4, h5⟩
        exact ⟨χ y, ⟨(hS t y h4).1 h3, h5⟩, χ.left_inv h4⟩
      · rintro ⟨x, ⟨h3, h4⟩, rfl⟩
        have h5 := (hUV h4).1
        refine ⟨(hS t _ (χ.map_target h5)).2 ?_, χ.map_target h5, ?_⟩
        · rwa [χ.right_inv h5]
        · rwa [mem_preimage, χ.right_inv h5]
    rw [h2]
    refine ⟨ht.1.image _, ?_⟩
    rw [InjOn.ncard_image (χ.symm.injOn.mono fun x hx => (hUV hx.2).1)]
    exact ht.2

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {D : X → Z} {x₀ : X} {t₀ : ℝ}
  {w : Z}

/-- An injective linear map between spaces of the same dimension, as an equivalence. -/
theorem exists_equiv (B : X →L[ℝ] Z) (hdim : finrank ℝ X = finrank ℝ Z)
    (hB : Function.Injective B) : ∃ B' : X ≃L[ℝ] Z, (B' : X →L[ℝ] Z) = B := by
  refine ⟨(LinearMap.linearEquivOfInjective B.toLinearMap hB hdim).toContinuousLinearEquiv, ?_⟩
  ext x
  rfl

/-- The solutions near a regular point. -/
theorem locPar_regular (hdim : finrank ℝ X = finrank ℝ Z) (hD : ContDiffAt ℝ ∞ D x₀)
    (h0 : D x₀ = t₀ • w) (hinj : Function.Injective (fderiv ℝ D x₀)) :
    LocPar (fun t : ℝ => {x | D x = t • w}) (𝓝[≠] t₀) {x | D x = t₀ • w} x₀ 1 := by
  obtain ⟨B, hB⟩ := exists_equiv _ hdim hinj
  have hB' : HasFDerivAt D (B : X →L[ℝ] Z) x₀ := by
    rw [hB]
    exact (hD.differentiableAt (by simp)).hasFDerivAt
  let h := hD.toOpenPartialHomeomorph D hB' (by simp)
  have hx : x₀ ∈ h.source := hD.mem_toOpenPartialHomeomorph_source hB' (by simp)
  have hh : ∀ x, h x = D x := fun x => rfl
  intro V hV
  refine ⟨h.source ∩ V, inter_mem (h.open_source.mem_nhds hx) hV, inter_subset_right,
    fun x hx' => h.injOn hx'.2.1 hx ?_, ?_⟩
  · rw [hh, hh, h0]
    exact hx'.1
  · have h1 : Tendsto (fun t : ℝ => t • w) (𝓝[≠] t₀) (𝓝 (h x₀)) := by
      rw [hh, h0]
      exact ((continuous_id.smul continuous_const).tendsto t₀).mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ z in 𝓝 (h x₀), z ∈ h.target ∧ h.symm z ∈ V := by
      refine Filter.Eventually.and (h.open_target.mem_nhds (h.map_source hx))
        ((h.continuousAt_symm (h.map_source hx)).eventually_mem ?_)
      rwa [h.left_inv hx]
    filter_upwards [h1.eventually h2] with t ht
    have h3 : {x | D x = t • w} ∩ (h.source ∩ V) = {h.symm (t • w)} := by
      ext x
      constructor
      · rintro ⟨h4, h5, h6⟩
        rw [mem_singleton_iff, ← (h4 : D x = t • w), ← hh, h.left_inv h5]
      · rintro rfl
        exact ⟨h.right_inv ht.1, h.map_target ht.1, ht.2⟩
    rw [h3]
    exact par_singleton _

section Fold

variable {v : X} {ℓ : X →L[ℝ] ℝ}

/-- The derivative of the system `D x = t w`, `D'(x) v = 0`, `|v|² = c` is injective. -/
def FoldAt (D : X → Z) (w : Z) (x₀ v : X) (ℓ : X →L[ℝ] ℝ) : Prop :=
  ∀ (dx : X) (dt : ℝ) (dv : X), fderiv ℝ D x₀ dx = dt • w →
    fderiv ℝ (fderiv ℝ D) x₀ dx v + fderiv ℝ D x₀ dv = 0 → ℓ dv = 0 → dx = 0 ∧ dt = 0 ∧ dv = 0

/-- At a fold the derivative has a kernel of dimension one, and `w` is not in its range. -/
theorem FoldAt.kernel (hE : FoldAt D w x₀ v ℓ) (hdim : finrank ℝ X = finrank ℝ Z)
    (hv : fderiv ℝ D x₀ v = 0) (hℓ : ℓ v ≠ 0) {dx : X} {dt : ℝ} (h : fderiv ℝ D x₀ dx = dt • w) :
    dt = 0 ∧ dx = (ℓ dx / ℓ v) • v := by
  have hv0 : v ≠ 0 := fun h0 => hℓ (by rw [h0, map_zero])
  have h1 : dt = 0 := by
    by_contra hdt
    let S : X →L[ℝ] Z := (fderiv ℝ (fderiv ℝ D) x₀).flip v
    let J : (ℝ × ℝ) × X →ₗ[ℝ] Z × ℝ :=
      { toFun := fun q => (S (q.1.1 • v + q.1.2 • dx) + fderiv ℝ D x₀ q.2, ℓ q.2)
        map_add' := fun q r => by
          ext <;> simp [add_smul]
          abel
        map_smul' := fun c q => by
          ext <;> simp [mul_smul, smul_add] }
    have h2 : finrank ℝ (Z × ℝ) < finrank ℝ ((ℝ × ℝ) × X) := by
      simp only [finrank_prod, finrank_self, hdim]
      omega
    obtain ⟨q, hq, hq0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := J) h2)
    have h3 : S (q.1.1 • v + q.1.2 • dx) + fderiv ℝ D x₀ q.2 = 0 := congrArg Prod.fst hq
    have h4 : ℓ q.2 = 0 := congrArg Prod.snd hq
    obtain ⟨h5, h6, h7⟩ := hE (q.1.1 • v + q.1.2 • dx) (q.1.2 * dt) q.2
      (by rw [map_add, map_smul, map_smul, hv, h, smul_zero, zero_add, smul_smul]) h3 h4
    have h8 : q.1.2 = 0 := (mul_eq_zero.1 h6).resolve_right hdt
    rw [h8, zero_smul, add_zero] at h5
    have h9 : q.1.1 = 0 := (smul_eq_zero.1 h5).resolve_right hv0
    exact hq0 (Prod.ext (Prod.ext h9 h8) h7)
  refine ⟨h1, ?_⟩
  rw [h1, zero_smul] at h
  have h2 := hE 0 0 (dx - (ℓ dx / ℓ v) • v) (by simp) (by simp [h, hv]) (by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hℓ, sub_self])
  exact sub_eq_zero.1 h2.2.2

/-- The curve of the solutions through a fold. -/
theorem FoldAt.exists_curve (hE : FoldAt D w x₀ v ℓ) (hdim : finrank ℝ X = finrank ℝ Z)
    (hD : ContDiffAt ℝ ∞ D x₀) (h0 : D x₀ = t₀ • w) (hv : fderiv ℝ D x₀ v = 0) (hℓ : ℓ v ≠ 0) :
    ∃ (x : ℝ → X) (τ : ℝ → ℝ) (O : Set (X × ℝ)), ContDiffAt ℝ 2 x 0 ∧ ContDiffAt ℝ 2 τ 0 ∧
      x 0 = x₀ ∧ τ 0 = t₀ ∧ O ∈ 𝓝 (x₀, t₀) ∧
      (∀ᶠ s in 𝓝 0, D (x s) = τ s • w ∧ ℓ (x s) - ℓ x₀ = s) ∧
      ∀ q ∈ O, D q.1 = q.2 • w → q = (x (ℓ q.1 - ℓ x₀), τ (ℓ q.1 - ℓ x₀)) := by
  let Ψ : X × ℝ → Z × ℝ := fun q => (D q.1 - q.2 • w, ℓ q.1 - ℓ x₀)
  have hD2 : ContDiffAt ℝ 2 D x₀ := hD.of_le two_le_infty
  have hΨ : ContDiffAt ℝ 2 Ψ (x₀, t₀) := by
    refine ContDiffAt.prodMk (ContDiffAt.sub ?_ ?_) ?_
    · exact ContDiffAt.comp (g := D) (f := Prod.fst) (x₀, t₀) hD2 contDiffAt_fst
    · exact contDiffAt_snd.smul contDiffAt_const
    · exact (ℓ.contDiff.contDiffAt.comp (x₀, t₀) contDiffAt_fst).sub contDiffAt_const
  let P : X × ℝ →L[ℝ] Z × ℝ :=
    ((fderiv ℝ D x₀).comp (ContinuousLinearMap.fst ℝ X ℝ) -
      (ContinuousLinearMap.snd ℝ X ℝ).smulRight w).prod (ℓ.comp (ContinuousLinearMap.fst ℝ X ℝ))
  have hP : HasFDerivAt Ψ P (x₀, t₀) := by
    refine HasFDerivAt.prodMk (HasFDerivAt.sub ?_ ?_) ?_
    · exact HasFDerivAt.comp (g := D) (f := Prod.fst) (x₀, t₀)
        (hD2.differentiableAt (by simp)).hasFDerivAt hasFDerivAt_fst
    · exact hasFDerivAt_snd.smul_const w
    · exact (ℓ.hasFDerivAt.comp (x₀, t₀) hasFDerivAt_fst).sub_const _
  have hPinj : Function.Injective P := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨dx, dt⟩ hq
    have h1 : fderiv ℝ D x₀ dx - dt • w = 0 := congrArg Prod.fst hq
    have h2 : ℓ dx = 0 := congrArg Prod.snd hq
    obtain ⟨h3, h4⟩ := hE.kernel hdim hv hℓ (sub_eq_zero.1 h1)
    rw [h2, zero_div, zero_smul] at h4
    exact Prod.ext h4 h3
  obtain ⟨P', hP'⟩ := exists_equiv P (by simp only [finrank_prod, finrank_self, hdim]) hPinj
  rw [← hP'] at hP
  let h := hΨ.toOpenPartialHomeomorph Ψ hP (by simp)
  have hsrc : (x₀, t₀) ∈ h.source := hΨ.mem_toOpenPartialHomeomorph_source hP (by simp)
  have hh : ∀ q, h q = Ψ q := fun q => rfl
  have hΨ0 : Ψ (x₀, t₀) = (0, 0) := by simp [Ψ, h0]
  have htgt : ((0 : Z), (0 : ℝ)) ∈ h.target := by
    rw [← hΨ0, ← hh]
    exact h.map_source hsrc
  have hsymm : ContDiffAt ℝ 2 h.symm ((0 : Z), (0 : ℝ)) := by
    rw [← hΨ0]
    exact hΨ.to_localInverse hP (by simp)
  let γ : ℝ → X × ℝ := fun s => h.symm (0, s)
  have hγ : ContDiffAt ℝ 2 γ 0 :=
    ContDiffAt.comp (g := h.symm) (f := fun s : ℝ => ((0 : Z), s)) 0 hsymm
      (contDiffAt_const.prodMk contDiffAt_id)
  have hγ0 : γ 0 = (x₀, t₀) := by
    change h.symm (0, 0) = _
    rw [← hΨ0, ← hh, h.left_inv hsrc]
  refine ⟨fun s => (γ s).1, fun s => (γ s).2, h.source, contDiffAt_fst.comp 0 hγ,
    contDiffAt_snd.comp 0 hγ,
    congrArg Prod.fst hγ0, congrArg Prod.snd hγ0, h.open_source.mem_nhds hsrc, ?_, ?_⟩
  · have h1 : ContinuousAt (fun s : ℝ => ((0 : Z), s)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [h1.eventually_mem (h.open_target.mem_nhds htgt)] with s hs
    have h2 : Ψ (γ s) = (0, s) := h.right_inv hs
    exact ⟨sub_eq_zero.1 (congrArg Prod.fst h2), congrArg Prod.snd h2⟩
  · intro q hq h1
    have h2 : h q = (0, ℓ q.1 - ℓ x₀) := by
      rw [hh]
      exact Prod.ext (sub_eq_zero.2 h1) rfl
    change q = h.symm (0, ℓ q.1 - ℓ x₀)
    rw [← h2, h.left_inv hq]

theorem hasDerivAt_of_contDiffAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℝ → W}
    {s : ℝ} (hg : ContDiffAt ℝ 2 g s) : HasDerivAt g (deriv g s) s :=
  (hg.differentiableAt (by simp)).hasDerivAt

theorem hasDerivAt_deriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℝ → W}
    {s : ℝ} (hg : ContDiffAt ℝ 2 g s) : HasDerivAt (deriv g) (deriv (deriv g) s) s := by
  have h1 : ContDiffAt ℝ 1 (fun r => fderiv ℝ g r 1) s :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact ((h1.differentiableAt (by simp)).congr_of_eventuallyEq
    (Eventually.of_forall fun r => (fderiv_apply_one_eq_deriv).symm)).hasDerivAt

/-- The solutions near a fold. -/
theorem locPar_fold (hE : FoldAt D w x₀ v ℓ) (hdim : finrank ℝ X = finrank ℝ Z)
    (hD : ContDiffAt ℝ ∞ D x₀) (h0 : D x₀ = t₀ • w) (hv : fderiv ℝ D x₀ v = 0) (hℓ : ℓ v ≠ 0) :
    LocPar (fun t : ℝ => {x | D x = t • w}) (𝓝[≠] t₀) {x | D x = t₀ • w} x₀ 0 := by
  obtain ⟨x, τ, O, hx, hτ, hx0, hτ0, hO, hcurve, hall⟩ := hE.exists_curve hdim hD h0 hv hℓ
  have hD2 : ContDiffAt ℝ 2 D x₀ := hD.of_le two_le_infty
  -- the first derivatives along the curve
  have hd1 : ∀ᶠ s in 𝓝 0, fderiv ℝ D (x s) (deriv x s) = deriv τ s • w ∧ ℓ (deriv x s) = 1 := by
    have hDs : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ 2 D (x s) := by
      have h1 := hx.continuousAt
      rw [ContinuousAt, hx0] at h1
      exact h1.eventually (hD2.eventually (by simp))
    filter_upwards [eventually_eventually_nhds.2 hcurve, hDs, hx.eventually (by simp),
      hτ.eventually (by simp)] with s h1 h2 h3 h4
    have h5 := (h2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_of_contDiffAt h3)
    have h6 := (hasDerivAt_of_contDiffAt h4).smul_const w
    have h7 := (ℓ.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_of_contDiffAt h3)).sub_const (ℓ x₀)
    refine ⟨h5.unique (h6.congr_of_eventuallyEq (h1.mono fun r hr => hr.1)), ?_⟩
    exact h7.unique ((hasDerivAt_id s).congr_of_eventuallyEq (h1.mono fun r hr => hr.2))
  obtain ⟨h1, h2⟩ := hd1.self_of_nhds
  rw [hx0] at h1
  obtain ⟨hτ1, hβ⟩ := hE.kernel hdim hv hℓ h1
  rw [h2] at hβ
  -- the second derivative of the parameter
  have hk : deriv (deriv τ) 0 ≠ 0 := by
    intro hk
    have h3 : HasFDerivAt (fderiv ℝ D) (fderiv ℝ (fderiv ℝ D) x₀) (x 0) := by
      rw [hx0]
      exact ((hD2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    have h4 := (h3.comp_hasDerivAt 0 (hasDerivAt_of_contDiffAt hx)).clm_apply (hasDerivAt_deriv hx)
    have h5 := h4.unique (((hasDerivAt_deriv hτ).smul_const w).congr_of_eventuallyEq
      (hd1.mono fun s hs => hs.1))
    rw [hk, zero_smul] at h5
    simp only [Function.comp_apply, hx0] at h5
    set β := deriv x 0
    set b := deriv (deriv x) 0
    have h6 : fderiv ℝ (fderiv ℝ D) x₀ β v + fderiv ℝ D x₀ (ℓ v • b) = 0 := by
      have h7 : (1 / ℓ v) • (fderiv ℝ (fderiv ℝ D) x₀ β v) = fderiv ℝ (fderiv ℝ D) x₀ β β := by
        rw [← map_smul, ← hβ]
      rw [map_smul]
      have h8 := congrArg (fun z => ℓ v • z) h5
      simp only [smul_add, smul_zero] at h8
      rw [← h7, smul_smul, mul_one_div_cancel hℓ, one_smul] at h8
      exact h8
    have h7 := hE β 0 (ℓ v • b - (ℓ (ℓ v • b) / ℓ v) • v) (by rw [h1, hτ1])
      (by rw [map_sub, map_smul _ (ℓ (ℓ v • b) / ℓ v), hv, smul_zero, sub_zero, h6])
      (by rw [map_sub, map_smul _ (ℓ (ℓ v • b) / ℓ v), smul_eq_mul, div_mul_cancel₀ _ hℓ, sub_self])
    rw [h7.1, map_zero] at h2
    exact zero_ne_one h2
  intro V hV
  obtain ⟨U₀, hU₀, T₀, hT₀, hUT⟩ := mem_nhds_prod_iff.1 hO
  have h3 : ∀ᶠ s in 𝓝 0, (D (x s) = τ s • w ∧ ℓ (x s) - ℓ x₀ = s) ∧ x s ∈ V ∩ U₀ := by
    refine hcurve.and (hx.continuousAt.eventually_mem ?_)
    rw [hx0]
    exact inter_mem hV hU₀
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff.1 h3
  obtain ⟨η, hη, hηη, h4, h5⟩ := fold ((hτ.eventually (by simp)).mono fun s hs =>
    hasDerivAt_of_contDiffAt hs) hτ1 (hasDerivAt_deriv hτ) hk hη₀
  have h6 : ∀ s ∈ Ioo (-η) η, (D (x s) = τ s • w ∧ ℓ (x s) - ℓ x₀ = s) ∧ x s ∈ V ∩ U₀ := by
    intro s hs
    refine hball ?_
    rw [Real.dist_eq, sub_zero]
    exact (abs_lt.2 hs).trans_le hηη
  have hset : ∀ t ∈ T₀, {y | D y = t • w} ∩ (V ∩ U₀ ∩ {y | ℓ y - ℓ x₀ ∈ Ioo (-η) η}) =
      x '' {s | s ∈ Ioo (-η) η ∧ τ s = t} := by
    intro t ht
    ext y
    constructor
    · rintro ⟨h7, h8, h9⟩
      have h10 := hall (y, t) (hUT ⟨h8.2, ht⟩) h7
      exact ⟨ℓ y - ℓ x₀, ⟨h9, (congrArg Prod.snd h10).symm⟩, (congrArg Prod.fst h10).symm⟩
    · rintro ⟨s, ⟨hs, rfl⟩, rfl⟩
      obtain ⟨h7, h8⟩ := h6 s hs
      exact ⟨h7.1, h8, by rw [mem_ofPred_eq, h7.2]; exact hs⟩
  refine ⟨V ∩ U₀ ∩ {y | ℓ y - ℓ x₀ ∈ Ioo (-η) η}, inter_mem (inter_mem hV hU₀) ?_,
    fun y hy => hy.1.1, ?_, ?_⟩
  · have h7 : ContinuousAt (fun y => ℓ y - ℓ x₀) x₀ := (ℓ.continuous.sub continuous_const).continuousAt
    refine h7.eventually_mem ?_
    rw [sub_self]
    exact Ioo_mem_nhds (by linarith) hη
  · rw [hset t₀ (mem_of_mem_nhds hT₀)]
    rintro y ⟨s, ⟨hs, hst⟩, rfl⟩
    rw [h4 s hs (hst.trans hτ0.symm), hx0]
    exact mem_singleton _
  · rw [hτ0] at h5
    filter_upwards [h5, nhdsWithin_le_nhds hT₀] with t ht htT
    rw [hset t htT]
    refine ⟨ht.1.image _, ?_⟩
    rw [InjOn.ncard_image]
    · exact ht.2
    · intro s hs r hr hsr
      rw [← (h6 s hs.1).1.2, ← (h6 r hr.1).1.2, hsr]

end Fold

end SurfaceEmbedding.EulerEven
