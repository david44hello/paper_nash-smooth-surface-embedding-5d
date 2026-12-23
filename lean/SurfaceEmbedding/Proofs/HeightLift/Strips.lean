-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.HeightLift.Cross

@[expose] public section

/-!
# The two strips of the level of a saddle

Without the saddle point its component of the level is the union of two arcs. We parametrize them by
`(0, 1)` so that near the ends the parameter agrees with coordinates at the saddle.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- A change of parameter from `(0, 1)` to `(0, l)` with slope one near the ends. -/
theorem exists_reparam {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    ∃ V W : ℝ → ℝ, ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ W ∧ (∀ t, W (V t) = t) ∧ (∀ t, V (W t) = t) ∧
      StrictMono V ∧ ∃ ε > 0, ε < 1 / 2 ∧ (∀ t ≤ ε, V t = t) ∧ ∀ t, 1 - ε ≤ t → V t = t - 1 + l := by
  set S : ℝ → ℝ := fun t => Real.smoothTransition ((t - l / 4) / (l / 2)) with hS
  have hSs : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hSm : Monotone S := by
    intro a b hab
    refine Real.smoothTransition.monotone ?_
    gcongr
  set W : ℝ → ℝ := fun t => t + (1 - l) * S t with hW
  have hWs : ContDiff ℝ ∞ W := by fun_prop
  have hW0 : ∀ t ≤ l / 4, W t = t := by
    intro t ht
    have : S t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    simp [hW, this]
  have hW1 : ∀ t, 3 * l / 4 ≤ t → W t = t + 1 - l := by
    intro t ht
    have : S t = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by linarith)]; linarith)
    simp only [hW, this]; ring
  have hWm : StrictMono W := by
    intro a b hab
    have h1 := hSm hab.le
    simp only [hW]
    nlinarith
  have hWsurj : Function.Surjective W := by
    intro y
    refine mem_range_of_exists_le_of_exists_ge hWs.continuous ⟨min y (l / 4), ?_⟩
      ⟨max y (3 * l / 4), ?_⟩
    · rw [hW0 _ (min_le_right _ _)]; exact min_le_left _ _
    · rw [hW1 _ (le_max_right _ _)]; linarith [le_max_left y (3 * l / 4)]
  set e := (hWm.orderIsoOfSurjective W hWsurj) with he
  have hdW : ∀ t, HasDerivAt W (1 + (1 - l) * deriv S t) t := fun t =>
    (hasDerivAt_id t).add (((hSs.differentiable (by simp) t).hasDerivAt).const_mul (1 - l))
  have hdpos : ∀ t, 1 + (1 - l) * deriv S t ≠ 0 := by
    intro t
    have h1 : 0 ≤ deriv S t := hSm.deriv_nonneg
    have : 0 ≤ (1 - l) * deriv S t := mul_nonneg (by linarith) h1
    linarith
  have hVs : ContDiff ℝ ∞ e.symm :=
    e.toHomeomorph.contDiff_symm_deriv hdpos hdW hWs
  have e1 : ∀ t, W (e.symm t) = t := fun t => e.apply_symm_apply t
  have e2 : ∀ t, e.symm (W t) = t := fun t => e.symm_apply_apply t
  refine ⟨e.symm, W, hVs, hWs, e1, e2, e.symm.strictMono, l / 4, by linarith, by linarith, ?_, ?_⟩
  · intro t ht
    conv_lhs => rw [← hW0 t ht]
    exact e2 t
  · intro t ht
    have h1 := hW1 (t - 1 + l) (by linarith)
    rw [show t - 1 + l + 1 - l = t by ring] at h1
    conv_lhs => rw [← h1]
    exact e2 _

section Lines

variable [IsManifold (𝓡 2) ∞ M] {h : M → ℝ} {c : ℝ} {s : M} {a b : M → ℝ} {ψ : ℝ × ℝ → M}
  {K : Set (M × ℝ)}

theorem Lifted.ext_fst (HK : Lifted h c s a b ψ K) {P Q : M × ℝ} (hP : P ∈ K) (hQ : Q ∈ K)
    (he : P.1 = Q.1) (hs : P.1 ≠ s) : P = Q := by
  obtain ⟨ζ, -, -, h3⟩ := HK.lift P.1 (HK.level P hP) hs
  have h4 := h3.self_of_nhds
  exact Prod.ext he ((h4 P.2 hP).trans (h4 Q.2 (by rw [he]; exact hQ)).symm)

theorem Lifted.localLine (HK : Lifted h c s a b ψ K) (H : SadCh h c s a b ψ)
    (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ q, h q = c → q ≠ s → Reg h q) {P : M × ℝ}
    (hP : P ∈ K) : LocalLine K P := by
  have hψ0 : ψ (0, 0) = s := by
    have := H.left.self_of_nhds
    rwa [H.a0, H.b0] at this
  have i1 : Tendsto (fun x : ℝ => ((x, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : ℝ)).continuousAt
  have i2 : Tendsto (fun x : ℝ => ((0, x) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_right (0 : ℝ)).continuousAt
  by_cases hs : P.1 = s
  · obtain ⟨q, z⟩ := P
    simp only at hs
    subst hs
    rcases HK.only z hP with rfl | rfl
    · -- the second axis
      obtain ⟨h1, h2⟩ := HK.botLine
      refine ⟨fun x => (ψ (0, x), 0), b, by simp [hψ0], ?_, ?_, h1, H.bs, ?_, ?_⟩
      · filter_upwards [i2.eventually H.ψs] with x hx
        exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) x (g := ψ) (f := fun x : ℝ => ((0, x) : ℝ × ℝ)) hx
          (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
      · filter_upwards [i2.eventually H.ψs] with x hx
        exact (ContinuousAt.comp (g := ψ) (f := fun x : ℝ => ((0, x) : ℝ × ℝ)) hx.continuousAt
          (by fun_prop)).prodMk continuousAt_const
      · filter_upwards [i2.eventually H.right] with x hx using hx.2
      · filter_upwards [h2, (continuous_fst.tendsto ((q, 0) : M × ℝ)).eventually H.left]
          with Q h3 h4 h5
        obtain ⟨h6, h7⟩ := h3 h5
        rw [h6] at h4
        exact Prod.ext h4 h7.symm
    · -- the first axis
      obtain ⟨z, hz, hz0, h1, h2⟩ := HK.topLine
      refine ⟨fun x => (ψ (x, 0), z x), a, by simp [hψ0, hz0], ?_, ?_, h1, H.as, ?_, ?_⟩
      · filter_upwards [i1.eventually H.ψs] with x hx
        exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) x (g := ψ) (f := fun x : ℝ => ((x, 0) : ℝ × ℝ)) hx
          (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
      · filter_upwards [i1.eventually H.ψs] with x hx
        exact (ContinuousAt.comp (g := ψ) (f := fun x : ℝ => ((x, 0) : ℝ × ℝ)) hx.continuousAt
          (by fun_prop)).prodMk hz.continuousAt
      · filter_upwards [i1.eventually H.right] with x hx using hx.1
      · filter_upwards [h2, (continuous_fst.tendsto ((q, 1) : M × ℝ)).eventually H.left]
          with Q h3 h4 h5
        obtain ⟨h6, h7⟩ := h3 h5
        rw [h6] at h4
        exact Prod.ext h4 h7.symm
  · -- a regular point
    have hPc := HK.level P hP
    obtain ⟨c₀, g, k0, kc, klev, kg, kgc, kcg⟩ := exists_level_line hh (hreg _ hPc hs)
    obtain ⟨ζ, z1, z2, z3⟩ := HK.lift P.1 hPc hs
    have hct : Tendsto c₀ (𝓝 0) (𝓝 P.1) := by
      have := kc.self_of_nhds.continuousAt.tendsto
      rwa [k0] at this
    have hζ : P.2 = ζ P.1 := z3.self_of_nhds P.2 hP
    refine ⟨fun x => (c₀ x, ζ (c₀ x)), g, ?_, kc, ?_, ?_, kg, kgc, ?_⟩
    · simp only [k0, ← hζ]
    · filter_upwards [kc, klev.eventually_nhds, hct.eventually z1] with x h1 h2 h3
      have h4 := h3 (h2.self_of_nhds.trans hPc)
      refine h1.continuousAt.prodMk ?_
      have h5 : Tendsto c₀ (𝓝 x) (𝓝[h ⁻¹' {c}] c₀ x) :=
        tendsto_nhdsWithin_iff.mpr ⟨h1.continuousAt, h2.mono fun y hy => hy.trans hPc⟩
      exact h4.tendsto.comp h5
    · filter_upwards [klev, hct.eventually z2] with x h1 h2 using h2 (h1.trans hPc)
    · have hf := continuous_fst.tendsto P
      filter_upwards [hf.eventually kcg, hf.eventually z3] with Q h1 h2 h3
      have h4 := h1 ((HK.level Q h3).trans hPc.symm)
      rw [h4]
      exact Prod.ext rfl (h2 Q.2 h3).symm

/-- One arc of a lifted level, with parameter in `(0, 1)` and prescribed speed near the ends. -/
theorem exists_strip (HK : Lifted h c s a b ψ K) {ι : Type u} {γ : ι → ℝ → M × ℝ} {T : ι → ℝ}
    (C : Circles K ι γ T) {i : ι} {θ₀ θ₁ Λ : ℝ} (h01 : θ₀ < θ₁) (hT : θ₁ ≤ θ₀ + T i)
    (hΛ : θ₁ - θ₀ ≤ Λ) (hs : ∀ θ ∈ Ioo θ₀ θ₁, (γ i θ).1 ≠ s) :
    ∃ (β : ℝ → M) (ε : ℝ), 0 < ε ∧ ε < 1 / 2 ∧ (∀ t, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ β t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∃ θ ∈ Ioo θ₀ θ₁, β t = (γ i θ).1) ∧
      (∀ θ ∈ Ioo θ₀ θ₁, ∃ t ∈ Ioo (0 : ℝ) 1, β t = (γ i θ).1) ∧ InjOn β (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∃ g : M → ℝ, (∀ᶠ q in 𝓝 (β t), ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ g q) ∧
        ∀ᶠ q in 𝓝 (β t), h q = c → g q ∈ Ioo (0 : ℝ) 1 ∧ β (g q) = q) ∧
      (∀ t ≤ ε, β t = (γ i (θ₀ + Λ * t)).1) ∧ ∀ t, 1 - ε ≤ t → β t = (γ i (θ₁ + Λ * (t - 1))).1 := by
  have hΛ0 : 0 < Λ := by linarith
  set l := (θ₁ - θ₀) / Λ with hl
  have hl0 : 0 < l := div_pos (by linarith) hΛ0
  have hl1 : l ≤ 1 := (div_le_one hΛ0).mpr hΛ
  have hΛl : Λ * l = θ₁ - θ₀ := by rw [hl]; field_simp
  obtain ⟨V, W, hV, hW, hWV, hVW, hVm, ε, hε, hε2, hV0, hV1⟩ := exists_reparam hl0 hl1
  have V0 : V 0 = 0 := hV0 0 hε.le
  have V1 : V 1 = l := by rw [hV1 1 (by linarith)]; ring
  set f : ℝ → ℝ := fun t => θ₀ + Λ * V t with hf
  have hfI : ∀ t, t ∈ Ioo (0 : ℝ) 1 ↔ f t ∈ Ioo θ₀ θ₁ := by
    intro t
    have e1 : 0 < t ↔ 0 < V t := by
      conv_rhs => rw [← V0]
      exact hVm.lt_iff_lt.symm
    have e2 : t < 1 ↔ V t < l := by
      conv_rhs => rw [← V1]
      exact hVm.lt_iff_lt.symm
    simp only [mem_Ioo, hf, e1, e2]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := mul_pos hΛ0 h1
      have h4 := mul_lt_mul_of_pos_left h2 hΛ0
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(mul_pos_iff_of_pos_left hΛ0).mp (by linarith), ?_⟩
      exact lt_of_mul_lt_mul_left (by linarith : Λ * V t < Λ * l) hΛ0.le
  have hfW : ∀ θ, f (W ((θ - θ₀) / Λ)) = θ := by
    intro θ
    simp only [hf, hVW]
    field_simp
    ring
  have hsm : ∀ t, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t => (γ i (f t)).1) t := by
    intro t
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) t (g := fun θ => (γ i θ).1) (f := f) (C.smooth i (f t)) ?_
    exact (contDiff_const.add (contDiff_const.mul hV)).contDiffAt.contMDiffAt
  refine ⟨fun t => (γ i (f t)).1, ε, hε, hε2, hsm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t ht => ⟨f t, (hfI t).mp ht, rfl⟩
  · intro θ hθ
    exact ⟨W ((θ - θ₀) / Λ), (hfI _).mpr (by rwa [hfW]), by simp only [hfW]⟩
  · intro t ht t' ht' he
    have h1 := (hfI t).mp ht
    have h2 := (hfI t').mp ht'
    have h3 := HK.ext_fst (C.mem i _) (C.mem i _) he (hs _ h1)
    obtain ⟨-, k, hk⟩ := C.inj i i _ _ h3
    have hTi := C.pos i
    have hk0 : k = 0 := by
      have h4 : (k : ℝ) < 1 := by
        by_contra h5; nlinarith [not_lt.mp h5, h1.1, h1.2, h2.1, h2.2]
      have h5 : (-1 : ℝ) < k := by
        by_contra h5; nlinarith [not_lt.mp h5, h1.1, h1.2, h2.1, h2.2]
      have h6 : k < 1 := by exact_mod_cast h4
      have h7 : -1 < k := by exact_mod_cast h5
      omega
    rw [hk0] at hk
    simp only [hf, Int.cast_zero, zero_mul, add_zero, add_right_inj] at hk
    exact hVm.injective (mul_left_cancel₀ hΛ0.ne' hk).symm
  · intro t ht
    have h1 := (hfI t).mp ht
    have hq := hs _ h1
    set q₀ := (γ i (f t)).1 with hq₀
    have hq₀c : h q₀ = c := HK.level _ (C.mem i _)
    obtain ⟨g, g1, g2, g3⟩ := C.inverse i (f t)
    obtain ⟨ζ, z1, z2, z3⟩ := HK.lift q₀ hq₀c hq
    have hg0 : g q₀ = f t := g2.self_of_nhds
    have hgc : ContinuousAt g q₀ := g1.self_of_nhds.continuousAt
    refine ⟨fun q => W ((g q - θ₀) / Λ), ?_, ?_⟩
    · filter_upwards [g1] with q h2
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) q (g := fun θ => W ((θ - θ₀) / Λ)) (f := g)
        (hW.comp (by fun_prop : ContDiff ℝ ∞ fun θ : ℝ => (θ - θ₀) / Λ)).contDiffAt.contMDiffAt h2
    · have h2 : ∀ᶠ q in 𝓝 q₀, g q ∈ Ioo θ₀ θ₁ :=
        hgc.eventually_mem (by rw [hg0]; exact Ioo_mem_nhds h1.1 h1.2)
      have h3 : Tendsto (fun q => (q, ζ q)) (𝓝[h ⁻¹' {c}] q₀) (𝓝 (γ i (f t))) := by
        have h4 := (z1.self_of_nhds hq₀c).tendsto
        have h5 : ζ q₀ = (γ i (f t)).2 := (z3.self_of_nhds _ (C.mem i (f t))).symm
        rw [h5] at h4
        exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds h4
      have h6 := eventually_nhdsWithin_iff.mp (h3.eventually g3)
      filter_upwards [h2, h6, z2] with q k1 k2 k3 k4
      refine ⟨(hfI _).mpr (by rwa [hfW]), ?_⟩
      simp only [hfW]
      exact congrArg Prod.fst (k2 k4 (k3 k4))
  · intro t ht
    simp only [hf, hV0 t ht]
  · intro t ht
    have : f t = θ₁ + Λ * (t - 1) := by
      simp only [hf, hV1 t ht]
      linear_combination hΛl
    simp only [this]

end Lines

end SurfaceEmbedding.HeightLift
