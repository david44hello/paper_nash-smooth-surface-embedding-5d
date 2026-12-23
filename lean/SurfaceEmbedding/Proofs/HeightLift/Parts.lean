-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.HeightLift.Std

@[expose] public section

/-!
# From the singular part of a level to a local lift

A level is the union of a singular part and of regular circles. A local lift near the singular part and a
standard map near the circles give a local lift near the level.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- A lift near the compact part `K₀` of the level `c` of `h`. On the nearby levels it is joined to a
standard map. -/
def SingPart (h : M → ℝ) (c : ℝ) (K₀ : Set M) : Prop :=
  ∃ (O : Set M) (X : M → ℝ × ℝ × ℝ), IsOpen O ∧ K₀ ⊆ O ∧ (∀ p ∈ K₀, Nice h (fun _ => X) 0 p) ∧
    InjOn X K₀ ∧ (∀ p ∈ K₀, (X p).1 < 4) ∧ (∀ p ∈ O, h p ≠ c → Reg h p) ∧
    ∃ ε > 0, ∀ t, t ≠ c → |t - c| < ε → ∃ F : ℝ → M → ℝ × ℝ × ℝ,
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ O, h p = t → Nice h F τ p) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ O, ∀ q ∈ O, h p = t → h q = t → F τ p = F τ q → p = q) ∧
      (∀ p ∈ O, h p = t → ∀ᶠ q in 𝓝 p, F 0 q = X q) ∧
      (∀ p ∈ O, h p = t → ∀ᶠ q in 𝓝 p, OnCirc (F 1 q)) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ O, h p = t → (F τ p).1 < 4

theorem singPart_empty (h : M → ℝ) (c : ℝ) : SingPart h c (∅ : Set M) :=
  ⟨∅, fun _ => 0, isOpen_empty, Subset.rfl, by simp, by simp, by simp, by simp, 1, one_pos,
    fun t _ _ => ⟨fun _ _ => 0, by simp, by simp, by simp, by simp, by simp⟩⟩

/-- The class of maps on a regular level that are joined to a standard map. -/
def Cls (h : M → ℝ) (t : ℝ) (X : M → ℝ × ℝ × ℝ) : Prop :=
  RegCurve h (h ⁻¹' {t}) t ∧ ∃ Y, Std h (h ⁻¹' {t}) Y ∧ IsoOn h (h ⁻¹' {t}) X Y

/-- The derivative of `h` in one chart vanishes if it vanishes in another chart. -/
theorem fderiv_zero_of_chart [IsManifold (𝓡 2) ∞ M] {h : M → ℝ}
    (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) {φ ψ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {q : M}
    (hqφ : q ∈ φ.source) (hqψ : q ∈ ψ.source) (h0 : fderiv ℝ (h ∘ φ.symm) (φ q) = 0) :
    fderiv ℝ (h ∘ ψ.symm) (ψ q) = 0 := by
  have hqt : ψ q ∈ ψ.target := ψ.map_source hqψ
  have s1 : ContDiffAt ℝ ∞ (h ∘ φ.symm) (φ q) :=
    (ContMDiffAt.comp (φ q) (hh _) ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hqφ)))).contDiffAt
  have s2 : ContDiffAt ℝ ∞ (φ ∘ ψ.symm) (ψ q) := by
    have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ φ (ψ.symm (ψ q)) := by
      rw [ψ.left_inv hqψ]
      exact (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hqφ)
    exact (ContMDiffAt.comp (ψ q) h1 ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
      (ψ.open_target.mem_nhds hqt))).contDiffAt
  have e : (h ∘ ψ.symm) =ᶠ[𝓝 (ψ q)] (h ∘ φ.symm) ∘ (φ ∘ ψ.symm) := by
    have h1 : ContinuousAt ψ.symm (ψ q) := ψ.continuousAt_symm hqt
    have h2 : ∀ᶠ x in 𝓝 (ψ q), ψ.symm x ∈ φ.source :=
      h1.eventually_mem (φ.open_source.mem_nhds (by rwa [ψ.left_inv hqψ]))
    filter_upwards [h2] with x hx
    simp [φ.left_inv hx]
  have hx : (φ ∘ ψ.symm) (ψ q) = φ q := by simp [ψ.left_inv hqψ]
  have d1 := (s1.differentiableAt (by simp)).hasFDerivAt
  rw [h0, ← hx] at d1
  have d2 := (d1.comp (ψ q) (s2.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq e
  rw [d2.fderiv, ContinuousLinearMap.zero_comp]

theorem Reg.eventually [IsManifold (𝓡 2) ∞ M] {h : M → ℝ} (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) {p : M}
    (hp : Reg h p) : ∀ᶠ q in 𝓝 p, Reg h q := by
  set φ := chartAt (E 2) p with hφd
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hps : p ∈ φ.source := mem_chart_source _ p
  have s1 : ContDiffAt ℝ ∞ (h ∘ φ.symm) (φ p) :=
    (ContMDiffAt.comp (φ p) (hh _) ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hps)))).contDiffAt
  have h1 : ∀ᶠ x in 𝓝 (φ p), fderiv ℝ (h ∘ φ.symm) x ≠ 0 :=
    (s1.fderiv_right (m := ∞) (by simp)).continuousAt.eventually_ne hp
  filter_upwards [(φ.continuousAt hps).eventually h1, φ.open_source.mem_nhds hps] with q a b h0
  exact a (fderiv_zero_of_chart hh (IsManifold.chart_mem_maximalAtlas q) hφ (mem_chart_source _ q) b h0)

section Main

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] {h : M → ℝ}
  (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) (hp : IsProperMap h)

include hh hp

theorem localLift_of_singPart {c : ℝ} {K₀ K₁ : Set M} (hK : h ⁻¹' {c} = K₀ ∪ K₁)
    (hd : Disjoint K₀ K₁) (hc : IsCompact K₀) (hr : RegCurve h K₁ c) (hs : SingPart h c K₀) :
    ∃ X : M → ℝ × ℝ × ℝ, ∃ ε > 0, Good h X c ∧
      ∀ t', t' ≠ c → |t' - c| < ε → Good h X t' ∧ Cls h t' X := by
  classical
  obtain ⟨O, X₀, hO, hKO, a1, a2, a3, a4, ε, hε, a5⟩ := hs
  obtain ⟨Y₁, hY, hY5⟩ := exists_std hh hr 5
  obtain ⟨U₀, U₁, hU₀, hU₁, hKU₀, hKU₁, hU⟩ := SeparatedNhds.of_isCompact_isCompact hc hr.compact hd
  obtain ⟨O₁, hO₁, hKO₁, b1, b2⟩ := exists_open_nice (F := fun _ => Y₁) hh.continuous hr.compact
    (fun τ _ p hp => (hY.nice p hp).const_any hh τ) (fun τ _ p hp q hq _ he => hY.inj hp hq he)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  set A : Set M := O ∩ U₀ with hA
  have hAo : IsOpen A := hO.inter hU₀
  have hKA : K₀ ⊆ A := fun p hp => ⟨hKO hp, hKU₀ hp⟩
  set P : M → Prop := fun q => q ∈ O₁ ∧ q ∈ U₁ ∧ Reg h q ∧ (∀ᶠ r in 𝓝 q, OnCirc (Y₁ r)) ∧
    (5 : ℝ) ≤ (Y₁ q).1 with hP
  have hPK : ∀ p ∈ K₁, ∀ᶠ q in 𝓝 p, P q := by
    intro p hp
    filter_upwards [hO₁.mem_nhds (hKO₁ hp), hU₁.mem_nhds (hKU₁ hp), (hr.reg p hp).eventually hh,
      (hY.circ p hp).eventually_nhds, hY5 p hp] with q h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, by exact_mod_cast h5⟩
  have hnA : ∀ q, P q → ∀ᶠ r in 𝓝 q, r ∉ A := by
    intro q hq
    filter_upwards [hU₁.mem_nhds hq.2.1] with r hr hrA
    exact Set.disjoint_left.mp hU hrA.2 hr
  obtain ⟨δ, hδ, hδP⟩ := eventually_level hp (P := fun q => q ∈ A ∨ P q) (t := c) (by
    intro p hpc
    have : p ∈ K₀ ∪ K₁ := hK ▸ hpc
    rcases this with h1 | h1
    · filter_upwards [hAo.mem_nhds (hKA h1)] with q hq using Or.inl hq
    · filter_upwards [hPK p h1] with q hq using Or.inr hq)
  set X : M → ℝ × ℝ × ℝ := fun q => if q ∈ A then X₀ q else Y₁ q with hX
  have hXA : ∀ q ∈ A, ∀ᶠ r in 𝓝 q, X₀ r = X r := by
    intro q hq
    filter_upwards [hAo.mem_nhds hq] with r hr
    simp only [hX, hr, ite_true]
  have hXP : ∀ q, P q → ∀ᶠ r in 𝓝 q, Y₁ r = X r := by
    intro q hq
    filter_upwards [hnA q hq] with r hr
    simp only [hX, hr, ite_false]
  have hgood : Good h X c := by
    have hside : ∀ p, h p = c → p ∈ K₀ ∨ p ∈ K₁ := fun p hpc => by
      have : p ∈ K₀ ∪ K₁ := hK ▸ hpc
      exact this
    have v0 : ∀ p ∈ K₀, X p = X₀ p := fun p hp => ((hXA p (hKA hp)).self_of_nhds).symm
    have v1 : ∀ p ∈ K₁, X p = Y₁ p := fun p hp => ((hXP p (hPK p hp).self_of_nhds).self_of_nhds).symm
    have hne : ∀ p ∈ K₀, ∀ q ∈ K₁, X p ≠ X q := by
      intro p hp q hq he
      rw [v0 p hp, v1 q hq] at he
      have h1 := a3 p hp
      have h2 := (hPK q hq).self_of_nhds.2.2.2.2
      rw [he] at h1
      linarith
    refine ⟨fun p hpc => ?_, fun p hpc q hqc he => ?_⟩
    · rcases hside p hpc with h1 | h1
      · exact (a1 p h1).congr ((continuousAt_snd (p := ((0 : ℝ), p))).eventually (hXA p (hKA h1)))
      · exact (hY.nice p h1).congr
          ((continuousAt_snd (p := ((0 : ℝ), p))).eventually (hXP p (hPK p h1).self_of_nhds))
    · rcases hside p hpc with h1 | h1 <;> rcases hside q hqc with h2 | h2
      · exact a2 h1 h2 (by rw [← v0 p h1, ← v0 q h2, he])
      · exact absurd he (hne p h1 q h2)
      · exact absurd he.symm (hne q h2 p h1)
      · exact hY.inj h1 h2 (by rw [← v1 p h1, ← v1 q h2, he])
  refine ⟨X, min ε δ, lt_min hε hδ, hgood, fun t htc ht => ?_⟩
  have ht1 : |t - c| < ε := ht.trans_le (min_le_left _ _)
  have ht2 : |t - c| < δ := ht.trans_le (min_le_right _ _)
  have hside : ∀ p, h p = t → p ∈ A ∨ P p := fun p hpt => hδP p (by rw [hpt]; exact ht2)
  obtain ⟨F₀, c1, c2, c3, c4, c5⟩ := a5 t htc ht1
  set F : ℝ → M → ℝ × ℝ × ℝ := fun τ q => if q ∈ A then F₀ τ q else Y₁ q with hF
  have hFA : ∀ τ, ∀ q ∈ A, ∀ᶠ z : ℝ × M in 𝓝 (τ, q), F₀ z.1 z.2 = F z.1 z.2 := by
    intro τ q hq
    filter_upwards [(continuousAt_snd (p := (τ, q))).eventually_mem (hAo.mem_nhds hq)] with z hz
    simp only [hF, hz, ite_true]
  have hFP : ∀ τ q, P q → ∀ᶠ z : ℝ × M in 𝓝 (τ, q), Y₁ z.2 = F z.1 z.2 := by
    intro τ q hq
    filter_upwards [(continuousAt_snd (p := (τ, q))).eventually (hnA q hq)] with z hz
    simp only [hF, hz, ite_false]
  have n1 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ h ⁻¹' {t}, Nice h F τ p := by
    intro τ hτ p hpt
    rcases hside p hpt with h1 | h1
    · exact (c1 τ hτ p h1.1 hpt).congr (hFA τ p h1)
    · exact Nice.congr (F := fun _ => Y₁) (b1 τ hτ p h1.1) (hFP τ p h1)
  have n2 : ∀ τ ∈ Icc (0 : ℝ) 1, InjOn (F τ) (h ⁻¹' {t}) := by
    intro τ hτ p hpt q hqt he
    have hne : ∀ p q, h p = t → p ∈ A → P q → F τ p ≠ F τ q := by
      intro p q hpt hp hq he
      rw [← (hFA τ p hp).self_of_nhds, ← (hFP τ q hq).self_of_nhds] at he
      have h1 := c5 τ hτ p hp.1 hpt
      have h2 := hq.2.2.2.2
      simp only at he
      rw [he] at h1
      linarith
    rcases hside p hpt with h1 | h1 <;> rcases hside q hqt with h2 | h2
    · refine c2 τ hτ p h1.1 q h2.1 hpt hqt ?_
      rw [← (hFA τ p h1).self_of_nhds, ← (hFA τ q h2).self_of_nhds] at he
      exact he
    · exact absurd he (hne p q hpt h1 h2)
    · exact absurd he.symm (hne q p hqt h2 h1)
    · refine b2 τ hτ p h1.1 q h2.1 ((show h p = t from hpt).trans (show h q = t from hqt).symm) ?_
      rw [← (hFP τ p h1).self_of_nhds, ← (hFP τ q h2).self_of_nhds] at he
      exact he
  have n3 : ∀ p ∈ h ⁻¹' {t}, ∀ᶠ q in 𝓝 p, F 0 q = X q := by
    intro p hpt
    rcases hside p hpt with h1 | h1
    · filter_upwards [c3 p h1.1 hpt, hAo.mem_nhds h1] with q d1 d2
      simp only [hF, hX, show q ∈ A from d2, ite_true]
      exact d1
    · filter_upwards [hnA p h1] with q d1
      simp only [hF, hX, d1, ite_false]
  have hiso : IsoOn h (h ⁻¹' {t}) X (F 1) := ⟨F, n1, n2, n3, fun _ _ => Eventually.of_forall fun _ => rfl⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨⟨fun p hpt => ?_, fun p hpt q hqt he => n2 0 m0 hpt hqt ?_⟩, ⟨⟨isCompact_level hp t,
    fun p hp => hp, fun p hpt => ?_, fun p _ => Eventually.of_forall fun q hq => hq⟩, F 1,
    ⟨fun p hpt => (n1 1 m1 p hpt).slice hh, n2 1 m1, fun p hpt => ?_⟩, hiso⟩⟩
  · exact ((n1 0 m0 p hpt).slice hh).congr
      ((continuousAt_snd (p := ((0 : ℝ), p))).eventually (n3 p hpt))
  · rw [(n3 p hpt).self_of_nhds, (n3 q hqt).self_of_nhds, he]
  · rcases hside p hpt with h1 | h1
    · exact a4 p h1.1 (by rw [show h p = t from hpt]; exact htc)
    · exact h1.2.2.1
  · rcases hside p hpt with h1 | h1
    · filter_upwards [c4 p h1.1 hpt, hAo.mem_nhds h1] with q d1 d2
      simp only [hF, show q ∈ A from d2, ite_true]
      exact d1
    · filter_upwards [hnA p h1, h1.2.2.2.1] with q d1 d2
      simp only [hF, d1, ite_false]
      exact d2

/-- The lift, from singular parts at every height. -/
theorem exists_lift (hb : BddBelow (range h))
    (H : ∀ c, ∃ K₀ K₁ : Set M, h ⁻¹' {c} = K₀ ∪ K₁ ∧ Disjoint K₀ K₁ ∧ IsCompact K₀ ∧
      RegCurve h K₁ c ∧ SingPart h c K₀) : ∃ X : M → ℝ × ℝ × ℝ, ∀ t, Good h X t := by
  refine exists_good (Cls := Cls h) hh hp (fun c => ?_) ?_ ?_ hb
  · obtain ⟨K₀, K₁, h1, h2, h3, h4, h5⟩ := H c
    exact localLift_of_singPart hh hp h1 h2 h3 h4 h5
  · rintro t X Y ⟨hr, A, hA, hXA⟩ ⟨-, B, hB, hYB⟩
    exact hXA.trans hh ((Std.isoOn hh hr hA hB).trans hh (hYB.symm hh))
  · rintro t X Y ⟨hr, A, hA, F, f1, f2, f3, f4⟩ hXY
    refine ⟨hr, A, hA, F, f1, f2, fun p hp => ?_, f4⟩
    filter_upwards [f3 p hp, hXY p hp] with q a b using a.trans b

end Main

end SurfaceEmbedding.HeightLift
