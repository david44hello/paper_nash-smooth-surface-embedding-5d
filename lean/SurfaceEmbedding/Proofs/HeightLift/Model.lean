-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.HeightLift.Data
public import SurfaceEmbedding.Proofs.HeightLift.Sides

@[expose] public section

/-!
# Local lifts from maps on the singular part

A smooth map near the singular part of a level is a local lift if on each side of the level one of its
projections is star-shaped. All conditions are local at points and at pairs of points of the level.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- `e` is an immersion along the levels and injective on them, on the side `0 < s (h - c)` of the level
`c`, near `K₀`. -/
def SideData {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (h : M → ℝ) (c s : ℝ) (K₀ : Set M)
    (e : M → W) : Prop :=
  (∀ p ∈ K₀, ∀ᶠ q in 𝓝 p, 0 < s * (h q - c) → Nice h (fun _ => e) 0 q) ∧
    ∀ p ∈ K₀, ∀ p' ∈ K₀, ∀ᶠ z : M × M in 𝓝 (p, p'), 0 < s * (h z.1 - c) → h z.1 = h z.2 →
      e z.1 = e z.2 → z.1 = z.2

/-- The conditions for `SideData` at the saddle and at the other points. -/
theorem sideData_of [T2Space M] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : M → ℝ}
    (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) {c s : ℝ} {K₀ : Set M} {e : M → W} {m : M}
    (h1 : ∀ p ∈ K₀, p ≠ m → Nice h (fun _ => e) 0 p)
    (h2 : ∀ p ∈ K₀, ∀ p' ∈ K₀, p ≠ m → p' ≠ m → e p = e p' → p = p')
    (h3 : ∀ᶠ q in 𝓝 m, 0 < s * (h q - c) → Nice h (fun _ => e) 0 q)
    (h4 : ∀ᶠ z : M × M in 𝓝 (m, m), 0 < s * (h z.1 - c) → h z.1 = h z.2 → e z.1 = e z.2 → z.1 = z.2)
    (h5 : ∀ p ∈ K₀, p ≠ m → ∀ᶠ z : M × M in 𝓝 (m, p), 0 < s * (h z.1 - c) → e z.1 ≠ e z.2) :
    SideData h c s K₀ e := by
  have hslice : ∀ p : M, Tendsto (fun q : M => ((0 : ℝ), q)) (𝓝 p) (𝓝 (0, p)) := fun p =>
    (Continuous.prodMk_right (0 : ℝ)).continuousAt
  refine ⟨fun p hp => ?_, fun p hp p' hp' => ?_⟩
  · by_cases hpm : p = m
    · rw [hpm]; exact h3
    · filter_upwards [(hslice p).eventually ((h1 p hp hpm).eventually hh.continuous)] with q hq _
      exact hq
  · by_cases hpm : p = m <;> by_cases hpm' : p' = m
    · rw [hpm, hpm']; exact h4
    · rw [hpm]
      filter_upwards [h5 p' hp' hpm'] with z hz a _ b using absurd b (hz a)
    · rw [hpm']
      have hsw : Tendsto (Prod.swap : M × M → M × M) (𝓝 (p, m)) (𝓝 (m, p)) :=
        continuous_swap.tendsto (p, m)
      filter_upwards [hsw.eventually (h5 p hp hpm)] with z hz a b d
      exact absurd d.symm (hz (by change 0 < s * (h z.2 - c); rw [← b]; exact a))
    · by_cases hpp : p = p'
      · subst hpp
        have hsl : Tendsto (fun z : M × M => ((0 : ℝ), z.1, z.2)) (𝓝 (p, p)) (𝓝 (0, p, p)) :=
          (Continuous.prodMk_right (0 : ℝ)).continuousAt
        filter_upwards [hsl.eventually (h1 p hp hpm).locally_inj] with z hz _ a b using hz a b
      · have hne : e p ≠ e p' := fun h => hpp (h2 p hp p' hp' hpm hpm' h)
        have c1 : ContinuousAt e p := (h1 p hp hpm).1.of_const.self_of_nhds.continuousAt
        have c2 : ContinuousAt e p' := (h1 p' hp' hpm').1.of_const.self_of_nhds.continuousAt
        have c3 : ContinuousAt (fun z : M × M => e z.1 - e z.2) (p, p') :=
          (ContinuousAt.comp (g := e) c1 continuousAt_fst).sub
            (ContinuousAt.comp (g := e) c2 continuousAt_snd)
        filter_upwards [c3.eventually_ne (sub_ne_zero.mpr hne)] with z hz _ _ a
        exact absurd (sub_eq_zero.mpr a) hz

section Sing

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] {h : M → ℝ} (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
  {c : ℝ} {K₀ : Set M} {X : M → ℝ × ℝ × ℝ}

/-- One of the projections of `X` is star-shaped on the side `s`. -/
def SideOK (h : M → ℝ) (c s : ℝ) (K₀ : Set M) (X : M → ℝ × ℝ × ℝ) : Prop :=
  (∃ μ : ℝ, (∀ p ∈ K₀, ∀ᶠ q in 𝓝 p, 0 < s * (h q - c) → projA μ (X q) ≠ 0) ∧
    SideData h c s K₀ fun q => nrm (projA μ (X q))) ∨
  ((∀ p ∈ K₀, ∀ᶠ q in 𝓝 p, 0 < s * (h q - c) → (X q).1 ≠ 0 ∧ (X q).2 ≠ 0) ∧
    SideData h c s K₀ fun q => invB (X q))

theorem exists_open_of_sideData {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {s : ℝ}
    (hK : IsCompact K₀) {e : M → W} (he : SideData h c s K₀ e) : ∃ O, IsOpen O ∧ K₀ ⊆ O ∧
      (∀ p ∈ O, 0 < s * (h p - c) → Nice h (fun _ => e) 0 p) ∧
      ∀ p ∈ O, ∀ q ∈ O, 0 < s * (h p - c) → h p = h q → e p = e q → p = q := by
  have h1 := eventually_nhdsSet_iff_forall.mpr he.1
  have h2 : ∀ᶠ z : M × M in 𝓝ˢ (K₀ ×ˢ K₀), 0 < s * (h z.1 - c) → h z.1 = h z.2 →
      e z.1 = e z.2 → z.1 = z.2 :=
    eventually_nhdsSet_iff_forall.mpr fun z hz => he.2 z.1 hz.1 z.2 hz.2
  obtain ⟨W₁, hW₁, hs₁, hp₁⟩ := eventually_nhdsSet_iff_exists.mp h1
  obtain ⟨W₂, hW₂, hs₂, hp₂⟩ := eventually_nhdsSet_iff_exists.mp h2
  obtain ⟨O₂, O₃, hO₂, hO₃, hK₃, hK₄, hOO⟩ := generalized_tube_lemma hK hK hW₂ hs₂
  refine ⟨W₁ ∩ (O₂ ∩ O₃), hW₁.inter (hO₂.inter hO₃), fun p hp => ⟨hs₁ hp, hK₃ hp, hK₄ hp⟩,
    fun p hp => hp₁ p hp.1, fun p hp q hq => hp₂ (p, q) (hOO ⟨hp.2.1, hq.2.2⟩)⟩

include hh

/-- On a side with a star-shaped projection the map is joined to a standard map. -/
theorem SideOK.exists_open {s : ℝ} (hK : IsCompact K₀)
    (hX : ∀ p ∈ K₀, SmF (fun _ => X) 0 p) (hX4 : ∀ p ∈ K₀, (X p).1 < 4) (hs : SideOK h c s K₀ X) :
    ∃ O, IsOpen O ∧ K₀ ⊆ O ∧ ∀ O' ⊆ O, ∀ t, 0 < s * (t - c) →
      ∃ Y, IsoIn h (O' ∩ h ⁻¹' {t}) {v | v.1 < 4} X Y ∧
        ∀ p ∈ O' ∩ h ⁻¹' {t}, ∀ᶠ q in 𝓝 p, OnCirc (Y q) := by
  have hslice : ∀ p : M, Tendsto (fun q : M => ((0 : ℝ), q)) (𝓝 p) (𝓝 (0, p)) := fun p =>
    (Continuous.prodMk_right (0 : ℝ)).continuousAt
  have a1 : ∀ p ∈ K₀, ∀ᶠ q in 𝓝 p, SmF (fun _ => X) 0 q ∧ (X q).1 < 4 := by
    intro p hp
    have h1 := (hslice p).eventually (hX p hp).eventually
    have h2 : ContinuousAt X p := (hX p hp).of_const.self_of_nhds.continuousAt
    filter_upwards [h1, h2.fst.eventually_mem (Iio_mem_nhds (hX4 p hp))] with q h3 h4 using ⟨h3, h4⟩
  rcases hs with ⟨μ, hw, he⟩ | ⟨hw, he⟩
  · obtain ⟨O₁, hO₁, hK₁, b1, b2⟩ := exists_open_of_sideData hK he
    obtain ⟨O₂, hO₂, hK₂, b3⟩ := eventually_nhdsSet_iff_exists.mp
      (eventually_nhdsSet_iff_forall.mpr fun p hp => (a1 p hp).and (hw p hp))
    refine ⟨O₁ ∩ O₂, hO₁.inter hO₂, fun p hp => ⟨hK₁ hp, hK₂ hp⟩, fun O' hO' t ht => ?_⟩
    have hside : ∀ p ∈ O' ∩ h ⁻¹' {t}, 0 < s * (h p - c) := fun p hp => by
      rw [show h p = t from hp.2]; exact ht
    refine isoIn_star μ hh (fun p hp => (b3 p (hO' hp.1).2).1.1)
      (fun p hp => (b3 p (hO' hp.1).2).2 (hside p hp)) (fun p hp => (b3 p (hO' hp.1).2).1.2)
      (fun p hp => b1 p (hO' hp.1).1 (hside p hp)) fun p hp q hq heq => ?_
    exact b2 p (hO' hp.1).1 q (hO' hq.1).1 (hside p hp)
      ((show h p = t from hp.2).trans (show h q = t from hq.2).symm) heq
  · obtain ⟨O₁, hO₁, hK₁, b1, b2⟩ := exists_open_of_sideData hK he
    obtain ⟨O₂, hO₂, hK₂, b3⟩ := eventually_nhdsSet_iff_exists.mp
      (eventually_nhdsSet_iff_forall.mpr fun p hp => (a1 p hp).and (hw p hp))
    refine ⟨O₁ ∩ O₂, hO₁.inter hO₂, fun p hp => ⟨hK₁ hp, hK₂ hp⟩, fun O' hO' t ht => ?_⟩
    have hside : ∀ p ∈ O' ∩ h ⁻¹' {t}, 0 < s * (h p - c) := fun p hp => by
      rw [show h p = t from hp.2]; exact ht
    refine isoIn_two hh (fun p hp => (b3 p (hO' hp.1).2).1.1)
      (fun p hp => ((b3 p (hO' hp.1).2).2 (hside p hp)).1)
      (fun p hp => ((b3 p (hO' hp.1).2).2 (hside p hp)).2) (fun p hp => (b3 p (hO' hp.1).2).1.2)
      (fun p hp => b1 p (hO' hp.1).1 (hside p hp)) fun p hp q hq heq => ?_
    exact b2 p (hO' hp.1).1 q (hO' hq.1).1 (hside p hp)
      ((show h p = t from hp.2).trans (show h q = t from hq.2).symm) heq

theorem singPart_of_sides (hK : IsCompact K₀) (hN : ∀ p ∈ K₀, Nice h (fun _ => X) 0 p)
    (hi : InjOn X K₀) (hX4 : ∀ p ∈ K₀, (X p).1 < 4)
    (hr : ∀ p ∈ K₀, ∀ᶠ q in 𝓝 p, h q ≠ c → Reg h q) (h1 : SideOK h c 1 K₀ X)
    (h2 : SideOK h c (-1) K₀ X) : SingPart h c K₀ := by
  obtain ⟨O₁, hO₁, hK₁, b1⟩ := h1.exists_open hh hK (fun p hp => (hN p hp).1) hX4
  obtain ⟨O₂, hO₂, hK₂, b2⟩ := h2.exists_open hh hK (fun p hp => (hN p hp).1) hX4
  obtain ⟨O₃, hO₃, hK₃, b3⟩ := eventually_nhdsSet_iff_exists.mp (eventually_nhdsSet_iff_forall.mpr hr)
  refine ⟨O₁ ∩ (O₂ ∩ O₃), X, hO₁.inter (hO₂.inter hO₃), fun p hp => ⟨hK₁ hp, hK₂ hp, hK₃ hp⟩, hN, hi,
    hX4, fun p hp => b3 p hp.2.2, 1, one_pos, fun t htc _ => ?_⟩
  have key : ∃ Y, IsoIn h ((O₁ ∩ (O₂ ∩ O₃)) ∩ h ⁻¹' {t}) {v | v.1 < 4} X Y ∧
      ∀ p ∈ (O₁ ∩ (O₂ ∩ O₃)) ∩ h ⁻¹' {t}, ∀ᶠ q in 𝓝 p, OnCirc (Y q) := by
    rcases lt_or_gt_of_ne htc with h3 | h3
    · exact b2 _ (fun p hp => hp.2.1) t (by linarith)
    · exact b1 _ (fun p hp => hp.1) t (by linarith)
  obtain ⟨Y, ⟨F, f1, f2, f3, f4, f5⟩, hY⟩ := key
  refine ⟨F, fun τ hτ p hp hpt => f1 τ hτ p ⟨hp, hpt⟩,
    fun τ hτ p hp q hq hpt hqt he => f2 τ hτ ⟨hp, hpt⟩ ⟨hq, hqt⟩ he,
    fun p hp hpt => f3 p ⟨hp, hpt⟩, fun p hp hpt => ?_, fun τ hτ p hp hpt => f5 τ hτ p ⟨hp, hpt⟩⟩
  filter_upwards [(f4 p ⟨hp, hpt⟩).eventually_nhds, hY p ⟨hp, hpt⟩] with q h3 h4
  rw [h3.self_of_nhds]
  exact h4

end Sing

/-- Critical points of a Morse function are isolated. -/
theorem eventually_reg [IsManifold (𝓡 2) ∞ M] {h : M → ℝ} (hm : IsMorse h) (p : M) :
    ∀ᶠ q in 𝓝 p, q ≠ p → Reg h q := by
  by_cases hp : Reg h p
  · exact (hp.eventually hm.1).mono fun q hq _ => hq
  set φ := chartAt (E 2) p with hφd
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hps : p ∈ φ.source := mem_chart_source _ p
  have hd : fderiv ℝ (h ∘ φ.symm) (φ p) = 0 := by
    by_contra h1; exact hp h1
  have hinj := hm.2 p ((fderiv_chart_eq hm.1 p).symm.trans hd)
  have s1 : ContDiffAt ℝ ∞ (h ∘ φ.symm) (φ p) :=
    (ContMDiffAt.comp (φ p) (hm.1 _) ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hps)))).contDiffAt
  have h2 := ((s1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨C, hC, hanti⟩ := LinearMap.exists_antilipschitzWith
    (fderiv ℝ (fderiv ℝ (h ∘ φ.symm)) (φ p)).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  have h3 := h2.eventually_ne (c := 0) ⟨C, hanti⟩
  rw [eventually_nhdsWithin_iff] at h3
  filter_upwards [(φ.continuousAt hps).eventually h3, φ.open_source.mem_nhds hps] with q a b hq h0
  refine a ?_ (fderiv_zero_of_chart hm.1 (IsManifold.chart_mem_maximalAtlas q) hφ
    (mem_chart_source _ q) b h0)
  exact fun he => hq (φ.injOn b hps he)

section Extend

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] {h : M → ℝ} {c : ℝ} {s : M}
  {x y : M → ℝ} {A B : ℝ → ℝ} {σ : ℝ} {K₀ : Set M} {β : Fin 2 → ℝ → M}

/-- A smooth map with given values along the arcs and near the saddle. -/
theorem SadData.exists_map (D : SadData h c s x y A B σ K₀ β) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {arc : Fin 2 → ℝ → V} (ha : ∀ k, ContDiff ℝ ∞ (arc k)) {Ξ : ℝ × ℝ → V}
    (hΞ : ContDiff ℝ ∞ Ξ) (hc : ∀ᶠ q in 𝓝 s, ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, β k t = q →
      arc k t = Ξ (x q, y q)) :
    ∃ X : M → V, (∀ p, SmF (fun _ => X) 0 p) ∧ (∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, X (β k t) = arc k t) ∧
      ∀ᶠ q in 𝓝 s, X q = Ξ (x q, y q) := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E 2) M
  obtain ⟨U, hU, hUo, hsU⟩ := eventually_nhds_iff.mp (hc.and (D.xs.and D.ys))
  obtain ⟨N, hN, hNc, hNU⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds hsU)
  have hKc : IsClosed K₀ := D.compact.isClosed
  set t : M → Set V := fun q => {v | (q ∈ N → v = Ξ (x q, y q)) ∧
    ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, β k t = q → v = arc k t} with ht
  have hconv : ∀ q, Convex ℝ (t q) := by
    intro q v hv w hw a b _ _ hab
    refine ⟨fun hq => ?_, fun k t ht hq => ?_⟩
    · rw [hv.1 hq, hw.1 hq, ← add_smul, hab, one_smul]
    · rw [hv.2 k t ht hq, hw.2 k t ht hq, ← add_smul, hab, one_smul]
  have hloc : ∀ q : M, ∃ U ∈ 𝓝 q, ∃ g : M → V, ContMDiffOn (𝓡 2) 𝓘(ℝ, V) ∞ g U ∧
      ∀ q' ∈ U, g q' ∈ t q' := by
    intro q
    by_cases hqU : q ∈ U
    · refine ⟨U, hUo.mem_nhds hqU, fun q => Ξ (x q, y q), fun q' hq' => ?_, fun q' hq' =>
        ⟨fun _ => rfl, fun k t ht he => ((hU q' hq').1 k t ht he).symm⟩⟩
      exact (ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) q' (g := Ξ) (f := fun q => (x q, y q))
        hΞ.contDiffAt.contMDiffAt ((hU q' hq').2.1.prodMk_space (hU q' hq').2.2)).contMDiffWithinAt
    · have hqN : q ∉ N := fun h => hqU (hNU h)
      have hqs : q ≠ s := fun h => hqU (h ▸ hsU)
      by_cases hqK : q ∈ K₀
      · obtain ⟨k, t, ht, rfl⟩ := D.cover q hqK hqs
        obtain ⟨g, g1, g2⟩ := D.inverse k t ht
        refine ⟨_, (g1.and (g2.and (hNc.isOpen_compl.mem_nhds hqN))), fun q => arc k (g q),
          fun q' hq' => ?_, fun q' hq' => ⟨fun h => absurd h hq'.2.2, fun l t' ht' he => ?_⟩⟩
        · exact (ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) q' (g := arc k) (f := g)
            (ha k).contDiffAt.contMDiffAt hq'.1).contMDiffWithinAt
        · have h1 := hq'.2.1 (by rw [← he]; exact D.sub _ (D.βmem l t' ht').1)
          obtain ⟨rfl, h2⟩ := D.βinj k l _ h1.1 t' ht' (h1.2.trans he.symm)
          rw [← h2]
      · refine ⟨K₀ᶜ ∩ Nᶜ, (hKc.isOpen_compl.inter hNc.isOpen_compl).mem_nhds ⟨hqK, hqN⟩,
          fun _ => 0, contMDiffOn_const, fun q' hq' => ⟨fun h => absurd h hq'.2, fun l t' ht' he => ?_⟩⟩
        exact absurd (he ▸ (D.βmem l t' ht').1) hq'.1
  obtain ⟨X, hX⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡 2) (n := (⊤ : ℕ∞)) hconv hloc
  refine ⟨X, fun p => smF_const (Eventually.of_forall fun q => X.contMDiff q),
    fun k t ht => (hX _).2 k t ht rfl, ?_⟩
  filter_upwards [hN] with q hq using (hX q).1 hq

end Extend

end SurfaceEmbedding.HeightLift
