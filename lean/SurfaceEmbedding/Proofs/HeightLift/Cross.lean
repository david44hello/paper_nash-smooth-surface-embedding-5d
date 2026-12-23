-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.HeightLift.Morse

@[expose] public section

/-!
# The level of a saddle, lifted to a union of circles

The level of a saddle is a curve that crosses itself once. We lift one branch near the crossing to
height one in `M × ℝ`. The lifted level is a union of circles.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- Coordinates `(a, b)` near a saddle `s` with `h = c + a b`, and their inverse `ψ`. -/
structure SadCh (h : M → ℝ) (c : ℝ) (s : M) (a b : M → ℝ) (ψ : ℝ × ℝ → M) : Prop where
  level : h s = c
  a0 : a s = 0
  b0 : b s = 0
  as : ∀ᶠ q in 𝓝 s, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ a q
  bs : ∀ᶠ q in 𝓝 s, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ b q
  ψs : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ z
  left : ∀ᶠ q in 𝓝 s, ψ (a q, b q) = q
  right : ∀ᶠ z in 𝓝 0, a (ψ z) = z.1 ∧ b (ψ z) = z.2
  height : ∀ᶠ q in 𝓝 s, h q - c = a q * b q

section Chart

variable [IsManifold (𝓡 2) ∞ M] {h : M → ℝ} {s : M}

/-- A critical point is a point where the derivative in the chart vanishes. -/
theorem fderiv_chart_eq (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) (p : M) :
    fderiv ℝ (h ∘ (chartAt (E 2) p).symm) (chartAt (E 2) p p) = dfun h p := by
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) h p := (hh p).mdifferentiableAt (by simp)
  unfold dfun
  rw [mfderiv, if_pos h1]
  simp [writtenInExtChartAt, Function.comp_def]
  rfl

/-- A nondegenerate critical point is a definite point or a saddle. -/
theorem definite_or_sadCh (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) (hm : IsMorse h) (hs : dfun h s = 0) :
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ v, v ≠ 0 → 0 < σ * fderiv ℝ (fderiv ℝ
      (h ∘ (chartAt (E 2) s).symm)) (chartAt (E 2) s s) v v) ∨
    ∃ a b ψ, SadCh h (h s) s a b ψ := by
  set φ := chartAt (E 2) s with hφd
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas s
  have hp : s ∈ φ.source := mem_chart_source _ s
  have hT : φ s ∈ φ.target := φ.map_source hp
  have hH : ∀ᶠ x in 𝓝 (φ s), ContDiffAt ℝ ∞ (h ∘ φ.symm) x := by
    filter_upwards [φ.open_target.mem_nhds hT] with x hx
    exact (ContMDiffAt.comp x (hh _) ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds hx))).contDiffAt
  have hd : fderiv ℝ (h ∘ φ.symm) (φ s) = 0 := (fderiv_chart_eq hh s).trans hs
  rcases definite_or_saddle hH hd (hm.2 s hs) with h1 | ⟨p, hps, hp0, hpH, L, hL⟩
  · exact Or.inl h1
  · right
    obtain ⟨Φ, hΦ, hΦ0, -, hΦs⟩ := exists_local_inverse L hps hL
    have h0t : (0 : ℝ × ℝ) ∈ Φ.target := by
      rw [← hp0, ← hΦ]; exact Φ.map_source hΦ0
    have hinv : Φ.symm 0 = φ s := by
      rw [← hp0, ← hΦ]; exact Φ.left_inv hΦ0
    have hφc : Tendsto φ (𝓝 s) (𝓝 (φ s)) := φ.continuousAt hp
    have hΦc : Tendsto Φ.symm (𝓝 0) (𝓝 (φ s)) := by
      have := (Φ.continuousAt_symm h0t).tendsto
      rwa [hinv] at this
    have hφs : ∀ᶠ q in 𝓝 s, ContMDiffAt (𝓡 2) (𝓡 2) ∞ φ q := by
      filter_upwards [φ.open_source.mem_nhds hp] with q hq
      exact (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hq)
    have hpφ : ∀ᶠ q in 𝓝 s, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q => p (φ q)) q := by
      filter_upwards [hφs, hφc.eventually hps] with q h1 h2
      exact ContMDiffAt.comp (I' := 𝓡 2) q (g := p) (f := φ) h2.contMDiffAt h1
    refine ⟨fun q => (p (φ q)).1, fun q => (p (φ q)).2, fun z => φ.symm (Φ.symm z), rfl, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · simp [hp0]
    · simp [hp0]
    · filter_upwards [hpφ] with q hq
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) q (g := fun z : ℝ × ℝ => z.1) (f := fun q => p (φ q))
        contDiffAt_fst.contMDiffAt hq
    · filter_upwards [hpφ] with q hq
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) q (g := fun z : ℝ × ℝ => z.2) (f := fun q => p (φ q))
        contDiffAt_snd.contMDiffAt hq
    · filter_upwards [Φ.open_target.mem_nhds h0t, hΦc.eventually (φ.open_target.mem_nhds hT)]
        with z h1 h2
      exact ContMDiffAt.comp (I' := 𝓡 2) z (g := φ.symm) (f := Φ.symm)
        ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_target.mem_nhds h2))
        (hΦs z h1).contMDiffAt
    · filter_upwards [φ.open_source.mem_nhds hp, hφc.eventually (Φ.open_source.mem_nhds hΦ0)]
        with q h1 h2
      change φ.symm (Φ.symm (p (φ q))) = q
      rw [← hΦ, Φ.left_inv h2, φ.left_inv h1]
    · filter_upwards [Φ.open_target.mem_nhds h0t, hΦc.eventually (φ.open_target.mem_nhds hT)]
        with z h1 h2
      have h3 : p (φ (φ.symm (Φ.symm z))) = z := by
        rw [φ.right_inv h2, ← hΦ, Φ.right_inv h1]
      exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
    · filter_upwards [φ.open_source.mem_nhds hp, hφc.eventually hpH] with q h1 h2
      simpa [φ.left_inv h1, φ.left_inv hp] using h2

end Chart

/-- The tent function of width `r`. -/
noncomputable def tent (r x : ℝ) : ℝ := max 0 (1 - |x| / r)

theorem continuous_tent (r : ℝ) : Continuous (tent r) := by unfold tent; fun_prop

theorem tent_zero (r : ℝ) : tent r 0 = 1 := by simp [tent]

theorem tent_eq_zero {r x : ℝ} (hr : 0 < r) (hx : r ≤ |x|) : tent r x = 0 := by
  have : 1 ≤ |x| / r := by rw [le_div_iff₀ hr]; linarith
  exact max_eq_left (by linarith)

/-- A set in `M × ℝ` that is the level `c` of `h`, with one branch at `s` lifted. -/
structure Lifted (h : M → ℝ) (c : ℝ) (s : M) (a b : M → ℝ) (ψ : ℝ × ℝ → M) (K : Set (M × ℝ)) :
    Prop where
  compact : IsCompact K
  level : ∀ P ∈ K, h P.1 = c
  top : ((s, 1) : M × ℝ) ∈ K
  bot : ((s, 0) : M × ℝ) ∈ K
  only : ∀ z : ℝ, (s, z) ∈ K → z = 0 ∨ z = 1
  lift : ∀ q, h q = c → q ≠ s → ∃ ζ : M → ℝ, (∀ᶠ q' in 𝓝 q, h q' = c → ContinuousWithinAt ζ (h ⁻¹' {c}) q') ∧
    (∀ᶠ q' in 𝓝 q, h q' = c → (q', ζ q') ∈ K) ∧ ∀ᶠ q' in 𝓝 q, ∀ z, (q', z) ∈ K → z = ζ q'
  topLine : ∃ z : ℝ → ℝ, Continuous z ∧ z 0 = 1 ∧ (∀ᶠ x in 𝓝 0, (ψ (x, 0), z x) ∈ K) ∧
    ∀ᶠ Q in 𝓝 ((s, 1) : M × ℝ), Q ∈ K → b Q.1 = 0 ∧ Q.2 = z (a Q.1)
  botLine : (∀ᶠ x in 𝓝 0, (ψ (0, x), (0 : ℝ)) ∈ K) ∧
    ∀ᶠ Q in 𝓝 ((s, 0) : M × ℝ), Q ∈ K → a Q.1 = 0 ∧ Q.2 = 0

theorem exists_lifted [T2Space M] {h : M → ℝ} (hc : Continuous h) {c : ℝ}
    (hK : IsCompact (h ⁻¹' {c})) {s : M} {a b : M → ℝ} {ψ : ℝ × ℝ → M} (H : SadCh h c s a b ψ) :
    ∃ K, Lifted h c s a b ψ K := by
  have h1 : ∀ᶠ q in 𝓝 s, ContinuousAt a q ∧ ContinuousAt b q ∧ ψ (a q, b q) = q ∧
      h q - c = a q * b q := by
    filter_upwards [H.as, H.bs, H.left, H.height] with q h1 h2 h3 h4
    exact ⟨h1.continuousAt, h2.continuousAt, h3, h4⟩
  obtain ⟨U, hU, hUo, hsU⟩ := eventually_nhds_iff.mp h1
  have hψ0 : ψ (0, 0) = s := by
    have := H.left.self_of_nhds
    rwa [H.a0, H.b0] at this
  have hψc : Tendsto ψ (𝓝 0) (𝓝 s) := by
    have := H.ψs.self_of_nhds.continuousAt.tendsto
    rwa [show ψ 0 = s from hψ0] at this
  have h2 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ContinuousAt ψ z ∧ (a (ψ z) = z.1 ∧ b (ψ z) = z.2) ∧ ψ z ∈ U := by
    filter_upwards [H.ψs, H.right, hψc.eventually (hUo.mem_nhds hsU)] with z h1 h2 h3
    exact ⟨h1.continuousAt, h2, h3⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h2
  have hbox : ∀ x y : ℝ, |x| < ε → |y| < ε → ContinuousAt ψ (x, y) ∧
      (a (ψ (x, y)) = x ∧ b (ψ (x, y)) = y) ∧ ψ (x, y) ∈ U := by
    intro x y hx hy
    refine hball ?_
    rw [Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq] using hx) (by simpa [Real.dist_eq] using hy)
  set r := ε / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by linarith
  -- the closed and the open box
  set N : Set M := ψ '' (Icc (-r) r ×ˢ Icc (-r) r) with hN
  have hNc : IsCompact N := by
    refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun z hz => ?_
    exact (hbox z.1 z.2 (lt_of_le_of_lt (abs_le.mpr hz.1) hrε)
      (lt_of_le_of_lt (abs_le.mpr hz.2) hrε)).1.continuousWithinAt
  have hNmem : ∀ q ∈ N, |a q| ≤ r ∧ |b q| ≤ r ∧ q ∈ U ∧ ψ (a q, b q) = q := by
    rintro _ ⟨z, hz, rfl⟩
    have h3 := hbox z.1 z.2 (lt_of_le_of_lt (abs_le.mpr hz.1) hrε)
      (lt_of_le_of_lt (abs_le.mpr hz.2) hrε)
    refine ⟨by rw [h3.2.1.1]; exact abs_le.mpr hz.1, by rw [h3.2.1.2]; exact abs_le.mpr hz.2, h3.2.2, ?_⟩
    rw [h3.2.1.1, h3.2.1.2]
  set V : Set M := {q | q ∈ U ∧ |a q| < r ∧ |b q| < r} with hV
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨hq, h3, h4⟩
    obtain ⟨c1, c2, -, -⟩ := hU q hq
    filter_upwards [hUo.mem_nhds hq, c1.abs.eventually_mem (Iio_mem_nhds h3),
      c2.abs.eventually_mem (Iio_mem_nhds h4)] with q' d1 d2 d3 using ⟨d1, d2, d3⟩
  have hsV : s ∈ V := ⟨hsU, by rw [H.a0, abs_zero]; exact hr0, by rw [H.b0, abs_zero]; exact hr0⟩
  have hVN : V ⊆ N := by
    rintro q ⟨hq, h3, h4⟩
    exact ⟨(a q, b q), ⟨abs_le.mp h3.le, abs_le.mp h4.le⟩, (hU q hq).2.2.1⟩
  have hNa : ContinuousOn a N := fun q hq => (hU q (hNmem q hq).2.2.1).1.continuousWithinAt
  have hNb : ContinuousOn b N := fun q hq => (hU q (hNmem q hq).2.2.1).2.1.continuousWithinAt
  have hNclosed : IsClosed N := hNc.isClosed
  set K₁ : Set (M × ℝ) := (fun q => (q, tent r (a q))) '' (N ∩ b ⁻¹' {0}) with hK₁
  set K₂ : Set (M × ℝ) := (fun q => (q, (0 : ℝ))) '' (N ∩ a ⁻¹' {0}) with hK₂
  set K₃ : Set (M × ℝ) := (fun q => (q, (0 : ℝ))) '' (h ⁻¹' {c} \ V) with hK₃
  have e1 : ∀ q z, (q, z) ∈ K₁ ↔ q ∈ N ∧ b q = 0 ∧ z = tent r (a q) := by
    intro q z
    constructor
    · rintro ⟨q', ⟨h3, h4⟩, h5⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
      exact ⟨h3, h4, rfl⟩
    · rintro ⟨h3, h4, rfl⟩
      exact ⟨q, ⟨h3, h4⟩, rfl⟩
  have e2 : ∀ q z, (q, z) ∈ K₂ ↔ q ∈ N ∧ a q = 0 ∧ z = 0 := by
    intro q z
    constructor
    · rintro ⟨q', ⟨h3, h4⟩, h5⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
      exact ⟨h3, h4, rfl⟩
    · rintro ⟨h3, h4, rfl⟩
      exact ⟨q, ⟨h3, h4⟩, rfl⟩
  have e3 : ∀ q z, (q, z) ∈ K₃ ↔ h q = c ∧ q ∉ V ∧ z = 0 := by
    intro q z
    constructor
    · rintro ⟨q', ⟨h3, h4⟩, h5⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
      exact ⟨h3, h4, rfl⟩
    · rintro ⟨h3, h4, rfl⟩
      exact ⟨q, ⟨h3, h4⟩, rfl⟩
  have hsN : s ∈ N := hVN hsV
  have hNh : ∀ q ∈ N, h q - c = a q * b q := fun q hq => (hU q (hNmem q hq).2.2.1).2.2.2
  refine ⟨K₁ ∪ K₂ ∪ K₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (IsCompact.union ?_ ?_).union ?_
    · have h3 : IsCompact (N ∩ b ⁻¹' {0}) :=
        hNc.of_isClosed_subset (hNb.preimage_isClosed_of_isClosed hNclosed isClosed_singleton)
          inter_subset_left
      refine h3.image_of_continuousOn (continuousOn_id.prodMk ?_)
      exact (continuous_tent r).comp_continuousOn (hNa.mono inter_subset_left)
    · have h3 : IsCompact (N ∩ a ⁻¹' {0}) :=
        hNc.of_isClosed_subset (hNa.preimage_isClosed_of_isClosed hNclosed isClosed_singleton)
          inter_subset_left
      exact h3.image (continuous_id.prodMk continuous_const)
    · exact (hK.diff hVo).image (continuous_id.prodMk continuous_const)
  · rintro ⟨q, z⟩ ((h3 | h3) | h3)
    · obtain ⟨h4, h5, -⟩ := (e1 q z).mp h3
      have := hNh q h4
      rw [h5, mul_zero] at this
      exact sub_eq_zero.mp this
    · obtain ⟨h4, h5, -⟩ := (e2 q z).mp h3
      have := hNh q h4
      rw [h5, zero_mul] at this
      exact sub_eq_zero.mp this
    · exact ((e3 q z).mp h3).1
  · exact Or.inl (Or.inl ((e1 s 1).mpr ⟨hsN, H.b0, by rw [H.a0, tent_zero]⟩))
  · exact Or.inl (Or.inr ((e2 s 0).mpr ⟨hsN, H.a0, rfl⟩))
  · rintro z ((h3 | h3) | h3)
    · right; rw [((e1 s z).mp h3).2.2, H.a0, tent_zero]
    · left; exact ((e2 s z).mp h3).2.2
    · exact absurd hsV ((e3 s z).mp h3).2.1
  · intro q hq hqs
    set B : Set M := {q | q ∈ U ∧ |a q| < ε ∧ |b q| < ε} with hB
    by_cases hqB : q ∈ N
    · -- near a point of the box, on one of the axes
      obtain ⟨n1, n2, n3, n4⟩ := hNmem q hqB
      obtain ⟨c1, c2, -, -⟩ := hU q n3
      have hprod : a q * b q = 0 := by rw [← hNh q hqB, hq, sub_self]
      have hBq : ∀ᶠ q' in 𝓝 q, q' ∈ U ∧ |a q'| < ε ∧ |b q'| < ε := by
        filter_upwards [hUo.mem_nhds n3, c1.abs.eventually_mem (Iio_mem_nhds (n1.trans_lt hrε)),
          c2.abs.eventually_mem (Iio_mem_nhds (n2.trans_lt hrε))] with q' d1 d2 d3 using ⟨d1, d2, d3⟩
      have hψr : ∀ x y, |x| ≤ r → |y| ≤ r → ψ (x, y) ∈ N := fun x y hx hy =>
        ⟨(x, y), ⟨abs_le.mp hx, abs_le.mp hy⟩, rfl⟩
      by_cases ha : a q = 0
      · -- on the second axis
        have hb : b q ≠ 0 := by
          intro hb
          rw [ha, hb, hψ0] at n4
          exact hqs n4.symm
        refine ⟨fun _ => 0, Eventually.of_forall fun q' _ => continuousWithinAt_const, ?_, ?_⟩
        · filter_upwards [hBq, c2.eventually_ne hb] with q' ⟨d1, d2, d3⟩ d4 d5
          have d6 : a q' = 0 := by
            have := (hU q' d1).2.2.2
            rw [d5, sub_self] at this
            exact (mul_eq_zero.mp this.symm).resolve_right d4
          by_cases d7 : q' ∈ V
          · exact Or.inl (Or.inr ((e2 _ _).mpr ⟨hVN d7, d6, rfl⟩))
          · exact Or.inr ((e3 _ _).mpr ⟨d5, d7, rfl⟩)
        · filter_upwards [c2.eventually_ne hb] with q' d1 z
          rintro ((h3 | h3) | h3)
          · exact absurd ((e1 _ _).mp h3).2.1 d1
          · exact ((e2 _ _).mp h3).2.2
          · exact ((e3 _ _).mp h3).2.2
      · -- on the first axis
        refine ⟨fun q' => tent r (a q'), ?_, ?_, ?_⟩
        · filter_upwards [hUo.mem_nhds n3] with q' d1 _
          exact ((continuous_tent r).continuousAt.comp (hU q' d1).1).continuousWithinAt
        · filter_upwards [hBq, c1.eventually_ne ha] with q' ⟨d1, d2, d3⟩ d4 d5
          have d6 : b q' = 0 := by
            have := (hU q' d1).2.2.2
            rw [d5, sub_self] at this
            exact (mul_eq_zero.mp this.symm).resolve_left d4
          by_cases d7 : q' ∈ V
          · exact Or.inl (Or.inl ((e1 _ _).mpr ⟨hVN d7, d6, rfl⟩))
          · refine Or.inr ((e3 _ _).mpr ⟨d5, d7, tent_eq_zero hr0 ?_⟩)
            by_contra d8
            exact d7 ⟨d1, not_le.mp d8, by rw [d6, abs_zero]; exact hr0⟩
        · filter_upwards [hBq, c1.eventually_ne ha] with q' ⟨d1, d2, d3⟩ d4 z
          rintro ((h3 | h3) | h3)
          · exact ((e1 _ _).mp h3).2.2
          · exact absurd ((e2 _ _).mp h3).2.1 d4
          · obtain ⟨d5, d7, rfl⟩ := (e3 _ _).mp h3
            have d6 : b q' = 0 := by
              have := (hU q' d1).2.2.2
              rw [d5, sub_self] at this
              exact (mul_eq_zero.mp this.symm).resolve_left d4
            refine (tent_eq_zero hr0 ?_).symm
            by_contra d8
            exact d7 ⟨d1, not_le.mp d8, by rw [d6, abs_zero]; exact hr0⟩
    · -- away from the box
      have hNq : ∀ᶠ q' in 𝓝 q, q' ∉ N := hNclosed.isOpen_compl.mem_nhds hqB
      refine ⟨fun _ => 0, Eventually.of_forall fun q' _ => continuousWithinAt_const, ?_, ?_⟩
      · filter_upwards [hNq] with q' d1 d2
        exact Or.inr ((e3 _ _).mpr ⟨d2, fun d3 => d1 (hVN d3), rfl⟩)
      · filter_upwards [hNq] with q' d1 z
        rintro ((h3 | h3) | h3)
        · exact absurd ((e1 _ _).mp h3).1 d1
        · exact absurd ((e2 _ _).mp h3).1 d1
        · exact ((e3 _ _).mp h3).2.2
  · refine ⟨tent r, continuous_tent r, tent_zero r, ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr0) hr0] with x hx
      have hx' : |x| < r := abs_lt.mpr hx
      have h3 := hbox x 0 (hx'.trans hrε) (by simpa using hε)
      refine Or.inl (Or.inl ((e1 _ _).mpr ⟨⟨(x, 0), ⟨⟨hx.1.le, hx.2.le⟩, by simpa using hr0.le⟩, rfl⟩,
        h3.2.1.2, by rw [h3.2.1.1]⟩))
    · have h3 : ∀ᶠ Q in 𝓝 ((s, 1) : M × ℝ), 0 < Q.2 :=
        continuousAt_snd.eventually_mem (Ioi_mem_nhds one_pos)
      filter_upwards [h3] with Q h4 h5
      rcases h5 with (h5 | h5) | h5
      · exact ⟨((e1 Q.1 Q.2).mp h5).2.1, ((e1 Q.1 Q.2).mp h5).2.2⟩
      · exact absurd ((e2 Q.1 Q.2).mp h5).2.2 h4.ne'
      · exact absurd ((e3 Q.1 Q.2).mp h5).2.2 h4.ne'
  · refine ⟨?_, ?_⟩
    · filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr0) hr0] with x hx
      have hx' : |x| < r := abs_lt.mpr hx
      have h3 := hbox 0 x (by simpa using hε) (hx'.trans hrε)
      exact Or.inl (Or.inr ((e2 _ _).mpr ⟨⟨(0, x), ⟨by simpa using hr0.le, ⟨hx.1.le, hx.2.le⟩⟩, rfl⟩,
        h3.2.1.1, rfl⟩))
    · have h3 : ∀ᶠ Q in 𝓝 ((s, 0) : M × ℝ), Q.2 < 1 / 2 :=
        continuousAt_snd.eventually_mem (Iio_mem_nhds (by norm_num))
      have h4 : ∀ᶠ Q in 𝓝 ((s, 0) : M × ℝ), Q.1 ∈ V :=
        continuousAt_fst.eventually_mem (hVo.mem_nhds hsV)
      have h5 : ∀ᶠ Q in 𝓝 ((s, 0) : M × ℝ), 1 / 2 < tent r (a Q.1) := by
        have h6 : ContinuousAt (fun q => tent r (a q)) s :=
          (continuous_tent r).continuousAt.comp (hU s hsU).1
        have h7 : ∀ᶠ q in 𝓝 s, 1 / 2 < tent r (a q) :=
          h6.eventually_mem (Ioi_mem_nhds (by rw [H.a0, tent_zero]; norm_num))
        exact (continuous_fst.tendsto ((s, 0) : M × ℝ)).eventually h7
      filter_upwards [h3, h4, h5] with Q d1 d2 d3 d4
      rcases d4 with (d4 | d4) | d4
      · have := ((e1 Q.1 Q.2).mp d4).2.2
        linarith
      · exact ⟨((e2 Q.1 Q.2).mp d4).2.1, ((e2 Q.1 Q.2).mp d4).2.2⟩
      · exact absurd d2 ((e3 Q.1 Q.2).mp d4).2.1

end SurfaceEmbedding.HeightLift
