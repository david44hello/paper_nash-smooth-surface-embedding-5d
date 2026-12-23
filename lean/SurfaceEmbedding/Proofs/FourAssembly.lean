-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Steps
public import SurfaceEmbedding.Proofs.Isotopy
public import SurfaceEmbedding.Proofs.TensorBasics

@[expose] public section

/-!
# Theorem 1.2 and Corollary 1.3 from the propositions
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

theorem isOpenSurface_of_connected [ConnectedSpace M] (h : ¬ CompactSpace M) : IsOpenSurface M := by
  intro p hp
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hp
  exact h ⟨hp⟩

theorem exists_pos_le_of_compact [CompactSpace M] {η : M → ℝ} (hc : Continuous η)
    (h0 : ∀ p, 0 < η p) : ∃ ε > 0, ∀ p, ε ≤ η p := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨1, one_pos, fun p => isEmptyElim p⟩
  · obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
    exact ⟨η p, h0 p, fun q => hp (mem_univ q)⟩

/-- Theorem 1.2 for the first two cases: a unit normal field is given. -/
theorem four_of_normal [T2Space M] [SecondCountableTopology M] (h21 : Proposition21.{u})
    (hM : CompactSpace M ∨ IsOpenSurface M) (g : Met M) {f₀ n : M → E 4} (he : SmEmb f₀)
    (hs : Short g f₀) (hn : IsUnitNormalOn f₀ n univ) {η : M → ℝ} (hc : Continuous η)
    (h0 : ∀ p, 0 < η p) :
    ∃ f : M → E 4, IsoEmb g f ∧ (∀ p, dist (f p) (f₀ p) < η p) ∧ (CompactSpace M → Isotopic f₀ f) := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h21 M hM g f₀ n 0 (fun _ => 0) contMDiff_const
    (liftEmb_zero_iff.mpr he) hs hn η hc h0
  exact ⟨f, ⟨h2, (liftEmb_zero_iff.mp h1).2⟩, h3, fun hcomp => (h4 hcomp).isotopic⟩

/-- Theorem 1.2. -/
theorem theorem12 (h21 : Proposition21.{u}) (h31 : Proposition31.{u}) (hn0 : NormalOfEulerZero.{u})
    (hno : NormalOfOpen.{u}) : Theorem12.{u} := by
  intro M _ _ _ _ _ _ g f₀ he hs hcase η hc h0
  rcases hcase with hM | ⟨hM, h2⟩ | hK
  · obtain ⟨n, hn⟩ := hno M f₀ hM he.1
    exact four_of_normal h21 (Or.inr hM) g he hs hn hc h0
  · obtain ⟨n, hn⟩ := hn0 M f₀ he.1 h2
    exact four_of_normal h21 (Or.inl hM) g he hs hn hc h0
  · by_cases hM : CompactSpace M
    · obtain ⟨ε, hε, hεη⟩ := exists_pos_le_of_compact hc h0
      obtain ⟨f, h1, h2, h3, h4⟩ := h31 M g f₀ 0 (fun _ => 0) contMDiff_const
        (liftEmb_zero_iff.mpr he) hs hK ε hε
      exact ⟨f, ⟨h2, (liftEmb_zero_iff.mp h1).2⟩, fun p => (h3 p).trans_le (hεη p),
        fun _ => h4.isotopic⟩
    · have hM' := isOpenSurface_of_connected hM
      obtain ⟨n, hn⟩ := hno M f₀ hM' he.1
      exact four_of_normal h21 (Or.inr hM') g he hs hn hc h0

/-- A fine approximation of an embedding that extends to the one-point compactification extends as
well. -/
theorem exists_onePoint_extension [T2Space M] {f f' : M → E 4} {G : OnePoint M → E 4}
    (hG : IsEmbedding G) (hGf : ∀ p : M, G p = f p) (hf' : Continuous f') (hinj : Function.Injective f')
    (hd : ∀ p, dist (f' p) (f p) < dist (f p) (G OnePoint.infty) / 2) :
    ∃ G' : OnePoint M → E 4, IsEmbedding G' ∧ ∀ p : M, G' p = f' p := by
  set y := G OnePoint.infty with hy
  have h1 : ∀ p, dist (f' p) y ≤ 2 * dist (f p) y := fun p => by
    have := dist_triangle (f' p) (f p) y
    have := hd p
    have := dist_nonneg (x := f p) (y := y)
    linarith
  have h2 : ∀ p, f' p ≠ y := fun p hp => by
    have h3 := hd p
    rw [hp, dist_comm] at h3
    have := dist_nonneg (x := f p) (y := y)
    linarith
  let G' : OnePoint M → E 4 := OnePoint.rec (C := fun _ => E 4) y f'
  have hG'c : Continuous G' := by
    rw [OnePoint.continuous_iff]
    refine ⟨?_, hf'⟩
    have h4 : Tendsto (fun p : M => dist (f p) y) (coclosedCompact M) (𝓝 0) := by
      have h5 := ((OnePoint.continuous_iff G).mp hG.continuous).1
      have h6 : Tendsto f (coclosedCompact M) (𝓝 y) := by
        refine h5.congr fun p => hGf p
      exact tendsto_iff_dist_tendsto_zero.mp h6
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) h1 ?_)
    simpa using h4.const_mul 2
  refine ⟨G', (hG'c.isClosedEmbedding ?_).isEmbedding, fun p => rfl⟩
  intro a b
  induction a using OnePoint.rec with
  | infty => induction b using OnePoint.rec with
    | infty => exact fun _ => rfl
    | coe b => exact fun h => absurd h.symm (h2 b)
  | coe a => induction b using OnePoint.rec with
    | infty => exact fun h => absurd h (h2 a)
    | coe b => exact fun h => congrArg _ (hinj h)

/-- Error below one keeps a map proper. -/
theorem IsProperMap.of_dist_lt [T2Space M] {n : ℕ} {f f' : M → E n} (hf : IsProperMap f)
    (hf' : Continuous f') (hd : ∀ p, dist (f' p) (f p) < 1) : IsProperMap f' := by
  rw [isProperMap_iff_tendsto_cocompact] at hf ⊢
  refine ⟨hf', ?_⟩
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded] at hf ⊢
  refine tendsto_atTop_mono (fun p => ?_) (tendsto_atTop_add_const_right _ (-1) hf.2)
  have h2 := norm_sub_norm_le (f p) (f' p)
  have h3 := hd p
  rw [dist_comm, dist_eq_norm] at h3
  linarith

/-- Corollary 1.3. -/
theorem corollary13 (h12 : Theorem12.{u}) (h21 : Proposition21.{u}) (h42 : Proposition42.{u})
    (hcs : ClosedStart.{u}) : Corollary13.{u} := by
  intro M _ _ _ _ _
  have hclasses : ClosedClasses M := by
    intro _ _ g hK
    suffices hall : ∀ f₀ : M → E 4, SmEmb f₀ → ∃ f : M → E 4, IsoEmb g f ∧ Isotopic f₀ f by
      obtain ⟨f₀, he⟩ := (hcs M).1
      obtain ⟨f, h1, -⟩ := hall f₀ he
      exact ⟨⟨f, h1⟩, hall⟩
    intro f₀ he
    obtain ⟨c, hc, hsc⟩ := exists_smul_short g he.1.1
    have he' : SmEmb fun p => c • f₀ p := by
      obtain ⟨H, -, -, h1, h2⟩ := Isotopic.smul he hc
      exact h1 ▸ h2 1 (right_mem_Icc.mpr zero_le_one)
    obtain ⟨f, h1, -, h3⟩ := h12 M inferInstance g _ he' hsc (Or.inr (Or.inr hK)) (fun _ => 1)
      continuous_const fun _ => one_pos
    exact ⟨f, h1, (Isotopic.smul he hc).trans (h3 inferInstance)⟩
  refine ⟨?_, ?_, ?_, hclasses⟩
  · intro _ hM g
    obtain ⟨⟨f₀, he, hs, -, G, hG, hGf⟩, -⟩ := h42 M hM g
    obtain ⟨f, h1, h2, -⟩ := h12 M inferInstance g f₀ he hs (Or.inl hM)
      (fun p => dist (f₀ p) (G OnePoint.infty) / 2)
      ((he.2.continuous.dist continuous_const).div_const 2) fun p => by
        have : f₀ p ≠ G OnePoint.infty := by
          rw [← hGf p]
          exact fun h => OnePoint.coe_ne_infty p (hG.injective h)
        have := dist_pos.mpr this
        positivity
    obtain ⟨G', hG', hGf'⟩ := exists_onePoint_extension hG hGf h1.2.continuous h1.2.injective h2
    refine ⟨f, h1, ?_, G', hG', hGf'⟩
    refine (isCompact_range hG'.continuous).isBounded.subset ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨p, hGf' p⟩
  · intro _ hM g hg
    obtain ⟨f₀, he, hs, hp⟩ := (h42 M hM g).2 hg
    obtain ⟨f, h1, h2, -⟩ := h12 M inferInstance g f₀ he hs (Or.inl hM) (fun _ => 1)
      continuous_const fun _ => one_pos
    exact ⟨f, h1, IsProperMap.of_dist_lt hp h1.2.continuous h2⟩
  · intro _ _ hRP g
    by_cases hK : ∃ p, gaussK g p < 0
    · exact (hclasses inferInstance inferInstance g hK).1
    · push_neg at hK
      obtain ⟨f₀, n, he, hn⟩ := (hcs M).2 g hK hRP
      obtain ⟨c, hc, hsc⟩ := exists_smul_short g he.1.1
      have he' : SmEmb fun p => c • f₀ p := by
        obtain ⟨H, -, -, h1, h2⟩ := Isotopic.smul he hc
        exact h1 ▸ h2 1 (right_mem_Icc.mpr zero_le_one)
      have hn' : IsUnitNormalOn (fun p => c • f₀ p) n univ := by
        refine ⟨⟨hn.1.1, fun p hp v => ?_⟩, hn.2⟩
        have h3 := hn.1.2 p hp v
        rw [he.1.1.dmap_const_mul c p]
        change inner ℝ (c • dmap f₀ p v) (n p) = 0
        rw [inner_smul_left, h3, mul_zero]
      obtain ⟨f, h1, -⟩ := four_of_normal h21 (Or.inl inferInstance) g he' hsc hn'
        (continuous_const (y := (1 : ℝ))) fun _ => one_pos
      exact ⟨f, h1⟩

end SurfaceEmbedding
