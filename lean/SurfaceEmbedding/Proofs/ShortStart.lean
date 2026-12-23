-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Heights
public import SurfaceEmbedding.Proofs.TensorBasics
public import SurfaceEmbedding.Proofs.ShortStart.Exhaustion
public import SurfaceEmbedding.Proofs.ShortStart.Squeeze

@[expose] public section

/-!
# Proposition 4.2, short starting maps on open surfaces
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

namespace ShortStart

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

/-- A Morse function that tends to infinity is the first coordinate of an embedding. -/
theorem exists_lift [T2Space M] [SecondCountableTopology M] (h41 : Lemma41.{u}) {h : M → ℝ}
    (hm : IsMorse h) (hd : DistinctCriticalValues h) (h1 : ∀ p, 1 ≤ h p)
    (ht : Tendsto h (cocompact M) atTop) :
    ∃ f : M → E 4, SmEmb f ∧ (∀ p, f p 0 = h p) ∧ ∀ n : ℕ, IsCompact {p | f p 0 ≤ n} := by
  have hc : Continuous h := ContMDiff.continuous hm.1
  have hp : IsProperMap h :=
    isProperMap_iff_tendsto_cocompact.mpr ⟨hc, ht.mono_right atTop_le_cocompact⟩
  obtain ⟨X, -, hX, -⟩ := h41 M h hm hp ⟨1, by rintro _ ⟨p, rfl⟩; exact h1 p⟩ hd
  have h0 : ∀ p, withHeight h X p 0 = h p := fun p => rfl
  refine ⟨withHeight h X, hX, h0, fun n => ?_⟩
  have h2 : {p | withHeight h X p 0 ≤ n} = h ⁻¹' Icc 1 (n : ℝ) := by
    ext p
    exact ⟨fun hp => ⟨h1 p, hp⟩, fun hp => hp.2⟩
  rw [h2]
  exact hp.isCompact_preimage isCompact_Icc

omit [IsManifold (𝓡 2) ∞ M] in
/-- A continuous injective map without zeros that tends to zero at infinity is an embedding and
extends to the one-point compactification. -/
theorem exists_extension {F : M → E 4} (hF : Continuous F) (hinj : Function.Injective F)
    (hne : ∀ p, F p ≠ 0) (ht : Tendsto F (coclosedCompact M) (𝓝 0)) [T2Space M] :
    IsEmbedding F ∧ Bornology.IsBounded (range F) ∧
      ∃ G : OnePoint M → E 4, IsEmbedding G ∧ ∀ p : M, G p = F p := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E 2) M
  let G : OnePoint M → E 4 := OnePoint.rec (C := fun _ => E 4) 0 F
  have hGc : Continuous G := (OnePoint.continuous_iff G).mpr ⟨ht, hF⟩
  have hGi : Function.Injective G := by
    intro a b
    induction a using OnePoint.rec with
    | infty => induction b using OnePoint.rec with
      | infty => exact fun _ => rfl
      | coe b => exact fun h => absurd h.symm (hne b)
    | coe a => induction b using OnePoint.rec with
      | infty => exact fun h => absurd h (hne a)
      | coe b => exact fun h => congrArg _ (hinj h)
  have hG : IsEmbedding G := (hGc.isClosedEmbedding hGi).isEmbedding
  refine ⟨hG.comp OnePoint.isOpenEmbedding_coe.isEmbedding, ?_, G, hG, fun p => rfl⟩
  refine (isCompact_range hGc).isBounded.subset ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨p, rfl⟩

omit [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] in
/-- A continuous injective map whose first coordinate tends to infinity is a proper embedding. -/
theorem isEmbedding_of_tendsto [T2Space M] {F : M → E 4} (hF : Continuous F)
    (hinj : Function.Injective F) (ht : Tendsto (fun p => F p 0) (cocompact M) atTop) :
    IsEmbedding F ∧ IsProperMap F := by
  have h1 : IsProperMap F := by
    refine isProperMap_iff_tendsto_cocompact.mpr ⟨hF, ?_⟩
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono (fun p => (le_abs_self _).trans (abs_coord_le (F p) 0)) ht
  exact ⟨(IsClosedEmbedding.of_continuous_injective_isClosedMap hF hinj h1.isClosedMap).isEmbedding,
    h1⟩

/-- The norm of the map `(b(t), b(t) x)`. -/
theorem norm_squeeze_self_le {b : ℝ → ℝ} (hb : ∀ t, 0 < b t) (y : E 4) :
    ‖squeeze b b y‖ ≤ b (y 0) * (1 + ‖y‖) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_axis, Real.norm_of_nonneg (hb _).le, mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_drop_le y) (hb _).le)

end ShortStart

open ShortStart

/-- Proposition 4.2, first half, from Lemma 4.1 and the density of Morse functions. -/
theorem proposition42Bounded (h41 : Lemma41.{u}) (hM : MorseDensity.{u}) : Proposition42Bounded.{u} := by
  intro M _ _ _ _ _ _ _ g
  obtain ⟨h₀, hs, h2, ht₀⟩ := exists_smooth_exhaustion (M := M)
  obtain ⟨h, hm, hd, h1, ht, -⟩ := exists_morse hM g hs h2 ht₀ one_pos le_rfl
  obtain ⟨f, hf, hfh, hK⟩ := exists_lift h41 hm hd h1 ht
  obtain ⟨b, hb, hb0, hb1, hbe, hbd, hall⟩ := exists_squeeze g hf.1 hf.2.injective
    (fun p => by rw [hfh]; linarith [h1 p]) hK
  have hanti : StrictAnti b := strictAnti_of_deriv_neg hb1
  obtain ⟨himm, hinj, hshort⟩ := hall b hb hanti.injective (fun t => (hb1 t).ne) hbd
  have hne : ∀ p, squeeze b b (f p) ≠ 0 := fun p h0 => by
    have h3 := squeeze_coord_zero (β := b) (b := b) (f p)
    rw [h0] at h3
    exact (hb0 (f p 0)).ne h3
  have hlim : Tendsto (fun p => squeeze b b (f p)) (coclosedCompact M) (𝓝 0) := by
    rw [coclosedCompact_eq_cocompact]
    refine squeeze_zero_norm (fun p => (norm_squeeze_self_le hb0 (f p)).trans (hbe p)) ?_
    simp only [hfh]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  obtain ⟨h3, h4, h5⟩ := exists_extension (ContMDiff.continuous himm.1) hinj hne hlim
  exact ⟨_, ⟨himm, h3⟩, hshort, h4, h5⟩

/-- Proposition 4.2 from Lemma 4.1 and the named textbook facts. -/
theorem proposition42 (h41 : Lemma41.{u}) (hM : MorseDensity.{u}) (hHR : HopfRinow.{u})
    (hL : LipschitzSmoothing.{u}) : Proposition42.{u} := by
  intro M _ _ _ _ _ _ _ g
  refine ⟨proposition42Bounded h41 hM M ‹_› g, fun hg => ?_⟩
  · obtain ⟨h₀, hs, h2, ht₀, hd₀⟩ := exists_slow_exhaustion hHR hL g hg
    obtain ⟨h, hm, hd, h1, ht, hdh⟩ := exists_morse hM g hs h2 ht₀ (ε := 1 / 16) (by norm_num)
      (by norm_num)
    obtain ⟨f, hf, hfh, hK⟩ := exists_lift h41 hm hd h1 ht
    obtain ⟨b, hb, hb0, hb1, hbe, hbd, hall⟩ := exists_squeeze g hf.1 hf.2.injective
      (fun p => by rw [hfh]; linarith [h1 p]) hK
    have hfun : (fun p => f p 0) = h := funext hfh
    obtain ⟨himm, hinj, hshort⟩ := hall id contDiff_id Function.injective_id
      (fun t => by rw [deriv_id]; exact one_ne_zero) fun p v => by
        rw [deriv_id, one_mul, ← dfun_coord hf.1.1, hfun]
        have h3 := abs_sub_abs_le_abs_sub (dfun h p v) (dfun h₀ p v)
        linarith [hdh p v, hd₀ p v]
    have hlim : Tendsto (fun p => squeeze id b (f p) 0) (cocompact M) atTop := by
      simp only [squeeze_coord_zero, hfh]
      exact ht
    obtain ⟨h3, h4⟩ := isEmbedding_of_tendsto (ContMDiff.continuous himm.1) hinj hlim
    exact ⟨_, ⟨himm, h3⟩, hshort, h4⟩

end SurfaceEmbedding
