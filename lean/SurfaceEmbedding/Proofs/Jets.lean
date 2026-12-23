-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Decomposition
public import SurfaceEmbedding.Proofs.Jets.LiftNear
public import SurfaceEmbedding.Proofs.Jets.PhaseBands
public import SurfaceEmbedding.Proofs.Jets.PhaseGeneric

@[expose] public section

/-!
# Lemma 2.5, preparation of the second derivatives

The proof has three phases. At the marked points and then in thin bands along the circles we add
large multiples of squared functions along the normal. These changes are small in `C¹`, together with
the change of the metric. Then small generic changes remove the zeros of the second fundamental form.
All maps stay in a neighbourhood of `F` in the fine `C¹` topology where the lift is an embedding.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

namespace Jets

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The straight path between two close maps stays close. -/
theorem Net.Close.segment {κ : Type*} {N : Net M κ} {F F' : M → E 4} (hF : Smooth F) (hF' : Smooth F')
    (h : N.Close F F') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    N.Close F fun p => F p + t • (F' p - F p) := by
  have habs : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  intro k x hx
  have hxt := (N.chart k).open_target.mem_nhds (N.K_subset k hx)
  have d1 : DifferentiableAt ℝ (F ∘ (N.chart k).symm) x :=
    ((contDiffOn_read hF (N.chart_mem k)).contDiffAt hxt).differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ (F' ∘ (N.chart k).symm) x :=
    ((contDiffOn_read hF' (N.chart_mem k)).contDiffAt hxt).differentiableAt (by simp)
  obtain ⟨h1, h2⟩ := h k x hx
  refine ⟨?_, ?_⟩
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) habs).trans_lt h1
  · have h3 := (d1.hasFDerivAt.add ((d2.hasFDerivAt.sub d1.hasFDerivAt).const_smul t)).fderiv
    have h4 : fderiv ℝ ((fun p => F p + t • (F' p - F p)) ∘ (N.chart k).symm) x =
        fderiv ℝ (F ∘ (N.chart k).symm) x + t • (fderiv ℝ (F' ∘ (N.chart k).symm) x -
          fderiv ℝ (F ∘ (N.chart k).symm) x) := h3
    rw [h4, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) habs).trans_lt h2

/-- The straight path between two smooth maps is smooth in both variables. -/
theorem contMDiff_segment {F F' : M → E 4} (hF : Smooth F) (hF' : Smooth F') :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 4) ∞
      (fun z : ℝ × M => F z.2 + z.1 • (F' z.2 - F z.2)) := by
  have h1 : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 4) ∞ fun z : ℝ × M => F z.2 := hF.comp contMDiff_snd
  have h2 : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 4) ∞ fun z : ℝ × M => F' z.2 := hF'.comp contMDiff_snd
  have h3 : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × M => z.1 := contMDiff_fst
  exact h1.add (h3.smul (h2.sub h1))

end Jets

open Jets in
/-- Lemma 2.5. -/
theorem lemma25 : Paper.Lemma25.{u} := by
  intro M _ _ _ _ _ F n k u ι _ d P L O hu hF hP hPL hL hO hLO hn hd hdis hnz hbd hpos β
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 2)
  classical
  obtain ⟨κ, N, hN⟩ := exists_net_liftEmb hu hF
  -- the data
  have hc : Ctx N F n d P O := by
    refine ⟨hF.1, hn, hP.isClosed, hd, hdis, hO, fun p hp => ⟨fun i hi => hpos i p ⟨hi, hp⟩,
      fun i j hij hi hj => hbd.cross i j hij p ⟨⟨hi, hj⟩, hp⟩⟩, fun F' h1 h2 => ?_⟩
    exact ⟨(hN F' h1 h2).1.1, (hN F' h1 h2).2⟩
  -- two closed neighbourhoods of `L`
  obtain ⟨O₁, a1, a2, a3⟩ := normal_exists_closure_subset hL hO hLO
  obtain ⟨O₂, b1, b2, b3⟩ := normal_exists_closure_subset hL a1 a2
  -- the three phases
  obtain ⟨F₁, c1, c2⟩ := exists_marked (β := β) hc isClosed_closure a3
  obtain ⟨F₂, d1, d2⟩ := exists_bands hc c1 c2 isClosed_closure a3
  have hnz₂ : NonzeroOn F₂ (closure O₁) := fun p hp => by
    obtain ⟨v, w, hvw⟩ := hnz p (a3 hp)
    exact ⟨v, w, by rwa [secondForm_congr (d1.eq p hp)]⟩
  have hsub : closure O₂ ⊆ interior (closure O₁) := b3.trans (interior_maximal subset_closure a1)
  obtain ⟨F₃, e1, e2, e3⟩ := exists_nonzero hc (d1.mono (hsub.trans interior_subset)) d2
    isClosed_closure hnz₂ isClosed_closure hsub
  -- the normal
  have hν := hc.unitNormal e1
  set n' : M → E 4 := fun p => if p ∈ P then n p else transport F₃ n p with hn'
  have hn'P : ∀ p ∉ P, n' p = transport F₃ n p := fun p hp => ite_eq_right hp
  have hnormal : IsUnitNormalOn F₃ n' Pᶜ := by
    refine ⟨⟨hν.1.1.congr fun p hp => hn'P p hp, fun p hp v => ?_⟩, fun p hp => ?_⟩
    · rw [hn'P p hp]
      exact hν.1.2 p hp v
    · rw [hn'P p hp]
      exact hν.2 p hp
  have hpos' : ∀ i, ∀ p ∈ (d i).circle,
      0 < inner ℝ (secondForm F₃ p ((d i).Y p) ((d i).Y p)) (n' p) := by
    intro i p hp
    have hpP := hc.circle_notMem hp
    have hmem : secondForm F₃ p ((d i).Y p) ((d i).Y p) ∈ normalSpace F₃ p :=
      Submodule.starProjection_apply_mem _ _
    rw [hn'P p hpP, inner_transport_of_normal hmem]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hc.proj_ne_zero e1 hpP))) ((e2 p).1 i hp)
  have hne : ∀ i, ∀ p ∈ (d i).circle, secondForm F₃ p ((d i).Y p) ((d i).Y p) ≠ 0 := by
    intro i p hp h0
    have h1 := hpos' i p hp
    rw [h0, inner_zero_left] at h1
    exact lt_irrefl _ h1
  refine ⟨F₃, n', (hN F₃ e1.smooth e1.close).1, e3, hnormal, ⟨fun i p hp => hne i p hp.1,
    fun i p hp h0 => ?_, fun i j _ p hp => hpos' i p hp.1.1, fun i j hij p hp =>
    (e2 p).2 i j hij hp.1.1 hp.1.2⟩, e1.mapClose, e1.tenClose, ⟨O₂, b1, b2, fun p hp => ?_⟩,
    fun _ => ?_⟩
  · have h1 := hpos' i p hp.1
    have h2 : 0 < inner ℝ (‖secondForm F₃ p ((d i).Y p) ((d i).Y p)‖⁻¹ •
        secondForm F₃ p ((d i).Y p) ((d i).Y p)) (n' p) := by
      rw [real_inner_smul_left]
      exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hne i p hp.1))) h1
    rw [h0, inner_neg_left] at h2
    linarith [real_inner_self_nonneg (x := n' p)]
  · have h1 := e1.eq p (subset_closure hp)
    refine ⟨h1.eq_of_nhds, ?_⟩
    by_cases hpP : p ∈ P
    · exact ite_eq_left hpP
    · rw [hn'P p hpP, transport_congr h1]
      exact transport_self (hn.1.2 p hpP) (hn.2 p hpP)
  · refine ⟨fun t p => F p + t • (F₃ p - F p), contMDiff_segment hF.1.1 e1.smooth, ?_, ?_,
      fun t ht => (hN _ ?_ (e1.close.segment hF.1.1 e1.smooth ht)).1⟩
    · funext p
      simp
    · funext p
      simp
    · have h1 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun _ : M => t := contMDiff_const
      exact ContMDiff.add hF.1.1 (h1.smul (ContMDiff.sub e1.smooth hF.1.1))

end SurfaceEmbedding
