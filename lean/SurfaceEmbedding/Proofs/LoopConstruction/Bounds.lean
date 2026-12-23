-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Disks

@[expose] public section

/-!
# Uniform bounds for a map that is periodic in two variables
-/

namespace SurfaceEmbedding.LoopConstruction

open Set Topology Filter
open scoped ContDiff Real

/-- A function that is periodic in two variables takes all its values on a compact set. -/
theorem exists_periodic_point {α : Type*} {f : ℝ → ℝ → α} {c : ℝ} (hc : 0 < c)
    (h1 : ∀ s θ, f (s + c) θ = f s θ) (h2 : ∀ s θ, f s (θ + c) = f s θ) (s θ : ℝ) :
    ∃ s' ∈ Icc 0 c, ∃ θ' ∈ Icc 0 c, f s θ = f s' θ' := by
  obtain ⟨s', hs', h3⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun s => f s θ) (fun s => h1 s θ) hc s
  obtain ⟨θ', hθ', h4⟩ := Function.Periodic.exists_mem_Ico₀ (f := f s') (h2 s') hc θ
  exact ⟨s', Ico_subset_Icc_self hs', θ', Ico_subset_Icc_self hθ', h3.trans h4⟩

theorem fderiv_translate {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : V → W} {x c : V} (h : ∀ᶠ y in 𝓝 x, f (y + c) = f y) :
    fderiv ℝ f (x + c) = fderiv ℝ f x := by
  rw [← fderiv_comp_add_right c]
  exact Filter.EventuallyEq.fderiv_eq h

section Partial

variable {Φ : E 2 × ℝ × ℝ → E 4} {x : E 2} {s θ : ℝ}

theorem hasDerivAt_phase_var (h : DifferentiableAt ℝ Φ (x, s, θ)) :
    HasDerivAt (fun r => Φ (x, s, r)) (fderiv ℝ Φ (x, s, θ) (0, 0, 1)) θ :=
  HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => ((x, s, r) : E 2 × ℝ × ℝ)) θ h.hasFDerivAt
    ((hasDerivAt_const θ x).prodMk ((hasDerivAt_const θ s).prodMk (hasDerivAt_id θ)))

theorem hasDerivAt_angle_var (h : DifferentiableAt ℝ Φ (x, s, θ)) :
    HasDerivAt (fun r => Φ (x, r, θ)) (fderiv ℝ Φ (x, s, θ) (0, 1, 0)) s :=
  HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => ((x, r, θ) : E 2 × ℝ × ℝ)) s h.hasFDerivAt
    ((hasDerivAt_const s x).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s θ)))

/-- The derivative in the position, if the angle depends on the position. -/
theorem pdv_comp_angle {h : E 2 → ℝ} (hΦ : DifferentiableAt ℝ Φ (x, h x, θ))
    (hh : DifferentiableAt ℝ h x) (i : Fin 2) :
    pdv i (fun y => Φ (y, h y, θ)) x =
      fderiv ℝ Φ (x, h x, θ) (e i, 0, 0) + pd i h x • fderiv ℝ Φ (x, h x, θ) (0, 1, 0) := by
  have h1 : HasFDerivAt (fun y => ((y, h y, θ) : E 2 × ℝ × ℝ))
      ((ContinuousLinearMap.id ℝ (E 2)).prod ((fderiv ℝ h x).prod 0)) x :=
    (hasFDerivAt_id x).prodMk (hh.hasFDerivAt.prodMk (hasFDerivAt_const θ x))
  have h2 := HasFDerivAt.comp x hΦ.hasFDerivAt h1
  change fderiv ℝ (Φ ∘ fun y => ((y, h y, θ) : E 2 × ℝ × ℝ)) x (e i) = _
  rw [h2.fderiv, ← map_smul, ← map_add]
  change fderiv ℝ Φ (x, h x, θ) (e i, fderiv ℝ h x (e i), 0) = _
  congr 1
  simp [pd]

end Partial

variable {Φ : E 2 × ℝ × ℝ → E 4} {U K : Set (E 2)}

/-- Let `Φ(x, s, θ)` be smooth and periodic in `s` and `θ`, with `∂_s Φ ≠ 0` where `∂_θ Φ = 0`. Over a compact
set the derivative in `y` is bounded, and `∂_s Φ` has a positive lower bound where `∂_θ Φ = 0`. -/
theorem exists_turn_bounds (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΦ : ContDiffOn ℝ ∞ Φ (U ×ˢ univ)) (hs : ∀ x ∈ U, ∀ s θ, Φ (x, s + 2 * π, θ) = Φ (x, s, θ))
    (hθ : ∀ x ∈ U, ∀ s θ, Φ (x, s, θ + 2 * π) = Φ (x, s, θ))
    (hturn : ∀ x ∈ K, ∀ s θ, fderiv ℝ Φ (x, s, θ) (0, 0, 1) = 0 → fderiv ℝ Φ (x, s, θ) (0, 1, 0) ≠ 0) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ s θ, ‖fderiv ℝ Φ (x, s, θ) (e 1, 0, 0)‖ ≤ C ∧
      (fderiv ℝ Φ (x, s, θ) (0, 0, 1) = 0 → δ ≤ ‖fderiv ℝ Φ (x, s, θ) (0, 1, 0)‖) := by
  have hO : IsOpen (U ×ˢ (univ : Set (ℝ × ℝ))) := hU.prod isOpen_univ
  have hc : ContinuousOn (fderiv ℝ Φ) (U ×ˢ univ) := hΦ.continuousOn_fderiv_of_isOpen hO (by simp)
  let I : Set ℝ := Icc 0 (2 * π)
  have hcpt : IsCompact (K ×ˢ I ×ˢ I) := hK.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : K ×ˢ I ×ˢ I ⊆ U ×ˢ univ := fun q hq => ⟨hKU hq.1, mem_univ _⟩
  have hc' := hc.mono hsub
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn (hc'.clm_apply
    (continuousOn_const (c := ((e 1, 0, 0) : E 2 × ℝ × ℝ))))
  let m : E 2 × ℝ × ℝ → ℝ := fun q => ‖fderiv ℝ Φ q (0, 1, 0)‖ + ‖fderiv ℝ Φ q (0, 0, 1)‖
  have hm : ContinuousOn m (K ×ˢ I ×ˢ I) :=
    ((hc'.clm_apply continuousOn_const).norm).add ((hc'.clm_apply continuousOn_const).norm)
  have hpos : ∀ q ∈ K ×ˢ I ×ˢ I, 0 < m q := by
    rintro ⟨x, s, θ⟩ hq
    by_cases h0 : fderiv ℝ Φ (x, s, θ) (0, 0, 1) = 0
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.2 (hturn x hq.1 s θ h0)) (norm_nonneg _)
    · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.2 h0)
  obtain ⟨δ, hδ, hδm⟩ : ∃ δ > 0, ∀ q ∈ K ×ˢ I ×ˢ I, δ ≤ m q := by
    rcases (K ×ˢ I ×ˢ I).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, by simp [h0]⟩
    · obtain ⟨q, hq, hmin⟩ := hcpt.exists_isMinOn h0 hm
      exact ⟨m q, hpos q hq, fun q' hq' => hmin hq'⟩
  refine ⟨C, δ, hδ, fun x hx s θ => ?_⟩
  have hxU : ∀ s θ : ℝ, ∀ᶠ q : E 2 × ℝ × ℝ in 𝓝 (x, s, θ), q.1 ∈ U := fun s θ =>
    continuousAt_fst.eventually (hU.mem_nhds (hKU hx))
  have p1 : ∀ s θ, fderiv ℝ Φ (x, s + 2 * π, θ) = fderiv ℝ Φ (x, s, θ) := by
    intro s θ
    have h1 : ((x, s + 2 * π, θ) : E 2 × ℝ × ℝ) = (x, s, θ) + (0, 2 * π, 0) := by simp
    rw [h1]
    refine fderiv_translate ((hxU s θ).mono ?_)
    rintro ⟨y, r, t⟩ hy
    simpa using hs y hy r t
  have p2 : ∀ s θ, fderiv ℝ Φ (x, s, θ + 2 * π) = fderiv ℝ Φ (x, s, θ) := by
    intro s θ
    have h1 : ((x, s, θ + 2 * π) : E 2 × ℝ × ℝ) = (x, s, θ) + (0, 0, 2 * π) := by simp
    rw [h1]
    refine fderiv_translate ((hxU s θ).mono ?_)
    rintro ⟨y, r, t⟩ hy
    simpa using hθ y hy r t
  obtain ⟨s', hs', θ', hθ', h3⟩ := exists_periodic_point (f := fun s θ => fderiv ℝ Φ (x, s, θ))
    Real.two_pi_pos p1 p2 s θ
  rw [h3]
  refine ⟨hC (x, s', θ') ⟨hx, hs', hθ'⟩, fun h0 => ?_⟩
  have h4 := hδm (x, s', θ') ⟨hx, hs', hθ'⟩
  simpa only [m, h0, norm_zero, add_zero] using h4

end SurfaceEmbedding.LoopConstruction
