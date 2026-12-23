-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# The inverse of a smooth family of phase changes
-/

namespace SurfaceEmbedding.LoopConstruction

open Set Topology Filter
open scoped ContDiff Real

section Single

variable {g : ℝ → ℝ}

theorem phase_nat (hper : ∀ t, g (t + 2 * π) = g t + 2 * π) (n : ℕ) :
    g (n * (2 * π)) = g 0 + n * (2 * π) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hper (n * (2 * π))
    push_cast
    rw [show ((n : ℝ) + 1) * (2 * π) = n * (2 * π) + 2 * π by ring, h1, ih]
    ring

theorem phase_neg_nat (hper : ∀ t, g (t + 2 * π) = g t + 2 * π) (n : ℕ) :
    g (-(n * (2 * π))) = g 0 - n * (2 * π) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hper (-((n + 1) * (2 * π)))
    push_cast
    rw [show -(((n : ℝ) + 1) * (2 * π)) + 2 * π = -(n * (2 * π)) by ring, ih] at h1
    linarith

theorem phase_surjective (hc : Continuous g) (hper : ∀ t, g (t + 2 * π) = g t + 2 * π) :
    Function.Surjective g := by
  intro θ
  obtain ⟨n, hn⟩ := exists_nat_ge (|θ - g 0| / (2 * π))
  rw [div_le_iff₀ (by positivity)] at hn
  refine mem_range_of_exists_le_of_exists_ge hc ⟨-(n * (2 * π)), ?_⟩ ⟨n * (2 * π), ?_⟩
  · rw [phase_neg_nat hper]
    linarith [neg_abs_le (θ - g 0)]
  · rw [phase_nat hper]
    linarith [le_abs_self (θ - g 0)]

end Single

theorem isInvertible_of_apply_ne_zero {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h), ?_⟩
  ext
  simp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- A smooth family of increasing maps `Θ(x, ·)` with `Θ(x, t + 2π) = Θ(x, t) + 2π` has a smooth family
of inverses. -/
theorem exists_phase_inverse {O : Set X} (hO : IsOpen O) {Θ : X × ℝ → ℝ}
    (hΘ : ContDiffOn ℝ ∞ Θ (O ×ˢ univ))
    (hper : ∀ x ∈ O, ∀ t, Θ (x, t + 2 * π) = Θ (x, t) + 2 * π) {ρ : X → ℝ → ℝ}
    (hρ : ∀ x ∈ O, ∀ t, HasDerivAt (fun s => Θ (x, s)) (ρ x t) t) (hpos : ∀ x ∈ O, ∀ t, 0 < ρ x t) :
    ∃ τ : X × ℝ → ℝ, ContDiffOn ℝ ∞ τ (O ×ˢ univ) ∧ (∀ x ∈ O, ∀ θ, Θ (x, τ (x, θ)) = θ) ∧
      (∀ x ∈ O, ∀ t, τ (x, Θ (x, t)) = t) ∧ ∀ x ∈ O, ∀ θ, τ (x, θ + 2 * π) = τ (x, θ) + 2 * π := by
  have hmono : ∀ x ∈ O, StrictMono fun s => Θ (x, s) := fun x hx =>
    strictMono_of_deriv_pos fun t => by rw [(hρ x hx t).deriv]; exact hpos x hx t
  have hsurj : ∀ x ∈ O, Function.Surjective fun s => Θ (x, s) := fun x hx =>
    phase_surjective (continuous_iff_continuousAt.2 fun t => (hρ x hx t).continuousAt) (hper x hx)
  let τ : X × ℝ → ℝ := fun q => Function.invFun (fun s => Θ (q.1, s)) q.2
  have h1 : ∀ x ∈ O, ∀ θ, Θ (x, τ (x, θ)) = θ := fun x hx θ =>
    Function.rightInverse_invFun (hsurj x hx) θ
  have h2 : ∀ x ∈ O, ∀ t, τ (x, Θ (x, t)) = t := fun x hx t =>
    Function.leftInverse_invFun (hmono x hx).injective t
  refine ⟨τ, ?_, h1, h2, fun x hx θ => ?_⟩
  · rintro ⟨x, θ⟩ ⟨hx, -⟩
    refine ContDiffAt.contDiffWithinAt ?_
    have hx' : x ∈ O := hx
    let f : (X × ℝ) × ℝ → ℝ := fun u => Θ (u.1.1, u.2) - u.1.2
    let u : (X × ℝ) × ℝ := ((x, θ), τ (x, θ))
    have hΘ' : ContDiffAt ℝ ∞ Θ (x, τ (x, θ)) :=
      hΘ.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hx', mem_univ _⟩)
    have hf : ContDiffAt ℝ ∞ f u :=
      (ContDiffAt.comp (g := Θ) (f := fun u : (X × ℝ) × ℝ => (u.1.1, u.2)) u hΘ'
        (by fun_prop)).sub (by fun_prop)
    have hfu : f u = 0 := by simp [f, u, h1 x hx' θ]
    have hder : (fderiv ℝ f u ∘L .inr ℝ (X × ℝ) ℝ) 1 = ρ x (τ (x, θ)) := by
      have h3 : HasFDerivAt f (fderiv ℝ f u) (((x, θ), τ (x, θ)) : (X × ℝ) × ℝ) :=
        (hf.differentiableAt (by simp)).hasFDerivAt
      have h4 : HasDerivAt (fun s : ℝ => (((x, θ), s) : (X × ℝ) × ℝ)) (0, 1) (τ (x, θ)) :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      have h5 := h3.comp_hasDerivAt (τ (x, θ)) h4
      have h6 : HasDerivAt (fun s => f ((x, θ), s)) (ρ x (τ (x, θ))) (τ (x, θ)) :=
        (hρ x hx' _).sub_const θ
      exact h5.unique h6
    have hinv : (fderiv ℝ f u ∘L .inr ℝ (X × ℝ) ℝ).IsInvertible :=
      isInvertible_of_apply_ne_zero (by rw [hder]; exact (hpos x hx' _).ne')
    have h3 := hf.eventually_apply_implicitFunction (by simp) hinv
    refine (hf.contDiffAt_implicitFunction (by simp) hinv).congr_of_eventuallyEq ?_
    have h4 : ∀ᶠ q : X × ℝ in 𝓝 (x, θ), q.1 ∈ O :=
      continuousAt_fst.eventually (hO.mem_nhds hx')
    filter_upwards [h3, h4] with q hq hqO
    rw [hfu] at hq
    refine (hmono q.1 hqO).injective ?_
    change Θ (q.1, τ (q.1, q.2)) = Θ (q.1, _)
    rw [h1 q.1 hqO]
    linarith [hq]
  · refine (hmono x hx).injective ?_
    rw [h1 x hx, hper x hx, h1 x hx]

end SurfaceEmbedding.LoopConstruction
