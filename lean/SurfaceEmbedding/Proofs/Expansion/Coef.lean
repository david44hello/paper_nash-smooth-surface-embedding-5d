-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Disks
public import SurfaceEmbedding.Proofs.Expansion.Mean

@[expose] public section

/-!
# Coefficients of operators

A coefficient is a function `c(j, θ)` of a position with a 2-jet and of a phase. It is smooth over an open set
`N`, has period `2π` in the phase, and vanishes at the positions in a set `Z`. This class is closed under sums,
products, derivatives, means and primitives.
-/

namespace SurfaceEmbedding.Expansion

open Set Topology Filter
open scoped ContDiff

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W] {N : Set PosJet} {Z Z' : Set (E 2)}

/-- Smooth periodic coefficients over `N` that vanish at the positions in `Z`. -/
structure Coef (N : Set PosJet) (Z : Set (E 2)) (c : PosJet → ℝ → X) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun w : PosJet × ℝ => c w.1 w.2) (N ×ˢ univ)
  periodic : ∀ j ∈ N, Function.Periodic (c j) (2 * Real.pi)
  vanish : ∀ j ∈ N, j.1 ∈ Z → ∀ θ, c j θ = 0

namespace Coef

variable {c c' : PosJet → ℝ → X}

theorem mono (h : Coef N Z c) (hZ : Z' ⊆ Z) : Coef N Z' c :=
  ⟨h.smooth, h.periodic, fun j hj hx => h.vanish j hj (hZ hx)⟩

theorem zero : Coef N Z fun _ _ => (0 : X) :=
  ⟨contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- A smooth function of the 2-jet. -/
theorem of_jet {c : PosJet → X} (h : ContDiffOn ℝ ∞ c N) : Coef N ∅ fun j _ => c j :=
  ⟨h.comp contDiffOn_fst fun _ hw => hw.1, fun _ _ _ => rfl, fun _ _ hx => hx.elim⟩

theorem add (h : Coef N Z c) (h' : Coef N Z c') : Coef N Z fun j θ => c j θ + c' j θ :=
  ⟨h.smooth.add h'.smooth, fun j hj θ => congrArg₂ (· + ·) (h.periodic j hj θ) (h'.periodic j hj θ),
    fun j hj hx θ => by rw [h.vanish j hj hx, h'.vanish j hj hx, add_zero]⟩

theorem clm (L : X →L[ℝ] Y) (h : Coef N Z c) : Coef N Z fun j θ => L (c j θ) :=
  ⟨L.contDiff.comp_contDiffOn h.smooth, fun j hj θ => congrArg L (h.periodic j hj θ),
    fun j hj hx θ => by rw [h.vanish j hj hx, map_zero]⟩

theorem bilinear (B : X →L[ℝ] Y →L[ℝ] W) {g : PosJet → ℝ → Y} (h : Coef N Z c) (h' : Coef N Z' g) :
    Coef N (Z ∪ Z') fun j θ => B (c j θ) (g j θ) := by
  refine ⟨B.isBoundedBilinearMap.contDiff.comp_contDiffOn (h.smooth.prodMk h'.smooth), fun j hj θ =>
    congrArg₂ (fun a b => B a b) (h.periodic j hj θ) (h'.periodic j hj θ), fun j hj hx θ => ?_⟩
  rcases hx with hx | hx
  · rw [h.vanish j hj hx, map_zero, zero_apply]
  · rw [h'.vanish j hj hx, map_zero]

theorem continuous (h : Coef N Z c) {j : PosJet} (hj : j ∈ N) : Continuous (c j) :=
  continuous_slice h.smooth.continuousOn hj

/-- The mean in the phase. -/
theorem mean (hN : IsOpen N) (h : Coef N Z c) : Coef N Z fun j _ => mean (c j) := by
  refine ⟨?_, fun _ _ _ => rfl, fun j hj hx _ => ?_⟩
  · have h1 := (contDiffOn_integral hN h.smooth 0 (2 * Real.pi)).const_smul (2 * Real.pi)⁻¹
    exact h1.comp contDiffOn_fst fun _ hw => hw.1
  · have h1 : c j = fun _ => 0 := funext (h.vanish j hj hx)
    rw [h1, mean_zero]

/-- The primitive in the phase. -/
theorem prim (hN : IsOpen N) (h : Coef N Z c) : Coef N Z fun j => prim (c j) := by
  refine ⟨?_, fun j hj => prim_periodic (h.continuous hj) (h.periodic j hj), fun j hj hx θ => ?_⟩
  · exact (contDiffOn_primitive hN h.smooth).sub (contDiffOn_snd.smul (h.mean hN).smooth)
  · have h1 : c j = fun _ => 0 := funext (h.vanish j hj hx)
    rw [h1, prim_zero]

section Derivative

/-- Every position of `N` in `Z` is a limit of interior points of `Z`. -/
def Thick (N : Set PosJet) (Z : Set (E 2)) : Prop := ∀ j ∈ N, j.1 ∈ Z → j.1 ∈ closure (interior Z)

theorem thick_empty : Thick N ∅ := fun _ _ hx => hx.elim

theorem fderiv_eq_zero (hN : IsOpen N) (hZ : Thick N Z) (h : Coef N Z c) {j : PosJet} (hj : j ∈ N)
    (hx : j.1 ∈ Z) (θ : ℝ) : fderiv ℝ (fun w : PosJet × ℝ => c w.1 w.2) (j, θ) = 0 := by
  have hO : IsOpen (N ×ˢ (univ : Set ℝ)) := hN.prod isOpen_univ
  have h1 : ContinuousAt (fderiv ℝ fun w : PosJet × ℝ => c w.1 w.2) (j, θ) :=
    ((h.smooth.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt
      (hO.mem_nhds ⟨hj, mem_univ _⟩))
  have h2 : ContinuousAt (fun x : E 2 => (((x, j.2), θ) : PosJet × ℝ)) j.1 := by fun_prop
  have h3 : ContinuousAt (fun x : E 2 => fderiv ℝ (fun w : PosJet × ℝ => c w.1 w.2) ((x, j.2), θ))
      j.1 := ContinuousAt.comp (f := fun x : E 2 => (((x, j.2), θ) : PosJet × ℝ)) h1 h2
  by_contra h4
  have h5 := h3.eventually_ne h4
  have h6 : ∀ᶠ x in 𝓝 j.1, ((x, j.2) : PosJet) ∈ N :=
    (Continuous.continuousAt (f := fun x : E 2 => ((x, j.2) : PosJet)) (by fun_prop)).preimage_mem_nhds
      (hN.mem_nhds hj)
  obtain ⟨x, ⟨h7, h8⟩, h9⟩ := mem_closure_iff_nhds.1 (hZ j hj hx) _ (h5.and h6)
  refine h7 ?_
  have h10 : (fun w : PosJet × ℝ => c w.1 w.2) =ᶠ[𝓝 ((x, j.2), θ)] fun _ => 0 := by
    have h11 : ∀ᶠ w : PosJet × ℝ in 𝓝 ((x, j.2), θ), w.1.1 ∈ interior Z :=
      (Continuous.continuousAt (f := fun w : PosJet × ℝ => w.1.1) (by fun_prop)).preimage_mem_nhds
        (isOpen_interior.mem_nhds h9)
    filter_upwards [h11, hO.mem_nhds ⟨h8, mem_univ θ⟩] with w hw hw'
    exact h.vanish w.1 hw'.1 (interior_subset hw) w.2
  rw [h10.fderiv_eq]
  simp

/-- The derivative of a coefficient along a smooth field. -/
theorem along (hN : IsOpen N) (hZ : Thick N Z) (h : Coef N Z c) {ζ : PosJet → PosJet × ℝ}
    (hζ : ContDiffOn ℝ ∞ ζ N) :
    Coef N Z fun j θ => fderiv ℝ (fun w : PosJet × ℝ => c w.1 w.2) (j, θ) (ζ j) := by
  have hO : IsOpen (N ×ˢ (univ : Set ℝ)) := hN.prod isOpen_univ
  refine ⟨?_, fun j hj θ => ?_, fun j hj hx θ => by rw [h.fderiv_eq_zero hN hZ hj hx, zero_apply]⟩
  · exact (h.smooth.fderiv_of_isOpen hO (by simp)).clm_apply
      (hζ.comp contDiffOn_fst fun _ hw => hw.1)
  · have h1 : (fun w : PosJet × ℝ => c w.1 w.2) =ᶠ[𝓝 (j, θ)]
        fun w => (fun w : PosJet × ℝ => c w.1 w.2) (w + (0, 2 * Real.pi)) := by
      filter_upwards [hO.mem_nhds ⟨hj, mem_univ θ⟩] with w hw
      simp only [Prod.fst_add, Prod.snd_add, add_zero]
      exact (h.periodic w.1 hw.1 w.2).symm
    have h2 := (h1.fderiv_eq (𝕜 := ℝ)).trans
      (fderiv_comp_add_right (𝕜 := ℝ) (f := fun w : PosJet × ℝ => c w.1 w.2) (x := (j, θ))
        (0, 2 * Real.pi))
    simp only [Prod.mk_add_mk, add_zero] at h2
    exact congrArg (fun L : PosJet × ℝ →L[ℝ] X => L (ζ j)) h2.symm

end Derivative

end Coef

end SurfaceEmbedding.Expansion
