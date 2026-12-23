-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Expansion.Quantity

@[expose] public section

/-!
# Derivatives of quantities that are given by operators

The derivative of `c(x, j²G(x), θ)` in the direction `i` of the point is the derivative of the coefficient in the
position and in the jet, applied to the next derivatives of `G`. Those of the first order components are again
in the 2-jet, and those of the second order components are higher derivatives, which enter linearly.
-/

namespace SurfaceEmbedding.Expansion

open Set Topology Filter Manifold
open scoped ContDiff

section Jets

/-- The derivative in the direction `i` of the position and of the first order part of the 2-jet. -/
noncomputable def lowDir (i : Fin 2) (j : PosJet) : PosJet × ℝ :=
  ((e i, ![j.2 (if i = 0 then 2 else 3), j.2 (if i = 0 then 3 else 4), 0, 0, 0]), 0)

/-- The words of the third derivatives `∂ᵢ∂₀∂₀`, `∂ᵢ∂₀∂₁`, `∂ᵢ∂₁∂₁`. -/
def hiWord (i : Fin 2) (k : Fin 3) : List (Fin 2) := i :: ![[0, 0], [0, 1], [1, 1]] k

theorem two_lt_hiWord (i : Fin 2) (k : Fin 3) : 2 < (hiWord i k).length := by
  fin_cases k <;> simp [hiWord]

/-- The components of the third derivatives. -/
def hiFactor (i : Fin 2) (k : Fin 3) (l : Fin 4) : JetFactor := ⟨hiWord i k, two_lt_hiWord i k, l⟩

/-- The directions of the second order components of the 2-jet. -/
noncomputable def hiDir (k : Fin 3) (l : Fin 4) : PosJet × ℝ :=
  ((0, ![0, 0, if k = 0 then EuclideanSpace.single l 1 else 0,
    if k = 1 then EuclideanSpace.single l 1 else 0, if k = 2 then EuclideanSpace.single l 1 else 0]), 0)

theorem sum_single (v : E 4) : ∑ l, v l • (EuclideanSpace.single l (1 : ℝ) : E 4) = v := by
  ext m
  simp [Fin.sum_univ_four]
  fin_cases m <;> simp

theorem contDiff_lowDir (i : Fin 2) : ContDiff ℝ ∞ (lowDir i) := by
  have hp : ∀ k, ContDiff ℝ ∞ fun j : PosJet => j.2 k := fun k => contDiff_pi.1 contDiff_snd k
  refine (contDiff_const.prodMk (contDiff_pi.2 fun k => ?_)).prodMk contDiff_const
  fin_cases k
  · exact hp _
  · exact hp _
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

variable {G : E 2 → E 4} {x : E 2}

/-- The derivative of the 2-jet with its position. -/
theorem hasFDerivAt_posJet (h : ContDiffAt ℝ ∞ G x) (i : Fin 2) (θ : ℝ) :
    ∃ L : E 2 →L[ℝ] PosJet × ℝ, HasFDerivAt (fun y => (((y, jet G y), θ) : PosJet × ℝ)) L x ∧
      L (e i) = lowDir i (x, jet G x) + ∑ k, ∑ l, (hiFactor i k l).eval G x • hiDir k l := by
  have h1 : ∀ k, HasFDerivAt (fun y => jet G y k) (fderiv ℝ (fun y => jet G y k) x) x := fun k =>
    ((contDiffAt_pi.1 (contDiffAt_jet h) k).differentiableAt (by simp)).hasFDerivAt
  refine ⟨_, ((hasFDerivAt_id x).prodMk (hasFDerivAt_pi.2 h1)).prodMk (hasFDerivAt_const θ x), ?_⟩
  have h2 : ∀ k, ∑ l, (hiFactor i k l).eval G x • (EuclideanSpace.single l (1 : ℝ) : E 4) =
      pdvs (hiWord i k) G x := fun k => sum_single _
  have h3 := pdv_symm h
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [lowDir, hiDir, Prod.fst_sum]
  · funext m
    change fderiv ℝ (fun y => jet G y m) x (e i) = _
    simp only [lowDir, hiDir, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.sum_univ_three]
    fin_cases m
    · fin_cases i
      · simp [jet]; rfl
      · simp [jet]; exact h3 1 0
    · fin_cases i
      · simp [jet]; rfl
      · simp [jet]; rfl
    · simp only [Fin.isValue]
      simp
      exact (h2 0).symm
    · simp only [Fin.isValue]
      simp
      exact (h2 1).symm
    · simp only [Fin.isValue]
      simp
      exact (h2 2).symm
  · simp [lowDir, hiDir, Prod.snd_sum]

end Jets

section Point

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {N : Set PosJet} {Z : Set (E 2)}

/-- The derivative of a quantity in the direction `i` of the point, with the phase held fixed. -/
noncomputable def Dq (i : Fin 2) (f : Qty X) : Qty X := fun G x θ => fderiv ℝ (fun y => f G y θ) x (e i)

/-- The derivative of a quantity in the phase. -/
noncomputable def Dθ (f : Qty X) : Qty X := fun G x θ => deriv (f G x) θ

theorem IsOp.dq (hN : IsOpen N) (hZ : Coef.Thick N Z) {f : Qty X} (h : IsOp N Z f) (i : Fin 2) :
    IsOp N Z (Dq i f) := by
  induction h with
  | @coef c hc =>
    have h1 := coef (hc.along hN hZ (contDiff_lowDir i).contDiffOn)
    have h2 := fun k l => coef (hc.along hN hZ (ζ := fun _ => hiDir k l) contDiffOn_const)
    refine (h1.add (sum Finset.univ fun k _ => sum Finset.univ fun l _ =>
      (h2 k l).factor (hiFactor i k l))).congr fun G x θ hG => ?_
    obtain ⟨L, hL, hL1⟩ := hasFDerivAt_posJet hG.contDiffAt i θ
    have h3 := ((hc.smooth.contDiffAt ((hN.prod isOpen_univ).mem_nhds ⟨hG.mem, mem_univ θ⟩)
      ).differentiableAt (by simp)).hasFDerivAt.comp x hL
    have h4 : Expansion.Dq i (fun G x θ => c (x, jet G x) θ) G x θ = _ :=
      congrArg (fun T : E 2 →L[ℝ] X => T (e i)) h3.fderiv
    rw [h4, ContinuousLinearMap.comp_apply, hL1, map_add, map_sum]
    simp only [map_sum, map_smul]
  | @add f g h h' ih ih' =>
    refine (ih.add ih').congr fun G x θ hG => ?_
    have h1 := ((h.contDiffAt_point hN hG θ).differentiableAt (by simp)).hasFDerivAt.add
      ((h'.contDiffAt_point hN hG θ).differentiableAt (by simp)).hasFDerivAt
    exact (congrArg (fun T : E 2 →L[ℝ] X => T (e i)) h1.fderiv).symm
  | @factor k f h ih =>
    have h0 : 2 < (i :: k.word).length := k.two_lt.trans (by simp)
    refine ((ih.factor k).add (h.factor ⟨i :: k.word, h0, k.comp⟩)).congr fun G x θ hG => ?_
    have h1 := ((contDiffAt_pdvs hG.contDiffAt k.word).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) k.comp).hasFDerivAt.comp x h1).smul
      ((h.contDiffAt_point hN hG θ).differentiableAt (by simp)).hasFDerivAt
    exact (congrArg (fun T : E 2 →L[ℝ] X => T (e i)) h2.fderiv).symm
  | @congr f g he _ ih =>
    refine ih.congr fun G x θ hG => ?_
    have h1 : (fun y => f G y θ) =ᶠ[𝓝 x] fun y => g G y θ :=
      (hG.eventually hN).mono fun y hy => he G y θ hy
    exact congrArg (fun T : E 2 →L[ℝ] X => T (e i)) h1.fderiv_eq

theorem IsOp.dθ (hN : IsOpen N) (hZ : Coef.Thick N Z) {f : Qty X} (h : IsOp N Z f) :
    IsOp N Z (Dθ f) := by
  induction h with
  | @coef c hc =>
    refine (coef (hc.along hN hZ (ζ := fun _ => (0, 1)) contDiffOn_const)).congr fun G x θ hG => ?_
    have h1 : HasDerivAt (fun t : ℝ => (((x, jet G x), t) : PosJet × ℝ)) (0, 1) θ :=
      (hasDerivAt_const θ _).prodMk (hasDerivAt_id θ)
    have h3 := ((hc.smooth.contDiffAt ((hN.prod isOpen_univ).mem_nhds ⟨hG.mem, mem_univ θ⟩)
      ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ h1
    exact h3.deriv.symm
  | @add f g h h' ih ih' =>
    refine (ih.add ih').congr fun G x θ hG => ?_
    exact (deriv_fun_add ((h.contDiff_phase hN hG).differentiable (by simp) θ)
      ((h'.contDiff_phase hN hG).differentiable (by simp) θ)).symm
  | @factor k f h ih =>
    refine (ih.factor k).congr fun G x θ hG => ?_
    exact (deriv_fun_const_smul (k.eval G x)
      ((h.contDiff_phase hN hG).differentiable (by simp) θ)).symm
  | @congr f g he _ ih =>
    exact ih.congr fun G x θ hG => congrArg (deriv · θ) (funext fun t => he G x t hG)

end Point

end SurfaceEmbedding.Expansion
