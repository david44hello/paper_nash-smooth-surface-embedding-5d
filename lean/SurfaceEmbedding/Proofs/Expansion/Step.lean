-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Expansion.Deriv
public import SurfaceEmbedding.Proofs.Expansion.Frame

@[expose] public section

/-!
# One step of the recursion for the correctors

With `X = G_x + w` and `Y = G_y`, for given quantities `p`, `q`, `s` there is a quantity `T` such that
`p + 2⟨X, T_θ⟩` and `q + ⟨Y, T_θ⟩` do not depend on the phase and `s + 2⟨Y, T_y⟩ = 0`.
The part of `T` in `span(Y, C)`, `C = G_yy`, is given by its products `H` with `Y` and `H_y + s/2` with `C`, where `H` is
a primitive of the mean free part of `-q`. The other part is the primitive of a function in the plane of the loop.
-/

namespace SurfaceEmbedding.Expansion

open Set Topology Filter Manifold
open scoped ContDiff Manifold
open RealizationCq (osc contDiffOn_osc osc_periodic contDiffOn_loopMean)

section Rules

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {N : Set PosJet} {Z : Set (E 2)}
  {G : E 2 → E 4} {x : E 2}

theorem IsOp.hasDerivAt (hN : IsOpen N) {f : Qty X} (h : IsOp N Z f) (hG : Good N G x) (θ : ℝ) :
    HasDerivAt (f G x) (Dθ f G x θ) θ :=
  ((h.contDiff_phase hN hG).differentiable (by simp) θ).hasDerivAt

theorem Dθ_inner (hN : IsOpen N) {f : Qty (E 4)} (h : IsOp N Z f) (hG : Good N G x) (q : E 4) (θ : ℝ) :
    deriv (fun t => (inner ℝ q (f G x t) : ℝ)) θ = inner ℝ q (Dθ f G x θ) :=
  ((innerSL ℝ q).hasFDerivAt.comp_hasDerivAt θ (h.hasDerivAt hN hG θ)).deriv

theorem IsOp.hasFDerivAt (hN : IsOpen N) {f : Qty X} (h : IsOp N Z f) (hG : Good N G x) (θ : ℝ) :
    HasFDerivAt (fun y => f G y θ) (fderiv ℝ (fun y => f G y θ) x) x :=
  ((h.contDiffAt_point hN hG θ).differentiableAt (by simp)).hasFDerivAt

/-- The derivative in `y` of `⟨G_y, f⟩`. -/
theorem Dq_inner_Y (hN : IsOpen N) {f : Qty (E 4)} (h : IsOp N Z f) (hG : Good N G x) (θ : ℝ) :
    Dq 1 (fun G x θ => (inner ℝ (pdv 1 G x) (f G x θ) : ℝ)) G x θ =
      inner ℝ (pdv 1 (pdv 1 G) x) (f G x θ) + inner ℝ (pdv 1 G x) (Dq 1 f G x θ) := by
  have h1 := ((contDiffAt_pdv hG.contDiffAt 1).differentiableAt (by simp)).hasFDerivAt.inner ℝ
    (h.hasFDerivAt hN hG θ)
  refine (congrArg (fun L : E 2 →L[ℝ] ℝ => L (e 1)) h1.fderiv).trans ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
  rw [add_comm]
  rfl

theorem Dq_congr (hN : IsOpen N) {f g : Qty X} (h : ∀ G x θ, Good N G x → f G x θ = g G x θ)
    (hG : Good N G x) (i : Fin 2) (θ : ℝ) : Dq i f G x θ = Dq i g G x θ := by
  have h1 : (fun y => f G y θ) =ᶠ[𝓝 x] fun y => g G y θ :=
    (hG.eventually hN).mono fun y hy => h G y θ hy
  exact congrArg (fun T : E 2 →L[ℝ] X => T (e i)) h1.fderiv_eq

theorem Dq_add (hN : IsOpen N) {f g : Qty X} (hf : IsOp N Z f) (hg : IsOp N Z g) (hG : Good N G x)
    (i : Fin 2) (θ : ℝ) : Dq i (fun G x θ => f G x θ + g G x θ) G x θ = Dq i f G x θ + Dq i g G x θ :=
  congrArg (fun T : E 2 →L[ℝ] X => T (e i)) ((hf.hasFDerivAt hN hG θ).add (hg.hasFDerivAt hN hG θ)).fderiv

theorem Dθ_add (hN : IsOpen N) {f g : Qty X} (hf : IsOp N Z f) (hg : IsOp N Z g) (hG : Good N G x)
    (θ : ℝ) : Dθ (fun G x θ => f G x θ + g G x θ) G x θ = Dθ f G x θ + Dθ g G x θ :=
  ((hf.hasDerivAt hN hG θ).add (hg.hasDerivAt hN hG θ)).deriv

theorem Dq_zero (i : Fin 2) : Dq i (fun _ _ _ => (0 : X)) = fun _ _ _ => 0 := by
  funext G x θ
  simp [Dq]

theorem Dθ_zero : Dθ (fun _ _ _ => (0 : X)) = fun _ _ _ => 0 := by
  funext G x θ
  simp [Dθ]

end Rules

section Step

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F : M → E 4} {d : CoordDisk M}
  {a : M → ℝ} (V : VelocityLoop F d a)

/-- The derivative `Y = G_y` as a quantity. -/
noncomputable def qY : Qty (E 4) := fun G x _ => pdv 1 G x

/-- The leading derivative `X = G_x + V - v` as a quantity. -/
noncomputable def qX : Qty (E 4) := fun G x θ => pdv 0 G x + osc V (x, jet G x) θ

theorem isOp_qY {N : Set PosJet} : IsOp N ∅ qY := .of_jet (contDiff_jet_comp 1).contDiffOn

theorem coef_osc : Coef V.N (offDisk d) (osc V) :=
  ⟨contDiffOn_osc V, osc_periodic V, fun j hj hx θ => sub_eq_zero.2 (V.eq_mean j hj hx θ)⟩

theorem coef_loop : Coef V.N ∅ V.V := ⟨V.smooth, V.periodic, fun _ _ hx => hx.elim⟩

theorem isOp_qX : IsOp V.N ∅ (qX V) :=
  .add (.of_jet (contDiff_jet_comp 0).contDiffOn) (.coef ((coef_osc V).mono (empty_subset _)))

variable [IsManifold (𝓡 2) ∞ M] {V} {Z : Set (E 2)}

/-- The solution in the plane of the loop, as an operator. -/
theorem isOp_solW (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) {ρ : Qty ℝ} (h : IsOp V.N Z ρ) :
    IsOp V.N Z fun G x => solW V (x, jet G x) (ρ G x) := by
  have hV : IsOp V.N ∅ fun G x θ => V.V (x, jet G x) θ := .coef (coef_loop V)
  have hw : IsOp V.N ∅ fun G x θ => osc V (x, jet G x) θ :=
    .coef ((coef_osc V).mono (empty_subset _))
  have hR : IsOp V.N ∅ fun G x _ => (radSq V (x, jet G x))⁻¹ := .of_jet (contDiffOn_radSq_inv V ha)
  have hM : IsOp V.N ∅ fun G x _ => covInv V (x, jet G x) := .of_jet (contDiffOn_covInv V ha)
  have hm : IsOp V.N Z fun G x _ => solM V (x, jet G x) (ρ G x) :=
    (IsOp.bilinear (ContinuousLinearMap.id ℝ (E 4 →L[ℝ] E 4)) hM
      ((h.smul hV).mean V.isOpen_N)).mono (by simp)
  have h1 : IsOp V.N Z fun G x θ => ρ G x θ + (radSq V (x, jet G x))⁻¹ *
      inner ℝ (osc V (x, jet G x) θ) (solM V (x, jet G x) (ρ G x)) :=
    h.add ((hR.smul (hw.inner hm)).mono (by simp))
  exact (hR.smul (((h1.smul hV).mono (by simp)).sub hm)).mono (by simp)

/-- One step of the recursion. -/
theorem exists_step (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) (hZ : Coef.Thick V.N Z) {p q s : Qty ℝ}
    (hp : IsOp V.N Z p) (hq : IsOp V.N Z q) (hs : IsOp V.N Z s) :
    ∃ T : Qty (E 4), IsOp V.N Z T ∧ ∀ G x, Good V.N G x →
      (∃ c, ∀ θ, p G x θ + 2 * inner ℝ (qX V G x θ) (Dθ T G x θ) = c) ∧
      (∃ c, ∀ θ, q G x θ + inner ℝ (qY G x θ) (Dθ T G x θ) = c) ∧
      ∀ θ, s G x θ + 2 * inner ℝ (qY G x θ) (Dq 1 T G x θ) = 0 := by
  have hN := V.isOpen_N
  -- the part in the span of `Y` and `C`
  set H : Qty ℝ := fun G x θ => -prim (q G x) θ with hH
  have hHo : IsOp V.N Z H := (hq.prim hN).neg
  set K : Qty ℝ := fun G x θ => Dq 1 H G x θ + (1 / 2 : ℝ) • s G x θ with hK
  have hKo : IsOp V.N Z K := (hHo.dq hN hZ 1).add (hs.const_smul _)
  set T₁ : Qty (E 4) := fun G x θ => H G x θ • dualY (x, jet G x) + K G x θ • dualC (x, jet G x) with hT₁
  have hT₁o : IsOp V.N Z T₁ :=
    ((hHo.smul (.of_jet (contDiffOn_dualY V.independent))).mono (by simp)).add
      ((hKo.smul (.of_jet (contDiffOn_dualC V.independent))).mono (by simp))
  have hYT : ∀ G x θ, Good V.N G x → inner ℝ (pdv 1 G x) (T₁ G x θ) = H G x θ := by
    intro G x θ hG
    have h1 := inner_Y_dualY (V.independent _ hG.mem)
    have h2 := inner_Y_dualC (j := (x, jet G x))
    change inner ℝ (pdv 1 G x) _ = _ at h1 h2
    rw [hT₁, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
    ring
  have hCT : ∀ G x θ, Good V.N G x → inner ℝ (pdv 1 (pdv 1 G) x) (T₁ G x θ) = K G x θ := by
    intro G x θ hG
    have h1 := inner_C_dualY (j := (x, jet G x))
    have h2 := inner_C_dualC (V.independent _ hG.mem)
    change inner ℝ (pdv 1 (pdv 1 G) x) _ = _ at h1 h2
    rw [hT₁, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
    ring
  -- the part in the plane of the loop
  set ρ : Qty ℝ := fun G x θ => (-(1 / 2) : ℝ) • p G x θ - inner ℝ (qX V G x θ) (Dθ T₁ G x θ) with hρ
  have hρo : IsOp V.N Z ρ :=
    (hp.const_smul _).sub (((isOp_qX V).inner (hT₁o.dθ hN hZ)).mono (by simp))
  set S : Qty (E 4) := fun G x => prim (solW V (x, jet G x) (ρ G x)) with hS
  have hWo := isOp_solW ha hρo
  have hSo : IsOp V.N Z S := hWo.prim hN
  refine ⟨fun G x θ => T₁ G x θ + S G x θ, hT₁o.add hSo, fun G x hG => ?_⟩
  have hj := hG.mem
  have hρc : ∀ {y}, Good V.N G y → Continuous (ρ G y) := fun hy => hρo.continuous hN hy
  have hSd : ∀ θ, Dθ S G x θ = solW V (x, jet G x) (ρ G x) θ := by
    intro θ
    have h1 := (hasDerivAt_prim (hWo.continuous hN hG) θ).deriv
    rw [mean_solW V hj (hρc hG), sub_zero] at h1
    exact h1
  have hTd : ∀ θ, Dθ (fun G x θ => T₁ G x θ + S G x θ) G x θ =
      Dθ T₁ G x θ + solW V (x, jet G x) (ρ G x) θ := fun θ => by rw [Dθ_add hN hT₁o hSo hG, hSd]
  have hWm : ∀ θ, solW V (x, jet G x) (ρ G x) θ ∈ loopPlane (x, jet G x) := solW_mem V hj (hρc hG)
  refine ⟨⟨-2 * ((radSq V (x, jet G x))⁻¹ * inner ℝ (loopMean (x, jet G x))
    (solM V (x, jet G x) (ρ G x))), fun θ => ?_⟩, ⟨mean (q G x), fun θ => ?_⟩, fun θ => ?_⟩
  · have h1 : inner ℝ (qX V G x θ) (solW V (x, jet G x) (ρ G x) θ) = _ :=
      (inner_lead_eq V (hWm θ) θ).trans (inner_loop_solW V hj (ρ G x) θ)
    rw [hTd, inner_add_right, h1]
    simp only [hρ, smul_eq_mul]
    ring
  · have h1 : inner ℝ (pdv 1 G x) (solW V (x, jet G x) (ρ G x) θ) = 0 :=
      (Oblique.mem_loopPlane.1 (hWm θ)).1
    have h2 : inner ℝ (pdv 1 G x) (Dθ T₁ G x θ) = -(q G x θ - mean (q G x)) := by
      rw [← Dθ_inner hN hT₁o hG, funext fun t => hYT G x t hG]
      exact (hasDerivAt_prim (hq.continuous hN hG) θ).neg.deriv
    change _ + inner ℝ (pdv 1 G x) _ = _
    rw [hTd, inner_add_right, h1, h2]
    ring
  · have h1 : inner ℝ (pdv 1 G x) (Dq 1 T₁ G x θ) = -(1 / 2) * s G x θ := by
      have h2 := Dq_inner_Y hN hT₁o hG θ
      rw [Dq_congr hN hYT hG, hCT G x θ hG] at h2
      simp only [hK, smul_eq_mul] at h2
      linarith
    have h3 : ∀ G x θ, Good V.N G x → inner ℝ (pdv 1 G x) (S G x θ) = 0 ∧
        inner ℝ (pdv 1 (pdv 1 G) x) (S G x θ) = 0 := by
      intro G x θ hG
      have h4 := solW_mem V hG.mem (hρo.continuous hN hG)
      have h5 := hWo.continuous hN hG
      have h6 := (prim_clm (innerSL ℝ (pdv 1 G x)) h5 θ).symm
      have h7 := (prim_clm (innerSL ℝ (pdv 1 (pdv 1 G) x)) h5 θ).symm
      constructor
      · refine h6.trans ?_
        rw [← prim_zero (X := ℝ) θ]
        exact congrArg (prim · θ) (funext fun t => (Oblique.mem_loopPlane.1 (h4 t)).1)
      · refine h7.trans ?_
        rw [← prim_zero (X := ℝ) θ]
        exact congrArg (prim · θ) (funext fun t => (Oblique.mem_loopPlane.1 (h4 t)).2)
    have h8 : inner ℝ (pdv 1 G x) (Dq 1 S G x θ) = 0 := by
      have h2 := Dq_inner_Y hN hSo hG θ
      rw [Dq_congr hN (fun G x θ hG => (h3 G x θ hG).1) hG, (h3 G x θ hG).2, Dq_zero] at h2
      linarith
    change _ + 2 * inner ℝ (pdv 1 G x) _ = _
    rw [Dq_add hN hT₁o hSo hG, inner_add_right, h1, h8]
    ring

end Step

end SurfaceEmbedding.Expansion
