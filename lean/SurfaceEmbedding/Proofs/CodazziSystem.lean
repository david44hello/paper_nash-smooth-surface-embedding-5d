-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.LocalNegative
public import SurfaceEmbedding.Proofs.CodazziSystem.Reduction

@[expose] public section

/-!
# The Codazzi system with a parameter

The time is `x₁` and the space variable is `x₀`. In the variables `(P ± √(-K det G)) / L` the system is diagonal
with polynomial lower order terms (`CodazziSystem/Reduction.lean`). It is extended to a torus by a periodic change
of variables, and the parameter is a second space variable (`Family.lean`, `Parametric.lean`). The time of
existence is uniform by a maximum principle for the solution and its first derivatives (`Barrier.lean`,
`Bounds.lean`, `Lifespan.lean`).
-/

namespace SurfaceEmbedding

open Set Topology
open scoped ContDiff

/-- The functions `L`, `P` and `N = (P² + K det G) / L` satisfy the Codazzi equations of the metric `G` at `x`:
`∂₁L - ∂₀P = L Γ⁰₀₁ + P (Γ¹₀₁ - Γ⁰₀₀) - N Γ¹₀₀` and `∂₁P - ∂₀N = L Γ⁰₁₁ + P (Γ¹₁₁ - Γ⁰₀₁) - N Γ¹₀₁`. -/
def CodazziAt (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (L P N : E 2 → ℝ) (x : E 2) : Prop :=
  pd 1 L x - pd 0 P x = L x * christoffel G 0 0 1 x +
      P x * (christoffel G 1 0 1 x - christoffel G 0 0 0 x) - N x * christoffel G 1 0 0 x ∧
    pd 1 P x - pd 0 N x = L x * christoffel G 0 1 1 x +
      P x * (christoffel G 1 1 1 x - christoffel G 0 0 1 x) - N x * christoffel G 1 0 1 x

namespace CodazziSystem

/-- The function `L` in terms of the diagonal variables. -/
noncomputable def funL (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (U : E 2 → E 2) (y : E 2) : ℝ :=
  2 * rt G y / (U y 0 - U y 1)

/-- The function `P` in terms of the diagonal variables. -/
noncomputable def funP (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (U : E 2 → E 2) (y : E 2) : ℝ :=
  rt G y * (U y 0 + U y 1) / (U y 0 - U y 1)

theorem pd_const_mul {f : E 2 → ℝ} {x : E 2} (hf : DifferentiableAt ℝ f x) (a : ℝ) (i : Fin 2) :
    pd i (fun y => a * f y) x = a * pd i f x := by
  rw [pd, fderiv_const_mul hf]
  rfl

/-- Solutions of the diagonal system give solutions of the Codazzi equations. -/
theorem codazziAt_of_diag {G : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {U : E 2 → E 2} {x : E 2}
    (hU : DifferentiableAt ℝ U x) (hq : DifferentiableAt ℝ (rt G) x)
    (hev : ∀ᶠ y in 𝓝 x, rt G y ^ 2 = -(curvLocal G y * (G y).det) ∧ 0 < rt G y ∧ 0 < U y 0 - U y 1)
    (heq : ∀ i, fderiv ℝ U x (e 1) i = U x (sw i) * fderiv ℝ U x (e 0) i + lower (coefG G x, U x) i) :
    CodazziAt G (funL G U) (funP G U)
      (fun y => (funP G U y ^ 2 + curvLocal G y * (G y).det) / funL G U y) x := by
  obtain ⟨-, hq0, hab⟩ := hev.self_of_nhds
  have hN : (fun y => (funP G U y ^ 2 + curvLocal G y * (G y).det) / funL G U y) =ᶠ[𝓝 x]
      fun y => 2 * rt G y * (U y 0 * U y 1) / (U y 0 - U y 1) := by
    filter_upwards [hev] with y hy
    obtain ⟨h1, h2, h3⟩ := hy
    have h4 : curvLocal G y * (G y).det = -rt G y ^ 2 := by rw [h1, neg_neg]
    have h2' := h2.ne'
    have h3' := h3.ne'
    rw [h4, funP, funL]
    field_simp
    ring
  have hc (k : Fin 2) : DifferentiableAt ℝ (fun y => U y k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x hU
  have hpc (i k : Fin 2) : pd i (fun y => U y k) x = fderiv ℝ U x (e i) k := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x hU.hasFDerivAt
    have h2 : fderiv ℝ (fun y => U y k) x = _ := h1.fderiv
    rw [pd, h2]
    rfl
  have hsub := (hc 0).fun_sub (hc 1)
  have hadd := (hc 0).fun_add (hc 1)
  have h2q := hq.const_mul 2
  have hL (i : Fin 2) : pd i (funL G U) x = (2 * pd i (rt G) x * (U x 0 - U x 1) -
      2 * rt G x * (fderiv ℝ U x (e i) 0 - fderiv ℝ U x (e i) 1)) / (U x 0 - U x 1) ^ 2 := by
    refine (pd_div h2q hsub hab.ne' i).trans ?_
    rw [pd_const_mul hq, Residual.pd_sub (hc 0) (hc 1), hpc, hpc]
  have hP (i : Fin 2) : pd i (funP G U) x = ((pd i (rt G) x * (U x 0 + U x 1) +
      rt G x * (fderiv ℝ U x (e i) 0 + fderiv ℝ U x (e i) 1)) * (U x 0 - U x 1) -
      rt G x * (U x 0 + U x 1) * (fderiv ℝ U x (e i) 0 - fderiv ℝ U x (e i) 1)) / (U x 0 - U x 1) ^ 2 := by
    refine (pd_div (hq.fun_mul hadd) hsub hab.ne' i).trans ?_
    rw [Residual.pd_mul hq hadd, Residual.pd_add (hc 0) (hc 1), Residual.pd_sub (hc 0) (hc 1), hpc, hpc]
  have hN' (i : Fin 2) : pd i (fun y => (funP G U y ^ 2 + curvLocal G y * (G y).det) / funL G U y) x =
      ((2 * pd i (rt G) x * (U x 0 * U x 1) +
        2 * rt G x * (fderiv ℝ U x (e i) 0 * U x 1 + U x 0 * fderiv ℝ U x (e i) 1)) * (U x 0 - U x 1) -
      2 * rt G x * (U x 0 * U x 1) * (fderiv ℝ U x (e i) 0 - fderiv ℝ U x (e i) 1)) /
        (U x 0 - U x 1) ^ 2 := by
    have h1 : pd i (fun y => (funP G U y ^ 2 + curvLocal G y * (G y).det) / funL G U y) x =
        pd i (fun y => 2 * rt G y * (U y 0 * U y 1) / (U y 0 - U y 1)) x := by
      rw [pd, pd, hN.fderiv_eq]
    refine h1.trans ((pd_div (h2q.fun_mul ((hc 0).fun_mul (hc 1))) hsub hab.ne' i).trans ?_)
    rw [Residual.pd_mul h2q ((hc 0).fun_mul (hc 1)), pd_const_mul hq, Residual.pd_mul (hc 0) (hc 1),
      Residual.pd_sub (hc 0) (hc 1), hpc, hpc]
  have key := codazzi_algebra (c := coefG G x) hq0 hab rfl (heq 0) (heq 1)
  have hNx : (funP G U x ^ 2 + curvLocal G x * (G x).det) / funL G U x =
      2 * rt G x * (U x 0 * U x 1) / (U x 0 - U x 1) := hN.self_of_nhds
  rw [CodazziAt, hL, hP, hP, hN', hNx]
  exact key

/-- The values with `u₀ > u₁`. -/
def separated : Set (E 2) := {v | 0 < v 0 - v 1}

theorem isOpen_separated : IsOpen separated :=
  isOpen_lt continuous_const ((contDiff_coord 0).continuous.sub (contDiff_coord 1).continuous)

theorem dataG_apply (κ : ℝ) (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (x : E 2) :
    dataG κ (coefG G x) 0 = rt G x / κ ∧ dataG κ (coefG G x) 1 = -(rt G x / κ) := ⟨rfl, rfl⟩

theorem hasFDerivAt_slice {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : ℝ × E 2 → X} {δ : ℝ}
    {x : E 2} (hg : DifferentiableAt ℝ g (δ, x)) : HasFDerivAt (fun y => g (δ, y))
      ((fderiv ℝ g (δ, x)).comp (ContinuousLinearMap.inr ℝ ℝ (E 2))) x :=
  hg.hasFDerivAt.comp x (hasFDerivAt_prodMk_right δ x)

theorem rt_pair {R δ : ℝ} {G : ℝ → E 2 → Matrix (Fin 2) (Fin 2) ℝ} {x : E 2} (h : (δ, x) ∈ reg R G) :
    rt (G δ) x ^ 2 = -(curvLocal (G δ) x * (G δ x).det) ∧ 0 < rt (G δ) x :=
  ⟨rt_sq (q := (δ, x)) h, rt_pos (q := (δ, x)) h⟩

section Single

variable {R κ : ℝ} {G₀ : E 2 → Matrix (Fin 2) (Fin 2) ℝ}
  (hpos : ∀ x ∈ Metric.ball (0 : E 2) R, (G₀ x).PosDef)
  (hneg : ∀ x ∈ Metric.ball (0 : E 2) R, curvLocal G₀ x < 0)
include hpos hneg

theorem mem_reg_const {x : E 2} (hx : x ∈ Metric.ball (0 : E 2) R) : ((0 : ℝ), x) ∈ reg R fun _ => G₀ :=
  mem_reg_of_posDef (G := fun _ => G₀) (q := (0, x)) hx (hpos x hx) (hneg x hx)

theorem contDiffOn_coefG_single (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G₀ x i j) (Metric.ball 0 R)) :
    ContDiffOn ℝ ∞ (coefG G₀) (Metric.ball 0 R) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => coefG G₀ q.2) (reg R fun _ => G₀) :=
    contDiffOn_coefG (R := R) (G := fun _ => G₀) fun i j => (hG i j).comp contDiffOn_snd fun q hq => hq.2
  have h2 : ContDiff ℝ ∞ fun x : E 2 => ((0 : ℝ), x) := contDiff_const.prodMk contDiff_id
  exact h1.comp h2.contDiffOn fun x hx => mem_reg_const hpos hneg hx

theorem data_mem_separated (hκ : 0 < κ) : ∀ x ∈ Metric.ball (0 : E 2) R, dataG κ (coefG G₀ x) ∈ separated := by
  intro x hx
  have h0 : 0 < rt G₀ x := rt_pos (R := R) (G := fun _ => G₀) (q := (0, x)) (mem_reg_const hpos hneg hx)
  have h1 : 0 < rt G₀ x / κ := div_pos h0 hκ
  change 0 < dataG κ (coefG G₀ x) 0 - dataG κ (coefG G₀ x) 1
  rw [(dataG_apply κ G₀ x).1, (dataG_apply κ G₀ x).2]
  linarith

end Single

end CodazziSystem

open CodazziSystem in
/-- Local solutions of the Codazzi system on a disk that depends only on the metric at parameter `0`. The data
on the line `x₁ = 0` are `L = κ`, `P = 0`. The solutions are smooth in position and parameter, and at
parameter `0` they do not depend on the family. -/
theorem exists_codazzi_family (hE : HyperbolicExistence) (hU : HyperbolicUniqueness)
    (hC : HyperbolicContinuation) {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ)
    {G₀ : E 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G₀ x i j) (Metric.ball 0 R))
    (hpos : ∀ x ∈ Metric.ball (0 : E 2) R, (G₀ x).PosDef)
    (hneg : ∀ x ∈ Metric.ball (0 : E 2) R, curvLocal G₀ x < 0) :
    ∃ r > 0, r < R ∧ ∃ L₀ P₀ : E 2 → ℝ, ∀ G : ℝ → E 2 → Matrix (Fin 2) (Fin 2) ℝ, Paper.MetricFamily R G₀ G →
      ∃ δ₀ > 0, ∃ L P : ℝ → E 2 → ℝ,
        ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => L q.1 q.2) (Ioo (-δ₀) δ₀ ×ˢ Metric.ball 0 r) ∧
        ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => P q.1 q.2) (Ioo (-δ₀) δ₀ ×ˢ Metric.ball 0 r) ∧
        (∀ x ∈ Metric.ball (0 : E 2) r, L 0 x = L₀ x ∧ P 0 x = P₀ x) ∧
        ∀ δ ∈ Ioo (-δ₀) δ₀, ∀ x ∈ Metric.ball (0 : E 2) r, (G δ x).PosDef ∧ 0 < L δ x ∧
          (x 1 = 0 → L δ x = κ ∧ P δ x = 0) ∧
          CodazziAt (G δ) (L δ) (P δ)
            (fun y => (P δ y ^ 2 + curvLocal (G δ) y * (G δ y).det) / L δ y) x := by
  obtain ⟨r, hr, hrR, U₀, hfam⟩ := exists_family hE hU hC contDiff_lower (contDiff_dataG κ) hR
    (contDiffOn_coefG_single hpos hneg hG) isOpen_separated (data_mem_separated hpos hneg hκ)
  refine ⟨r, hr, hrR, funL G₀ U₀, funP G₀ U₀, fun G hGf => ?_⟩
  have hball : Metric.ball (0 : E 2) r ⊆ Metric.ball 0 R := Metric.ball_subset_ball hrR.le
  have hrt₀ : ∀ x ∈ Metric.ball (0 : E 2) R, rt (G 0) x = rt G₀ x := fun x hx => by
    rw [rt, rt, Residual.curvLocal_congr Metric.isOpen_ball hx hGf.start, hGf.start x hx]
  obtain ⟨δ₀, hδ₀, U, hUs, hU0, hUp⟩ := hfam (reg R G) (fun q => coefG (G q.1) q.2) (isOpen_reg hGf.smooth)
    (contDiffOn_coefG hGf.smooth) fun x hx => by
      refine ⟨mem_reg_of_posDef (q := (0, x)) hx ?_ ?_, coefG_congr Metric.isOpen_ball hGf.start hx⟩
      · dsimp only
        rw [hGf.start x hx]
        exact hpos x hx
      · dsimp only
        rw [Residual.curvLocal_congr Metric.isOpen_ball hx hGf.start]
        exact hneg x hx
  have hopen : IsOpen (Ioo (-δ₀) δ₀ ×ˢ Metric.ball (0 : E 2) r) := isOpen_Ioo.prod Metric.isOpen_ball
  have hsub : Ioo (-δ₀) δ₀ ×ˢ Metric.ball (0 : E 2) r ⊆ reg R G := fun q hq => (hUp q.1 hq.1 q.2 hq.2).1
  have hq := (contDiffOn_rt hGf.smooth).mono hsub
  have hUc (k : Fin 2) : ContDiffOn ℝ ∞ (fun q => U q k) (Ioo (-δ₀) δ₀ ×ˢ Metric.ball (0 : E 2) r) :=
    (contDiff_coord k).comp_contDiffOn hUs
  have hne : ∀ q ∈ Ioo (-δ₀) δ₀ ×ˢ Metric.ball (0 : E 2) r, U q 0 - U q 1 ≠ 0 := fun q hq =>
    ne_of_gt (hUp q.1 hq.1 q.2 hq.2).2.1
  refine ⟨δ₀, hδ₀, fun δ => funL (G δ) fun y => U (δ, y), fun δ => funP (G δ) fun y => U (δ, y),
    (contDiffOn_const.mul hq).div ((hUc 0).sub (hUc 1)) hne,
    (hq.mul ((hUc 0).add (hUc 1))).div ((hUc 0).sub (hUc 1)) hne, fun x hx => ?_, fun δ hδ x hx => ?_⟩
  · simp only [funL, funP, hU0 x hx, hrt₀ x (hball hx), and_self]
  · obtain ⟨h1, h2, h3, h4⟩ := hUp δ hδ x hx
    have h2' : 0 < U (δ, x) 0 - U (δ, x) 1 := h2
    have hrtp : 0 < rt (G δ) x := (rt_pair h1).2
    refine ⟨posDef_of_pos (hGf.symm δ x h1.1) h1.2.1 h1.2.2.1, div_pos (by positivity) h2', fun hx1 => ?_, ?_⟩
    · have h5 := h3 hx1
      have h6 : U (δ, x) 0 = rt (G δ) x / κ := by rw [h5]; exact (dataG_apply κ (G δ) x).1
      have h7 : U (δ, x) 1 = -(rt (G δ) x / κ) := by rw [h5]; exact (dataG_apply κ (G δ) x).2
      simp only [funL, funP, h6, h7]
      constructor
      · field_simp
        ring
      · simp
    · have hn := hopen.mem_nhds (show (δ, x) ∈ Ioo (-δ₀) δ₀ ×ˢ Metric.ball (0 : E 2) r from ⟨hδ, hx⟩)
      have hUd := (hUs.contDiffAt hn).differentiableAt (by simp)
      have hqd := (hq.contDiffAt hn).differentiableAt (by simp)
      have hUl := hasFDerivAt_slice (g := U) hUd
      have hql := hasFDerivAt_slice (g := fun q : ℝ × E 2 => rt (G q.1) q.2) hqd
      have hUe (v : E 2) : fderiv ℝ (fun y => U (δ, y)) x v = fderiv ℝ U (δ, x) (0, v) := by
        rw [hUl.fderiv]
        rfl
      refine codazziAt_of_diag (G := G δ) (U := fun y => U (δ, y)) (x := x) hUl.differentiableAt hql.differentiableAt ?_ fun i => ?_
      · filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        have h5 := hUp δ hδ y hy
        exact ⟨(rt_pair h5.1).1, (rt_pair h5.1).2, h5.2.1⟩
      · rw [hUe, hUe]
        exact h4 i

end SurfaceEmbedding
