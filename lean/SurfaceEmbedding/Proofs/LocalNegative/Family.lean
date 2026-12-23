-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LocalNegative.Immersion

@[expose] public section

/-!
# Surfaces in `ℝ³` with a parameter

For a smooth family of first and second forms that satisfy the Gauss and Codazzi equations the frame system has
a solution on a disk whose radius depends only on the forms at parameter `0`.
-/

namespace SurfaceEmbedding.LocalNegative

open Set Topology
open scoped ContDiff

/-- The third coefficient of the second form, from the Gauss equation. -/
noncomputable def third (b : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (L P : E 2 → ℝ) (y : E 2) : ℝ :=
  (P y ^ 2 + curvLocal b y * (b y).det) / L y

/-- The coefficient matrices of the frame system for the first form `b` and the second form `(L, P)`. -/
noncomputable def coefs (b : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (L P : E 2 → ℝ) (i : Fin 2) :
    E 2 → Matrix (Fin 3) (Fin 3) ℝ := coefM b L P (third b L P) i

/-- The norm of the coefficient form at a point. -/
noncomputable def formNorm (A : Fin 2 → E 2 → Matrix (Fin 3) (Fin 3) ℝ) (x : E 2) : ℝ :=
  ‖form (fun i _ => A i) (0, x)‖

lemma formNorm_nonneg (A : Fin 2 → E 2 → Matrix (Fin 3) (Fin 3) ℝ) (x : E 2) : 0 ≤ formNorm A x :=
  norm_nonneg (form (fun i _ => A i) (0, x))

/-- A smooth family of solutions of the Gauss and Codazzi equations on the ball of radius `r₁`, with
prescribed forms at parameter `0` and prescribed values at the centre. -/
structure Fam (r₁ κ : ℝ) (b₀ : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (L₀ P₀ : E 2 → ℝ)
    (b : ℝ → E 2 → Matrix (Fin 2) (Fin 2) ℝ) (L P : ℝ → E 2 → ℝ) (δ₀ : ℝ) : Prop where
  pos : 0 < δ₀
  smooth_b : ∀ i j, Joint (Ioo (-δ₀) δ₀) (Metric.ball 0 r₁) fun δ x => b δ x i j
  smooth_L : Joint (Ioo (-δ₀) δ₀) (Metric.ball 0 r₁) L
  smooth_P : Joint (Ioo (-δ₀) δ₀) (Metric.ball 0 r₁) P
  start_b : ∀ x ∈ Metric.ball (0 : E 2) r₁, b 0 x = b₀ x
  start_L : ∀ x ∈ Metric.ball (0 : E 2) r₁, L 0 x = L₀ x
  start_P : ∀ x ∈ Metric.ball (0 : E 2) r₁, P 0 x = P₀ x
  posDef : ∀ δ ∈ Ioo (-δ₀) δ₀, ∀ x ∈ Metric.ball (0 : E 2) r₁, (b δ x).PosDef
  L_pos : ∀ δ ∈ Ioo (-δ₀) δ₀, ∀ x ∈ Metric.ball (0 : E 2) r₁, 0 < L δ x
  codazzi : ∀ δ ∈ Ioo (-δ₀) δ₀, ∀ x ∈ Metric.ball (0 : E 2) r₁,
    CodazziAt (b δ) (L δ) (P δ) (third (b δ) (L δ) (P δ)) x
  b_zero : ∀ δ ∈ Ioo (-δ₀) δ₀, b δ 0 = 1
  chr_zero : ∀ δ ∈ Ioo (-δ₀) δ₀, ∀ k i j, christoffel (b δ) k i j 0 = 0
  sec_zero : ∀ δ ∈ Ioo (-δ₀) δ₀, L δ 0 = κ ∧ P δ 0 = 0 ∧ third (b δ) (L δ) (P δ) 0 = -κ

lemma symm_of_posDef {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) (i j : Fin 2) : A i j = A j i :=
  congrFun (congrFun (Residual.transpose_of_posDef hA) j) i

namespace Fam

variable {r₁ κ δ₀ : ℝ} {b₀ : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {L₀ P₀ : E 2 → ℝ}
  {b : ℝ → E 2 → Matrix (Fin 2) (Fin 2) ℝ} {L P : ℝ → E 2 → ℝ}

/-- The coefficient matrices of the family. -/
noncomputable def cf (b : ℝ → E 2 → Matrix (Fin 2) (Fin 2) ℝ) (L P : ℝ → E 2 → ℝ) (i : Fin 2) (δ : ℝ) :
    E 2 → Matrix (Fin 3) (Fin 3) ℝ := coefs (b δ) (L δ) (P δ) i

lemma joint_coef (H : Fam r₁ κ b₀ L₀ P₀ b L P δ₀) (i : Fin 2) (k l : Fin 3) :
    Joint (Ioo (-δ₀) δ₀) (Metric.ball 0 r₁) fun δ x => cf b L P i δ x k l := by
  have hdet : ∀ δ ∈ Ioo (-δ₀) δ₀, ∀ x ∈ Metric.ball (0 : E 2) r₁, (b δ x).det ≠ 0 :=
    fun δ hδ x hx => (H.posDef δ hδ x hx).det_pos.ne'
  have hΓ := Joint.christoffel isOpen_Ioo Metric.isOpen_ball H.smooth_b hdet
  have hN : Joint (Ioo (-δ₀) δ₀) (Metric.ball 0 r₁) fun δ => third (b δ) (L δ) (P δ) := by
    have h1 := (H.smooth_P.mul H.smooth_P).add
      ((Joint.curvLocal isOpen_Ioo Metric.isOpen_ball H.smooth_b hdet).mul (Joint.det H.smooth_b))
    refine (h1.div H.smooth_L fun δ hδ x hx => (H.L_pos δ hδ x hx).ne').congr fun δ _ x _ => ?_
    rw [third, pow_two]
  have hs : ∀ i j, Joint (Ioo (-δ₀) δ₀) (Metric.ball 0 r₁) fun δ x =>
      secM (L δ) (P δ) (third (b δ) (L δ) (P δ)) x i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact H.smooth_L
    · exact H.smooth_P
    · exact H.smooth_P
    · exact hN
  have hA : ∀ i j, Joint (Ioo (-δ₀) δ₀) (Metric.ball 0 r₁) fun δ x =>
      -shapeM (b δ) (L δ) (P δ) (third (b δ) (L δ) (P δ)) x i j := by
    intro i j
    refine (Joint.sum (s := Finset.univ) fun k _ =>
      (hs i k).mul (Joint.inv H.smooth_b hdet k j)).neg.congr fun δ _ x _ => ?_
    rw [shapeM, Matrix.mul_apply]
  fin_cases k <;> fin_cases l
  · exact hΓ 0 i 0
  · exact hΓ 1 i 0
  · exact hs i 0
  · exact hΓ 0 i 1
  · exact hΓ 1 i 1
  · exact hs i 1
  · exact hA i 0
  · exact hA i 1
  · exact Joint.const 0

lemma smoothM_coef (H : Fam r₁ κ b₀ L₀ P₀ b L P δ₀) {δ : ℝ} (hδ : δ ∈ Ioo (-δ₀) δ₀) (i : Fin 2) :
    SmoothM (cf b L P i δ) (Metric.ball 0 r₁) := fun k l => (H.joint_coef i k l).slice hδ

lemma flat (H : Fam r₁ κ b₀ L₀ P₀ b L P δ₀) {δ : ℝ} (hδ : δ ∈ Ioo (-δ₀) δ₀) {x : E 2}
    (hx : x ∈ Metric.ball (0 : E 2) r₁) : Flat (form (cf b L P)) (δ, x) := by
  have hs : ∀ y ∈ Metric.ball (0 : E 2) r₁, ∀ i j, b δ y i j = b δ y j i :=
    fun y hy => symm_of_posDef (H.posDef δ hδ y hy)
  refine flat_form isOpen_Ioo Metric.isOpen_ball H.joint_coef hδ hx ?_ fun l => ?_
  · refine curvM_eq_zero Metric.isOpen_ball (H.smoothM_coef hδ) (fun i j => (H.smooth_b i j).slice hδ)
      (fun y hy => (H.posDef δ hδ y hy).det_pos.ne') hs hx ?_ (H.codazzi δ hδ x hx)
    have hL := (H.L_pos δ hδ x hx).ne'
    rw [third]
    field_simp
    ring
  · have h1 := fun k => christoffel_symm Metric.isOpen_ball hs hx k 0 1
    fin_cases l
    · exact h1 0
    · exact h1 1
    · rfl

lemma start (H : Fam r₁ κ b₀ L₀ P₀ b L P δ₀) {x : E 2} (hx : x ∈ Metric.ball (0 : E 2) r₁) (i : Fin 2) :
    cf b L P i 0 x = coefs b₀ L₀ P₀ i x := by
  have h1 := Residual.christoffel_congr Metric.isOpen_ball hx H.start_b
  have h2 := Residual.curvLocal_congr Metric.isOpen_ball hx H.start_b
  have h3 : third (b 0) (L 0) (P 0) x = third b₀ L₀ P₀ x := by
    rw [third, third, h2, H.start_b x hx, H.start_L x hx, H.start_P x hx]
  have h4 : secM (L 0) (P 0) (third (b 0) (L 0) (P 0)) x = secM L₀ P₀ (third b₀ L₀ P₀) x := by
    rw [secM, secM, h3, H.start_L x hx, H.start_P x hx]
  have h5 : shapeM (b 0) (L 0) (P 0) (third (b 0) (L 0) (P 0)) x =
      shapeM b₀ L₀ P₀ (third b₀ L₀ P₀) x := by
    rw [shapeM, shapeM, h4, H.start_b x hx]
  simp only [cf, coefs, coefM, h1, h4, h5]

lemma formNorm_start (H : Fam r₁ κ b₀ L₀ P₀ b L P δ₀) {x : E 2} (hx : x ∈ Metric.ball (0 : E 2) r₁) :
    ‖form (cf b L P) (0, x)‖ = formNorm (coefs b₀ L₀ P₀) x := by
  have h1 : form (cf b L P) (0, x) = form (fun i _ => coefs b₀ L₀ P₀ i) (0, x) := by
    simp only [form, H.start hx]
  rw [h1, formNorm]

lemma formNorm_cf (H : Fam r₁ κ b₀ L₀ P₀ b L P δ₀) {x : E 2} (hx : x ∈ Metric.ball (0 : E 2) r₁) :
    formNorm (fun i => cf b L P i 0) x = formNorm (coefs b₀ L₀ P₀) x := by
  simp only [formNorm, form, H.start hx]

lemma continuousAt_form (H : Fam r₁ κ b₀ L₀ P₀ b L P δ₀) {δ : ℝ} (hδ : δ ∈ Ioo (-δ₀) δ₀) {x : E 2}
    (hx : x ∈ Metric.ball (0 : E 2) r₁) : ContinuousAt (form (cf b L P)) (δ, x) :=
  (contDiffOn_form H.joint_coef).continuousOn.continuousAt
    ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds ⟨hδ, hx⟩)

lemma zero_mem (H : Fam r₁ κ b₀ L₀ P₀ b L P δ₀) : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ :=
  ⟨by linarith [H.pos], H.pos⟩

/-- The coefficients at parameter `0` are bounded on a smaller closed ball. -/
lemma exists_bound (H : Fam r₁ κ b₀ L₀ P₀ b L P δ₀) (hr₁ : 0 < r₁) :
    ∃ C₀, ∀ x ∈ Metric.closedBall (0 : E 2) (r₁ / 2), formNorm (coefs b₀ L₀ P₀) x ≤ C₀ := by
  have hsub : Metric.closedBall (0 : E 2) (r₁ / 2) ⊆ Metric.ball 0 r₁ :=
    Metric.closedBall_subset_ball (by linarith)
  have h1 : ∀ x ∈ Metric.ball (0 : E 2) r₁, ContinuousAt (fun x => form (cf b L P) (0, x)) x := by
    intro x hx
    have h2 : ContinuousAt (fun x : E 2 => ((0 : ℝ), x)) x := by fun_prop
    exact ContinuousAt.comp (g := form (cf b L P)) (f := fun x : E 2 => ((0 : ℝ), x)) (x := x)
      (H.continuousAt_form H.zero_mem hx) h2
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : E 2) (r₁ / 2)).exists_bound_of_continuousOn
    (f := fun x => form (cf b L P) (0, x)) fun x hx => (h1 x (hsub hx)).continuousWithinAt
  exact ⟨C₀, fun x hx => (H.formNorm_start (hsub hx)).symm.trans_le (hC₀ x hx)⟩

/-- The frame system of the family has a solution on a ball that depends only on the forms at parameter
`0`. -/
lemma exists_solution (H : Fam r₁ κ b₀ L₀ P₀ b L P δ₀) {C₀ r : ℝ}
    (hC₀ : ∀ x ∈ Metric.closedBall (0 : E 2) (r₁ / 2), formNorm (coefs b₀ L₀ P₀) x ≤ C₀) (hr : 0 < r)
    (hr₁ : r ≤ r₁ / 2) (hCr : (C₀ + 1) * r ≤ 1 / 8) :
    ∃ δ₁ > 0, δ₁ ≤ δ₀ ∧ ∃ F : ℝ → E 2 → Fr,
      ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => F q.1 q.2) (Ioo (-δ₁) δ₁ ×ˢ Metric.ball 0 r) ∧
      ∀ δ ∈ Ioo (-δ₁) δ₁, F δ 0 = fr₀ ∧ ∀ x ∈ Metric.ball (0 : E 2) r,
        FrameAt (fun i => cf b L P i δ) (F δ) x ∧ ‖F δ x - fr₀‖ ≤ 1 / 4 := by
  have hsub : Metric.closedBall (0 : E 2) (r₁ / 2) ⊆ Metric.ball 0 r₁ :=
    Metric.closedBall_subset_ball (by linarith)
  have hsub' : Metric.ball (0 : E 2) r ⊆ Metric.closedBall 0 (r₁ / 2) :=
    (Metric.ball_subset_ball hr₁).trans Metric.ball_subset_closedBall
  have hC0 : 0 ≤ C₀ := (formNorm_nonneg _ 0).trans (hC₀ 0 (Metric.mem_closedBall_self (by linarith)))
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : E 2) (r₁ / 2),
      ‖form (cf b L P) (δ, x)‖ < C₀ + 1 := by
    refine (isCompact_closedBall (0 : E 2) (r₁ / 2)).eventually_forall_of_forall_eventually
      fun x hx => ?_
    have h2 : ContinuousAt (fun z => ‖form (cf b L P) z‖) (0, x) :=
      ContinuousAt.norm (E := E 2 →L[ℝ] Fr →L[ℝ] Fr) (f := form (cf b L P))
        (H.continuousAt_form H.zero_mem (hsub hx))
    refine h2.eventually_lt continuousAt_const ?_
    rw [H.formNorm_start (hsub hx)]
    exact (hC₀ x hx).trans_lt (lt_add_one C₀)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
  have hδ₁ : 0 < min ε δ₀ := lt_min hε H.pos
  have hIoo : Ioo (-min ε δ₀) (min ε δ₀) ⊆ Ioo (-δ₀) δ₀ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have hprod : Ioo (-min ε δ₀) (min ε δ₀) ×ˢ Metric.ball (0 : E 2) r ⊆
      Ioo (-δ₀) δ₀ ×ˢ Metric.ball 0 r₁ := prod_mono hIoo (hsub'.trans hsub)
  obtain ⟨F, hF, hF'⟩ := exists_total_solution (V := Fr) (Ω := form (cf b L P)) (C := C₀ + 1) isOpen_Ioo hr
    ((contDiffOn_form H.joint_coef).mono hprod)
    (fun δ hδ y hy => (hball (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨(neg_le_neg (min_le_left _ _)).trans_lt hδ.1, hδ.2.trans_le (min_le_left _ _)⟩) y
        (hsub' hy)).le) (by linarith) (by linarith) (fun z hz => H.flat (hprod hz).1 (hprod hz).2) fr₀
  refine ⟨min ε δ₀, hδ₁, min_le_right _ _, F, hF, fun δ hδ => ⟨(hF' δ hδ).1, fun x hx => ?_⟩⟩
  obtain ⟨h2, h3⟩ := (hF' δ hδ).2 x hx
  refine ⟨h2, h3.trans ?_⟩
  have h4 : 0 ≤ 2 * ((C₀ + 1) * r) := by positivity
  calc 2 * ((C₀ + 1) * r) * ‖fr₀‖ ≤ 2 * ((C₀ + 1) * r) * 1 := mul_le_mul_of_nonneg_left norm_fr₀_le h4
    _ ≤ 1 / 4 := by linarith

/-- The Gram matrix of the frame is the first form. -/
lemma gram (H : Fam r₁ κ b₀ L₀ P₀ b L P δ₀) {δ r : ℝ} (hδ : δ ∈ Ioo (-δ₀) δ₀) (hr : r < r₁) {F : E 2 → Fr}
    (h0 : F 0 = fr₀) (hF : ∀ x ∈ Metric.ball (0 : E 2) r, FrameAt (fun i => cf b L P i δ) F x) {x : E 2}
    (hx : x ∈ Metric.ball (0 : E 2) r) (i j : Fin 2) :
    inner ℝ ((F x).2 i.castSucc) ((F x).2 j.castSucc) = b δ x i j := by
  have hsub : Metric.closedBall (0 : E 2) r ⊆ Metric.ball 0 r₁ := Metric.closedBall_subset_ball hr
  have hsub' : Metric.ball (0 : E 2) r ⊆ Metric.ball 0 r₁ := Metric.ball_subset_ball hr.le
  have hbs : ∀ i j, ContDiffOn ℝ ∞ (fun x => b δ x i j) (Metric.ball 0 r₁) :=
    fun i j => (H.smooth_b i j).slice hδ
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E 2) r).exists_bound_of_continuousOn
    (f := fun x => fun (i : Fin 2) (k l : Fin 3) => cf b L P i δ x k l)
    (continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => continuousOn_pi.2 fun l =>
      (H.smoothM_coef hδ i k l).continuousOn.mono hsub)
  have h1 := gram_eq (B := gramM (b δ)) (K := K) hF
    (fun x hx k l => (smoothM_gramM hbs).differentiableAt Metric.isOpen_ball (hsub' hx) k l)
    (fun x hx i => pdM_gramM Metric.isOpen_ball (fun y hy => (H.posDef δ hδ y hy).det_pos.ne')
      (fun y hy => symm_of_posDef (H.posDef δ hδ y hy)) (hsub' hx) i)
    (fun x hx i k l => ((norm_le_pi_norm (fun l => cf b L P i δ x k l) l).trans
      ((norm_le_pi_norm (fun k l => cf b L P i δ x k l) k).trans
        (norm_le_pi_norm (fun i k l => cf b L P i δ x k l) i))).trans
          (hK x (Metric.ball_subset_closedBall hx)))
    (fun k l => by
      rw [h0, inner_fr₀]
      fin_cases k <;> fin_cases l <;> simp [gramM, H.b_zero δ hδ]) hx i.castSucc j.castSucc
  rw [h1]
  fin_cases i <;> fin_cases j <;> rfl

/-- The jet of the map at the centre. -/
lemma centerJet (H : Fam r₁ κ b₀ L₀ P₀ b L P δ₀) {δ r s : ℝ} (hδ : δ ∈ Ioo (-δ₀) δ₀) (hr : 0 < r)
    {F : E 2 → Fr} (h0 : F 0 = fr₀)
    (hF : ∀ x ∈ Metric.ball (0 : E 2) r, FrameAt (fun i => cf b L P i δ) F x)
    (hs : ContDiffAt ℝ ∞ (surf F (s * κ)) 0) : Paper.CenterJet κ s (surf F (s * κ)) := by
  obtain ⟨h1, h2, h3⟩ := H.sec_zero δ hδ
  refine centerJet_surf hr hF h0 hs (fun i j l => ?_) h1 h2 h2 h3
  have h4 := H.chr_zero δ hδ
  fin_cases j <;> fin_cases l
  · exact h4 0 i 0
  · exact h4 1 i 0
  · exact h4 0 i 1
  · exact h4 1 i 1

end Fam

/-- Two solutions of the same frame system with the same initial value are equal. -/
lemma frame_unique {A A' : Fin 2 → E 2 → Matrix (Fin 3) (Fin 3) ℝ} {F F' : E 2 → Fr} {r K : ℝ}
    (h : ∀ x ∈ Metric.ball (0 : E 2) r, FrameAt A F x)
    (h' : ∀ x ∈ Metric.ball (0 : E 2) r, FrameAt A' F' x)
    (hA : ∀ x ∈ Metric.ball (0 : E 2) r, ∀ i, A i x = A' i x)
    (hK : ∀ x ∈ Metric.ball (0 : E 2) r, formNorm A x ≤ K) (h0 : F 0 = F' 0) :
    ∀ x ∈ Metric.ball (0 : E 2) r, F x = F' x := by
  intro x hx
  refine sub_eq_zero.1 (eq_zero_of_norm_fderiv_le (Z := fun x => F x - F' x)
    (Z' := fun x => (form (fun i _ => A i) (0, x)).flip (F x - F' x)) (C := K) (sub_eq_zero.2 h0)
    (fun x hx => ?_) (fun x hx => ?_) x hx)
  · have h1 : form (fun i _ => A' i) (0, x) = form (fun i _ => A i) (0, x) := by
      simp only [form, hA x hx]
    have h2 := h' x hx
    rw [FrameAt, h1] at h2
    rw [map_sub]
    exact (h x hx).fun_sub h2
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_mul_of_nonneg_right (hK x hx) (norm_nonneg _)

end SurfaceEmbedding.LocalNegative
