-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.ResidualCurvature
public import SurfaceEmbedding.Paper.LocalNegative

@[expose] public section

/-!
# The coefficients of the Codazzi system for a family of metrics

The Christoffel symbols and the curvature of a smooth family of metric matrices are smooth in position and
parameter.
-/

namespace SurfaceEmbedding.CodazziSystem

open Set Topology Filter Matrix
open scoped ContDiff

section Slices

variable {V : Set (ℝ × E 2)}

/-- A partial derivative at a fixed parameter is a derivative of the joint function. -/
theorem pd_slice {f : ℝ → E 2 → ℝ} {q : ℝ × E 2}
    (hf : DifferentiableAt ℝ (fun q : ℝ × E 2 => f q.1 q.2) q) (i : Fin 2) :
    pd i (f q.1) q.2 = fderiv ℝ (fun q : ℝ × E 2 => f q.1 q.2) q (0, e i) := by
  have h := HasFDerivAt.comp (g := fun q : ℝ × E 2 => f q.1 q.2) q.2 hf.hasFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
  have h' : fderiv ℝ (f q.1) q.2 = _ := h.fderiv
  rw [pd, h']
  rfl

theorem contDiffOn_pd_slice (hV : IsOpen V) {f : ℝ → E 2 → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => f q.1 q.2) V) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => pd i (f q.1) q.2) V :=
  ((hf.fderiv_of_isOpen (m := ∞) hV (by simp)).clm_apply contDiffOn_const).congr fun q hq =>
    pd_slice ((hf.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)) i

variable {G : ℝ → E 2 → Matrix (Fin 2) (Fin 2) ℝ}
  (hG : ∀ i j, ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => G q.1 q.2 i j) V)
include hG

theorem contDiffOn_det_slice : ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => (G q.1 q.2).det) V := by
  simp only [det_fin_two]
  exact ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))

theorem contDiffOn_inv_slice (hdet : ∀ q ∈ V, (G q.1 q.2).det ≠ 0) (k l : Fin 2) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => (G q.1 q.2)⁻¹ k l) V := by
  have ha : ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => (G q.1 q.2).adjugate k l) V := by
    simp only [adjugate_fin_two]
    fin_cases k <;> fin_cases l
    · exact hG 1 1
    · exact (hG 0 1).neg
    · exact (hG 1 0).neg
    · exact hG 0 0
  refine (((contDiffOn_det_slice hG).inv hdet).mul ha).congr fun y _ => ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rfl

theorem contDiffOn_christoffel_slice (hV : IsOpen V) (hdet : ∀ q ∈ V, (G q.1 q.2).det ≠ 0) (k i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => christoffel (G q.1) k i j q.2) V := by
  have hp (c i j : Fin 2) : ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => pd c (fun y => G q.1 y i j) q.2) V :=
    contDiffOn_pd_slice hV (f := fun δ y => G δ y i j) (hG i j) c
  exact contDiffOn_const.mul (ContDiffOn.sum fun l _ => (contDiffOn_inv_slice hG hdet k l).mul
    (((hp i j l).add (hp j i l)).sub (hp l i j)))

theorem contDiffOn_curvLocal_slice (hV : IsOpen V) (hdet : ∀ q ∈ V, (G q.1 q.2).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => curvLocal (G q.1) q.2) V := by
  have hc (k i j : Fin 2) := contDiffOn_christoffel_slice hG hV hdet k i j
  have hp (c k i j : Fin 2) :
      ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => pd c (christoffel (G q.1) k i j) q.2) V :=
    contDiffOn_pd_slice hV (f := fun δ y => christoffel (G δ) k i j y) (hc k i j) c
  exact (ContDiffOn.sum fun l _ => (((hp 0 l 1 1).sub (hp 1 l 0 1)).add (ContDiffOn.sum fun m _ =>
    ((hc m 1 1).mul (hc l 0 m)).sub ((hc m 0 1).mul (hc l 1 m)))).mul (hG l 0)).div
      (contDiffOn_det_slice hG) hdet

end Slices

/-- The root of `-K det G`. -/
noncomputable def rt (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (x : E 2) : ℝ :=
  √(-(curvLocal G x * (G x).det))

/-- The coefficients of the Codazzi system. -/
noncomputable def coefG (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (x : E 2) : Fin 9 → ℝ :=
  ![pd 1 (rt G) x / (2 * rt G x), pd 0 (rt G) x / (2 * rt G x), christoffel G 0 0 1 x,
    christoffel G 1 0 1 x, christoffel G 0 0 0 x, christoffel G 1 0 0 x, christoffel G 0 1 1 x,
    christoffel G 1 1 1 x, rt G x]

/-- The points where the matrix is positive and the curvature is negative. -/
def reg (R : ℝ) (G : ℝ → E 2 → Matrix (Fin 2) (Fin 2) ℝ) : Set (ℝ × E 2) :=
  {q | q.2 ∈ Metric.ball (0 : E 2) R ∧ 0 < G q.1 q.2 0 0 ∧ 0 < (G q.1 q.2).det ∧
    curvLocal (G q.1) q.2 * (G q.1 q.2).det < 0}

section Family

variable {R : ℝ} {G : ℝ → E 2 → Matrix (Fin 2) (Fin 2) ℝ}
  (hG : ∀ i j, ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => G q.1 q.2 i j) (univ ×ˢ Metric.ball 0 R))
include hG

theorem isOpen_reg : IsOpen (reg R G) := by
  have h0 : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : E 2) R) := isOpen_univ.prod Metric.isOpen_ball
  have h1 := (hG 0 0).continuousOn.isOpen_inter_preimage h0 (isOpen_Ioi (a := (0 : ℝ)))
  have h2 := (contDiffOn_det_slice hG).continuousOn.isOpen_inter_preimage h0 (isOpen_Ioi (a := (0 : ℝ)))
  have h3 := h1.inter h2
  set V := (univ : Set ℝ) ×ˢ Metric.ball (0 : E 2) R ∩ (fun q : ℝ × E 2 => G q.1 q.2 0 0) ⁻¹' Ioi 0 ∩
    (univ ×ˢ Metric.ball (0 : E 2) R ∩ (fun q : ℝ × E 2 => (G q.1 q.2).det) ⁻¹' Ioi 0) with hV
  have hsub : V ⊆ univ ×ˢ Metric.ball 0 R := fun q hq => hq.1.1
  have hG' (i j : Fin 2) := (hG i j).mono hsub
  have hdet : ∀ q ∈ V, (G q.1 q.2).det ≠ 0 := fun q hq => ne_of_gt hq.2.2
  have h4 := ((contDiffOn_curvLocal_slice hG' h3 hdet).mul
    (contDiffOn_det_slice hG')).continuousOn.isOpen_inter_preimage h3 (isOpen_Iio (a := (0 : ℝ)))
  convert h4 using 1
  ext q
  simp only [reg, hV, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, true_and, mem_preimage, mem_Ioi,
    mem_Iio]
  tauto

theorem contDiffOn_reg (i j : Fin 2) : ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => G q.1 q.2 i j) (reg R G) :=
  (hG i j).mono fun _ hq => ⟨mem_univ _, hq.1⟩

omit hG in
theorem rt_pos {q : ℝ × E 2} (hq : q ∈ reg R G) : 0 < rt (G q.1) q.2 :=
  Real.sqrt_pos.2 (by linarith [hq.2.2.2])

omit hG in
theorem rt_sq {q : ℝ × E 2} (hq : q ∈ reg R G) :
    rt (G q.1) q.2 ^ 2 = -(curvLocal (G q.1) q.2 * (G q.1 q.2).det) :=
  Real.sq_sqrt (by linarith [hq.2.2.2])

theorem contDiffOn_rt : ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => rt (G q.1) q.2) (reg R G) := by
  have h1 := contDiffOn_reg hG
  have h2 := ((contDiffOn_curvLocal_slice h1 (isOpen_reg hG) fun q hq => hq.2.2.1.ne').mul
    (contDiffOn_det_slice h1)).neg
  exact h2.sqrt fun q hq => (neg_pos.2 hq.2.2.2).ne'

theorem contDiffOn_coefG : ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => coefG (G q.1) q.2) (reg R G) := by
  have h1 := contDiffOn_rt hG
  have hc := contDiffOn_christoffel_slice (contDiffOn_reg hG) (isOpen_reg hG) fun q hq => hq.2.2.1.ne'
  have h2 (i : Fin 2) : ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => pd i (rt (G q.1)) q.2 / (2 * rt (G q.1) q.2))
      (reg R G) :=
    (contDiffOn_pd_slice (isOpen_reg hG) (f := fun δ => rt (G δ)) h1 i).div (contDiffOn_const.mul h1)
      fun q hq => (mul_pos two_pos (rt_pos hq)).ne'
  refine contDiffOn_pi.2 fun k => ?_
  fin_cases k
  exacts [h2 1, h2 0, hc 0 0 1, hc 1 0 1, hc 0 0 0, hc 1 0 0, hc 0 1 1, hc 1 1 1, h1]

end Family

/-- The coefficients depend only on the metric near the point. -/
theorem coefG_congr {G G' : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {W : Set (E 2)} (hW : IsOpen W)
    (h : ∀ y ∈ W, G y = G' y) {x : E 2} (hx : x ∈ W) : coefG G x = coefG G' x := by
  have h1 : ∀ y ∈ W, rt G y = rt G' y := fun y hy => by
    rw [rt, rt, Residual.curvLocal_congr hW hy h, h y hy]
  have h2 (k i j : Fin 2) := Residual.christoffel_congr hW hx h k i j
  simp only [coefG, h1 x hx, h2, Residual.pd_congr hW hx h1]

/-- Positive definite symmetric matrices of size two. -/
theorem posDef_of_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hs : A.transpose = A) (h0 : 0 < A 0 0)
    (hdet : 0 < A.det) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc => ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hs]
  · have h01 : A 1 0 = A 0 1 := congrFun (congrFun hs 0) 1
    rw [det_fin_two, h01] at hdet
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial, h01]
    have h1 : 0 < A 0 0 * (c 0 * (A 0 0 * c 0 + A 0 1 * c 1) + c 1 * (A 0 1 * c 0 + A 1 1 * c 1)) := by
      have h2 : A 0 0 * (c 0 * (A 0 0 * c 0 + A 0 1 * c 1) + c 1 * (A 0 1 * c 0 + A 1 1 * c 1)) =
          (A 0 0 * c 0 + A 0 1 * c 1) ^ 2 + (A 0 0 * A 1 1 - A 0 1 * A 0 1) * c 1 ^ 2 := by ring
      rw [h2]
      by_cases h3 : c 1 = 0
      · have h4 : c 0 ≠ 0 := fun h4 => hc (by ext i; fin_cases i <;> simp [h3, h4])
        rw [h3]
        have : 0 < (A 0 0 * c 0) ^ 2 := by positivity
        simpa using this
      · have : 0 < (A 0 0 * A 1 1 - A 0 1 * A 0 1) * c 1 ^ 2 := by positivity
        positivity
    exact (mul_pos_iff_of_pos_left h0).1 h1

theorem mem_reg_of_posDef {R : ℝ} {G : ℝ → E 2 → Matrix (Fin 2) (Fin 2) ℝ} {q : ℝ × E 2}
    (hq : q.2 ∈ Metric.ball (0 : E 2) R) (hpos : (G q.1 q.2).PosDef) (hneg : curvLocal (G q.1) q.2 < 0) :
    q ∈ reg R G :=
  ⟨hq, hpos.diag_pos, hpos.det_pos, mul_neg_of_neg_of_pos hneg hpos.det_pos⟩

end SurfaceEmbedding.CodazziSystem
