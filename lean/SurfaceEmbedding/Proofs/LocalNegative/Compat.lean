-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CodazziSystem
public import SurfaceEmbedding.Proofs.LocalNegative.ParamSmooth

@[expose] public section

/-!
# The Gauss and Codazzi equations as compatibility conditions

The moving frame `(∂₀f, ∂₁f, ν)` of a surface in `ℝ³` with first form `b` and second form `(L, P; P, N)`
satisfies a linear system with coefficient matrices `C₀`, `C₁`. The matrix `B = diag(b, 1)` satisfies
`∂ᵢB = Cᵢ B + B Cᵢᵀ`. Hence the curvature `R = ∂₀C₁ - ∂₁C₀ + C₁C₀ - C₀C₁` satisfies `RB + BRᵀ = 0`, and it
vanishes as soon as three of its entries do. These are the Gauss equation and the two Codazzi equations.
-/

namespace SurfaceEmbedding.LocalNegative

open Set Topology Matrix
open scoped ContDiff

section MatrixCalculus

variable {m : ℕ} {W : Set (E 2)} {x : E 2} {M K : E 2 → Matrix (Fin m) (Fin m) ℝ}

/-- The partial derivative of a matrix function, entry by entry. -/
noncomputable def pdM (i : Fin 2) (M : E 2 → Matrix (Fin m) (Fin m) ℝ) (x : E 2) :
    Matrix (Fin m) (Fin m) ℝ := .of fun k l => pd i (fun y => M y k l) x

/-- Smooth entries. -/
def SmoothM (M : E 2 → Matrix (Fin m) (Fin m) ℝ) (W : Set (E 2)) : Prop :=
  ∀ k l, ContDiffOn ℝ ∞ (fun y => M y k l) W

lemma SmoothM.differentiableAt (hW : IsOpen W) (hM : SmoothM M W) (hx : x ∈ W) (k l : Fin m) :
    DifferentiableAt ℝ (fun y => M y k l) x := Residual.differentiableAt_of hW (hM k l) hx

lemma pdM_mul (hW : IsOpen W) (hM : SmoothM M W) (hK : SmoothM K W) (hx : x ∈ W) (i : Fin 2) :
    pdM i (fun y => M y * K y) x = pdM i M x * K x + M x * pdM i K x := by
  ext k l
  simp only [pdM, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [Residual.pd_sum_mul (fun a => hM.differentiableAt hW hx k a)
    (fun a => hK.differentiableAt hW hx a l), Finset.sum_add_distrib]

lemma SmoothM.mul (hM : SmoothM M W) (hK : SmoothM K W) : SmoothM (fun y => M y * K y) W := by
  intro k l
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun a _ => (hM k a).mul (hK a l)

lemma SmoothM.transpose (hM : SmoothM M W) : SmoothM (fun y => (M y)ᵀ) W := fun k l => hM l k

lemma pdM_transpose (i : Fin 2) : pdM i (fun y => (M y)ᵀ) x = (pdM i M x)ᵀ := rfl

lemma pdM_add (hW : IsOpen W) (hM : SmoothM M W) (hK : SmoothM K W) (hx : x ∈ W) (i : Fin 2) :
    pdM i (fun y => M y + K y) x = pdM i M x + pdM i K x := by
  ext k l
  exact Residual.pd_add (hM.differentiableAt hW hx k l) (hK.differentiableAt hW hx k l) i

lemma pdM_congr (hW : IsOpen W) (hx : x ∈ W) (h : ∀ y ∈ W, M y = K y) (i : Fin 2) :
    pdM i M x = pdM i K x := by
  ext k l
  exact Residual.pd_congr hW hx (fun y hy => by rw [h y hy]) i

lemma pdM_comm (hW : IsOpen W) (hM : SmoothM M W) (hx : x ∈ W) :
    pdM 0 (pdM 1 M) x = pdM 1 (pdM 0 M) x := by
  ext k l
  exact Residual.pd_comm hW (hM k l) hx 0 1

/-- The curvature of the coefficient matrices. -/
noncomputable def curvM (C : Fin 2 → E 2 → Matrix (Fin m) (Fin m) ℝ) (x : E 2) :
    Matrix (Fin m) (Fin m) ℝ :=
  pdM 0 (C 1) x - pdM 1 (C 0) x + C 1 x * C 0 x - C 0 x * C 1 x

/-- The curvature of a system that preserves the matrix `B` is skew with respect to `B`. -/
lemma curvM_skew {C : Fin 2 → E 2 → Matrix (Fin m) (Fin m) ℝ} {B : E 2 → Matrix (Fin m) (Fin m) ℝ}
    (hW : IsOpen W) (hC : ∀ i, SmoothM (C i) W) (hB : SmoothM B W)
    (hCB : ∀ y ∈ W, ∀ i, pdM i B y = C i y * B y + B y * (C i y)ᵀ) (hx : x ∈ W) :
    curvM C x * B x + B x * (curvM C x)ᵀ = 0 := by
  have h1 : ∀ i j, pdM j (pdM i B) x = (pdM j (C i) x * B x + C i x * (C j x * B x + B x * (C j x)ᵀ)) +
      ((C j x * B x + B x * (C j x)ᵀ) * (C i x)ᵀ + B x * (pdM j (C i) x)ᵀ) := by
    intro i j
    rw [pdM_congr hW hx (fun y hy => hCB y hy i) j,
      pdM_add hW ((hC i).mul hB) (hB.mul (hC i).transpose) hx, pdM_mul hW (hC i) hB hx,
      pdM_mul hW hB (hC i).transpose hx, pdM_transpose, hCB x hx]
  have h2 := pdM_comm hW hB hx
  rw [h1, h1, ← sub_eq_zero] at h2
  rw [← h2]
  simp only [curvM, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul]
  noncomm_ring

end MatrixCalculus

section Forms

variable {b : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {L P N : E 2 → ℝ} {W : Set (E 2)} {x : E 2}

/-- The matrix of the second form. -/
def secM (L P N : E 2 → ℝ) (x : E 2) : Matrix (Fin 2) (Fin 2) ℝ := !![L x, P x; P x, N x]

/-- The shape operator, with the second index raised. -/
noncomputable def shapeM (b : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (L P N : E 2 → ℝ) (x : E 2) :
    Matrix (Fin 2) (Fin 2) ℝ := secM L P N x * (b x)⁻¹

/-- The coefficients of the frame equations in the direction `i`. -/
noncomputable def coefM (b : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (L P N : E 2 → ℝ) (i : Fin 2) (x : E 2) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![christoffel b 0 i 0 x, christoffel b 1 i 0 x, secM L P N x i 0;
     christoffel b 0 i 1 x, christoffel b 1 i 1 x, secM L P N x i 1;
     -shapeM b L P N x i 0, -shapeM b L P N x i 1, 0]

/-- The matrix `diag(b, 1)`. -/
def gramM (b : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (x : E 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![b x 0 0, b x 0 1, 0; b x 1 0, b x 1 1, 0; 0, 0, 1]

lemma smoothM_gramM (hb : ∀ i j, ContDiffOn ℝ ∞ (fun x => b x i j) W) : SmoothM (gramM b) W := by
  intro k l
  fin_cases k <;> fin_cases l <;> first
    | exact hb _ _
    | exact contDiffOn_const

lemma shapeM_mul (hdet : (b x).det ≠ 0) (i j : Fin 2) :
    shapeM b L P N x i 0 * b x 0 j + shapeM b L P N x i 1 * b x 1 j = secM L P N x i j := by
  have h : shapeM b L P N x * b x = secM L P N x := by
    rw [shapeM, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.mul_one]
  have h1 := congrFun (congrFun h i) j
  rwa [Matrix.mul_apply, Fin.sum_univ_two] at h1

lemma christoffel_mul (hdet : (b x).det ≠ 0) (hs : ∀ i j, b x i j = b x j i) (k i j : Fin 2) :
    christoffel b 0 i j x * b x 0 k + christoffel b 1 i j x * b x 1 k =
      Residual.lowered b k i j x := by
  have h := Residual.sum_christoffel_mul (isUnit_iff_ne_zero.2 hdet) hs k i j
  rwa [Fin.sum_univ_two] at h

lemma pd_metric (hW : IsOpen W) (hs : ∀ y ∈ W, ∀ i j, b y i j = b y j i) (hx : x ∈ W)
    (i j k : Fin 2) : pd i (fun y => b y j k) x =
      Residual.lowered b k i j x + Residual.lowered b j i k x := by
  have hsym : ∀ c i j, pd c (fun y => b y i j) x = pd c (fun y => b y j i) x :=
    fun c i j => Residual.pd_congr hW hx (fun y hy => hs y hy i j) c
  rw [Residual.lowered, Residual.lowered, hsym i k j]
  ring

/-- The frame equations preserve the matrix `diag(b, 1)`. -/
lemma pdM_gramM (hW : IsOpen W) (hdet : ∀ y ∈ W, (b y).det ≠ 0)
    (hs : ∀ y ∈ W, ∀ i j, b y i j = b y j i) (hx : x ∈ W) (i : Fin 2) :
    pdM i (gramM b) x =
      coefM b L P N i x * gramM b x + gramM b x * (coefM b L P N i x)ᵀ := by
  have h1 := christoffel_mul (hdet x hx) (hs x hx)
  have h2 := pd_metric hW hs hx i
  have h3 := shapeM_mul (L := L) (P := P) (N := N) (hdet x hx) i
  have h4 := hs x hx 0 1
  have hc : ∀ c : ℝ, pd i (fun _ : E 2 => c) x = 0 := fun c => by simp [pd]
  have h00 := h1 0 i 0
  have h01 := h1 0 i 1
  have h10 := h1 1 i 0
  have h11 := h1 1 i 1
  have g0 := h3 0
  have g1 := h3 1
  ext k l
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases k <;> fin_cases l
  · change pd i (fun y => b y 0 0) x = _
    rw [h2]
    simp [coefM, gramM]
    linear_combination -2 * h00 - christoffel b 1 i 0 x * h4
  · change pd i (fun y => b y 0 1) x = _
    rw [h2]
    simp [coefM, gramM]
    linear_combination -h10 - h01 - christoffel b 1 i 1 x * h4
  · change pd i (fun _ => (0 : ℝ)) x = _
    rw [hc]
    simp [coefM, gramM]
    linear_combination g0 + shapeM b L P N x i 1 * h4
  · change pd i (fun y => b y 1 0) x = _
    rw [h2]
    simp [coefM, gramM]
    linear_combination -h10 - h01 + christoffel b 0 i 0 x * h4
  · change pd i (fun y => b y 1 1) x = _
    rw [h2]
    simp [coefM, gramM]
    linear_combination -2 * h11 + christoffel b 0 i 1 x * h4
  · change pd i (fun _ => (0 : ℝ)) x = _
    rw [hc]
    simp [coefM, gramM]
    linear_combination g1 - shapeM b L P N x i 0 * h4
  · change pd i (fun _ => (0 : ℝ)) x = _
    rw [hc]
    simp [coefM, gramM]
    linear_combination g0
  · change pd i (fun _ => (0 : ℝ)) x = _
    rw [hc]
    simp [coefM, gramM]
    linear_combination g1
  · change pd i (fun _ => (1 : ℝ)) x = _
    rw [hc]
    simp [coefM, gramM]

lemma christoffel_symm (hW : IsOpen W) (hs : ∀ y ∈ W, ∀ i j, b y i j = b y j i) (hx : x ∈ W)
    (k i j : Fin 2) : christoffel b k i j x = christoffel b k j i x := by
  have h : ∀ c, pd c (fun y => b y i j) x = pd c (fun y => b y j i) x :=
    fun c => Residual.pd_congr hW hx (fun y hy => hs y hy i j) c
  rw [christoffel, christoffel]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h l]
  ring

/-- The Gauss equation is the vanishing of one entry of the curvature. -/
lemma curvM_gauss (hdet : (b x).det ≠ 0)
    (hK : L x * N x - P x ^ 2 = curvLocal b x * (b x).det) :
    (curvM (coefM b L P N) x * gramM b x) 1 0 = 0 := by
  have g0 := shapeM_mul (L := L) (P := P) (N := N) hdet 0 0
  have g1 := shapeM_mul (L := L) (P := P) (N := N) hdet 1 0
  have hs00 : secM L P N x 0 0 = L x := rfl
  have hs01 : secM L P N x 0 1 = P x := rfl
  have hs10 : secM L P N x 1 0 = P x := rfl
  have hs11 : secM L P N x 1 1 = N x := rfl
  rw [curvLocal, div_mul_cancel₀ _ hdet] at hK
  simp only [Fin.sum_univ_two] at hK
  have e0 : pdM 0 (coefM b L P N 1) x 1 0 = pd 0 (christoffel b 0 1 1) x := rfl
  have e1 : pdM 0 (coefM b L P N 1) x 1 1 = pd 0 (christoffel b 1 1 1) x := rfl
  have e2 : pdM 1 (coefM b L P N 0) x 1 0 = pd 1 (christoffel b 0 0 1) x := rfl
  have e3 : pdM 1 (coefM b L P N 0) x 1 1 = pd 1 (christoffel b 1 0 1) x := rfl
  simp only [curvM, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Fin.sum_univ_three, e0, e1,
    e2, e3]
  simp [coefM, gramM]
  rw [hs00] at g0
  rw [hs10] at g1
  rw [hs01, hs11]
  linear_combination -hK - N x * g0 + P x * g1

/-- The Codazzi equations are the vanishing of two entries of the curvature. -/
lemma curvM_codazzi (hW : IsOpen W) (hs : ∀ y ∈ W, ∀ i j, b y i j = b y j i) (hx : x ∈ W)
    (hcod : CodazziAt b L P N x) :
    curvM (coefM b L P N) x 0 2 = 0 ∧ curvM (coefM b L P N) x 1 2 = 0 := by
  have hs00 : secM L P N x 0 0 = L x := rfl
  have hs01 : secM L P N x 0 1 = P x := rfl
  have hs10 : secM L P N x 1 0 = P x := rfl
  have hs11 : secM L P N x 1 1 = N x := rfl
  have e0 : pdM 0 (coefM b L P N 1) x 0 2 = pd 0 P x := rfl
  have e1 : pdM 0 (coefM b L P N 1) x 1 2 = pd 0 N x := rfl
  have e2 : pdM 1 (coefM b L P N 0) x 0 2 = pd 1 L x := rfl
  have e3 : pdM 1 (coefM b L P N 0) x 1 2 = pd 1 P x := rfl
  have h0 := christoffel_symm hW hs hx 0 1 0
  have h1 := christoffel_symm hW hs hx 1 1 0
  obtain ⟨c0, c1⟩ := hcod
  constructor
  · simp only [curvM, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Fin.sum_univ_three, e0, e2]
    simp [coefM, hs00, hs01, hs10, hs11, h0, h1]
    linear_combination -c0
  · simp only [curvM, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Fin.sum_univ_three, e1, e3]
    simp [coefM, hs00, hs01, hs10, hs11]
    linear_combination -c1

lemma det_gramM : (gramM b x).det = (b x).det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp [gramM]

/-- The frame equations are compatible when the Gauss and the Codazzi equations hold. -/
theorem curvM_eq_zero (hW : IsOpen W) (hC : ∀ i, SmoothM (coefM b L P N i) W)
    (hb : ∀ i j, ContDiffOn ℝ ∞ (fun x => b x i j) W) (hdet : ∀ y ∈ W, (b y).det ≠ 0)
    (hs : ∀ y ∈ W, ∀ i j, b y i j = b y j i) (hx : x ∈ W)
    (hK : L x * N x - P x ^ 2 = curvLocal b x * (b x).det) (hcod : CodazziAt b L P N x) :
    curvM (coefM b L P N) x = 0 := by
  have h1 := curvM_skew hW hC (smoothM_gramM hb) (fun y hy i => pdM_gramM hW hdet hs hy i) hx
  have h2 := curvM_gauss (hdet x hx) hK
  obtain ⟨h3, h4⟩ := curvM_codazzi hW hs hx hcod
  set R := curvM (coefM b L P N) x
  have hsym : (gramM b x)ᵀ = gramM b x := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [gramM, hs x hx 0 1]
  have h5 : ∀ k l, (R * gramM b x) k l = -(R * gramM b x) l k := by
    intro k l
    have h6 := congrFun (congrFun h1 k) l
    have h7 : gramM b x * Rᵀ = (R * gramM b x)ᵀ := by rw [Matrix.transpose_mul, hsym]
    rw [h7] at h6
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h6
    linarith
  have h6 : (R * gramM b x) 0 2 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three, h3]
    simp [gramM]
  have h7 : (R * gramM b x) 1 2 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three, h4]
    simp [gramM]
  have h8 : R * gramM b x = 0 := by
    ext k l
    have d0 := h5 0 0
    have d1 := h5 1 1
    have d2 := h5 2 2
    have d3 := h5 0 1
    have d4 := h5 2 0
    have d5 := h5 2 1
    rw [Matrix.zero_apply]
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have h9 : IsUnit (gramM b x).det := by
    rw [det_gramM]
    exact isUnit_iff_ne_zero.2 (hdet x hx)
  calc R = R * gramM b x * (gramM b x)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h9, Matrix.mul_one]
    _ = 0 := by rw [h8, Matrix.zero_mul]

end Forms

end SurfaceEmbedding.LocalNegative
