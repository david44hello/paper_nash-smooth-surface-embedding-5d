-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Steps

@[expose] public section

/-!
# The curvature of the residual metric (Lemma 4.3)

The curvature times the determinant is written with the lowered Christoffel symbols
`Lₖᵢⱼ = ½ (∂ᵢGⱼₖ + ∂ⱼGᵢₖ - ∂ₖGᵢⱼ)`:
`K det G = ∂₀L₀₁₁ - ∂₁L₀₀₁ - ⟨G⁻¹L₁₁, L₀₀⟩ + ⟨G⁻¹L₀₁, L₀₁⟩`.
This is used for `G` and for `H = G - JᵀJ`. The symbols of `H` are `Lₖᵢⱼ - ⟨uᵢⱼ, uₖ⟩`, the third derivatives
of `u` cancel, and the quadratic terms are compared by linear algebra.
-/

namespace SurfaceEmbedding

open Set Topology Manifold
open scoped Manifold ContDiff

namespace Residual

section Algebra

open Matrix

variable {k : ℕ} {G : Matrix (Fin 2) (Fin 2) ℝ} {J : Matrix (Fin k) (Fin 2) ℝ}

/-- The Woodbury identity for the residual matrix. -/
theorem one_sub_mul_one_add (hG : IsUnit G.det) (hH : IsUnit (G - Jᵀ * J).det) :
    (1 - J * G⁻¹ * Jᵀ) * (1 + J * (G - Jᵀ * J)⁻¹ * Jᵀ) = 1 := by
  set H := G - Jᵀ * J with hHdef
  have hJ : Jᵀ * J = G - H := by rw [hHdef]; abel
  have key : J * G⁻¹ * Jᵀ * (J * H⁻¹ * Jᵀ) = J * H⁻¹ * Jᵀ - J * G⁻¹ * Jᵀ := by
    calc J * G⁻¹ * Jᵀ * (J * H⁻¹ * Jᵀ) = J * (G⁻¹ * (Jᵀ * J) * H⁻¹) * Jᵀ := by
          simp only [Matrix.mul_assoc]
      _ = J * (H⁻¹ - G⁻¹) * Jᵀ := by
          rw [hJ, Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hG, Matrix.one_mul,
            Matrix.mul_assoc G⁻¹, mul_nonsing_inv _ hH, Matrix.mul_one]
      _ = J * H⁻¹ * Jᵀ - J * G⁻¹ * Jᵀ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, key]
  abel

theorem isUnit_det_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'

/-- The matrix `(1 - J G⁻¹ Jᵀ)⁻¹` is positive definite. -/
theorem posDef_inv_one_sub (hG : G.PosDef) (hH : (G - Jᵀ * J).PosDef) :
    (1 - J * G⁻¹ * Jᵀ)⁻¹.PosDef := by
  rw [Matrix.inv_eq_right_inv
    (one_sub_mul_one_add (isUnit_det_of_posDef hG) (isUnit_det_of_posDef hH))]
  have h := hH.inv.posSemidef.mul_mul_conjTranspose_same J
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact PosDef.one.add_posSemidef h

theorem transpose_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) : Aᵀ = A := by
  have h := hA.isHermitian.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at h

theorem dotProduct_mulVec_swap {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (v w : Fin m → ℝ) : (A *ᵥ v) ⬝ᵥ w = (A *ᵥ w) ⬝ᵥ v := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_of_posDef hA]

theorem dotProduct_transpose_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ)
    (a : Fin m → ℝ) : v ⬝ᵥ (Aᵀ *ᵥ a) = (A *ᵥ v) ⬝ᵥ a := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- The comparison of the quadratic terms. -/
theorem quadratic_terms (hG : G.PosDef) (hH : (G - Jᵀ * J).PosDef)
    (L N : Fin 2 → ℝ) (a b : Fin k → ℝ) :
    ((G - Jᵀ * J)⁻¹ *ᵥ (N - Jᵀ *ᵥ b)) ⬝ᵥ (L - Jᵀ *ᵥ a) + b ⬝ᵥ a =
      (G⁻¹ *ᵥ N) ⬝ᵥ L +
        ((1 - J * G⁻¹ * Jᵀ)⁻¹ *ᵥ (b - J *ᵥ (G⁻¹ *ᵥ N))) ⬝ᵥ (a - J *ᵥ (G⁻¹ *ᵥ L)) := by
  have hGu := isUnit_det_of_posDef hG
  have hHu := isUnit_det_of_posDef hH
  set z := (G - Jᵀ * J)⁻¹ *ᵥ (N - Jᵀ *ᵥ b) with hz
  have h1 : Jᵀ *ᵥ (J *ᵥ z) = G *ᵥ z - (N - Jᵀ *ᵥ b) := by
    have h : (G - Jᵀ * J) *ᵥ z = N - Jᵀ *ᵥ b := by
      rw [hz, mulVec_mulVec, mul_nonsing_inv _ hHu, one_mulVec]
    rw [← h, sub_mulVec, mulVec_mulVec, sub_sub_cancel]
  have h2 : G⁻¹ *ᵥ (Jᵀ *ᵥ (b - J *ᵥ z)) = G⁻¹ *ᵥ N - z := by
    have h : G⁻¹ *ᵥ (G *ᵥ z) = z := by rw [mulVec_mulVec, nonsing_inv_mul _ hGu, one_mulVec]
    rw [mulVec_sub, h1, show Jᵀ *ᵥ b - (G *ᵥ z - (N - Jᵀ *ᵥ b)) = N - G *ᵥ z by abel, mulVec_sub, h]
  have h3 : (1 - J * G⁻¹ * Jᵀ)⁻¹ *ᵥ (b - J *ᵥ (G⁻¹ *ᵥ N)) = b - J *ᵥ z := by
    have h : (1 - J * G⁻¹ * Jᵀ) *ᵥ (b - J *ᵥ z) = b - J *ᵥ (G⁻¹ *ᵥ N) := by
      rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h2, mulVec_sub]
      abel
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ (IsUnit.of_mul_eq_one _ (by
      rw [← det_mul, one_sub_mul_one_add hGu hHu, det_one])), one_mulVec]
  have h4 : (b - J *ᵥ z) ⬝ᵥ (J *ᵥ (G⁻¹ *ᵥ L)) = (G⁻¹ *ᵥ N - z) ⬝ᵥ L := by
    rw [← h2, dotProduct_mulVec_swap hG.inv, dotProduct_transpose_mulVec, dotProduct_comm]
  rw [h3, dotProduct_sub (b - J *ᵥ z), h4, dotProduct_sub, dotProduct_transpose_mulVec,
    sub_dotProduct, sub_dotProduct]
  ring

end Algebra

section Calculus

variable {W : Set (E 2)} {x : E 2} {φ ψ : E 2 → ℝ}

theorem contDiffOn_pd (hW : IsOpen W) (hφ : ContDiffOn ℝ ∞ φ W) (i : Fin 2) :
    ContDiffOn ℝ ∞ (pd i φ) W :=
  (hφ.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const

theorem differentiableAt_of (hW : IsOpen W) (hφ : ContDiffOn ℝ ∞ φ W) (hx : x ∈ W) :
    DifferentiableAt ℝ φ x :=
  (hφ.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)

theorem pd_congr (hW : IsOpen W) (hx : x ∈ W) (h : ∀ y ∈ W, φ y = ψ y) (i : Fin 2) :
    pd i φ x = pd i ψ x := by
  have h' : φ =ᶠ[𝓝 x] ψ := Filter.eventually_of_mem (hW.mem_nhds hx) h
  rw [pd, pd, h'.fderiv_eq]

theorem pd_add (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (i : Fin 2) :
    pd i (fun y => φ y + ψ y) x = pd i φ x + pd i ψ x := by
  rw [pd, fderiv_fun_add hφ hψ]; rfl

theorem pd_sub (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (i : Fin 2) :
    pd i (fun y => φ y - ψ y) x = pd i φ x - pd i ψ x := by
  rw [pd, fderiv_fun_sub hφ hψ]; rfl

theorem pd_mul (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (i : Fin 2) :
    pd i (fun y => φ y * ψ y) x = pd i φ x * ψ x + φ x * pd i ψ x := by
  rw [pd, fderiv_fun_mul hφ hψ]
  simp only [pd, add_apply, smul_apply, smul_eq_mul]
  ring

theorem pd_sum {ι : Type*} {s : Finset ι} {f : ι → E 2 → ℝ}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (i : Fin 2) :
    pd i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, pd i (f a) x := by
  rw [pd, fderiv_fun_sum hf, sum_apply]; rfl

theorem differentiableAt_sum_mul {ι : Type*} [Fintype ι] {f g : ι → E 2 → ℝ}
    (hf : ∀ a, DifferentiableAt ℝ (f a) x) (hg : ∀ a, DifferentiableAt ℝ (g a) x) :
    DifferentiableAt ℝ (fun y => ∑ a, f a y * g a y) x :=
  DifferentiableAt.fun_sum fun a _ => (hf a).fun_mul (hg a)

theorem pd_sum_mul {ι : Type*} [Fintype ι] {f g : ι → E 2 → ℝ}
    (hf : ∀ a, DifferentiableAt ℝ (f a) x) (hg : ∀ a, DifferentiableAt ℝ (g a) x) (i : Fin 2) :
    pd i (fun y => ∑ a, f a y * g a y) x = ∑ a, (pd i (f a) x * g a x + f a x * pd i (g a) x) :=
  (pd_sum (f := fun a y => f a y * g a y) (fun a _ => (hf a).fun_mul (hg a)) i).trans
    (Finset.sum_congr rfl fun a _ => pd_mul (hf a) (hg a) i)

theorem pd_comm (hW : IsOpen W) (hφ : ContDiffOn ℝ ∞ φ W) (hx : x ∈ W) (i j : Fin 2) :
    pd i (pd j φ) x = pd j (pd i φ) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.fderiv_of_isOpen (m := ∞) hW (by simp)).contDiffAt (hW.mem_nhds hx)).differentiableAt
      (by simp)
  have key : ∀ a b : Fin 2, pd a (pd b φ) x = fderiv ℝ (fderiv ℝ φ) x (e a) (e b) := by
    intro a b
    have h : pd b φ = fun y => fderiv ℝ φ y (e b) := rfl
    rw [pd, h, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have hs : IsSymmSndFDerivAt ℝ φ x :=
    (hφ.contDiffAt (hW.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  rw [key, key, hs.eq]

theorem pdv_apply {n : ℕ} {f : E 2 → E n} (hf : DifferentiableAt ℝ f x) (i : Fin 2)
    (α : Fin n) : pdv i f x α = pd i (fun y => f y α) x := by
  have h := ((EuclideanSpace.proj α : E n →L[ℝ] ℝ).hasFDerivAt
    (x := f x)).comp x hf.hasFDerivAt
  have h' : fderiv ℝ (fun y => f y α) x =
      (EuclideanSpace.proj α : E n →L[ℝ] ℝ).comp (fderiv ℝ f x) := h.fderiv
  rw [pd, h']; rfl

end Calculus

section Lowered

open Matrix

variable {W : Set (E 2)} {x : E 2} {G : E 2 → Matrix (Fin 2) (Fin 2) ℝ}

/-- The lowered Christoffel symbols `Lₖᵢⱼ`. -/
noncomputable def lowered (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (k i j : Fin 2) (x : E 2) : ℝ :=
  (1 / 2) * (pd i (fun y => G y j k) x + pd j (fun y => G y i k) x - pd k (fun y => G y i j) x)

theorem christoffel_eq (k i j : Fin 2) (x : E 2) :
    christoffel G k i j x = ((G x)⁻¹ *ᵥ fun l => lowered G l i j x) k := by
  simp only [christoffel, lowered, mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem sum_christoffel_mul (hdet : IsUnit (G x).det) (hs : ∀ i j, G x i j = G x j i)
    (k i j : Fin 2) : ∑ l, christoffel G l i j x * G x l k = lowered G k i j x := by
  have h : G x *ᵥ ((G x)⁻¹ *ᵥ fun l => lowered G l i j x) = fun l => lowered G l i j x := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have h' := congrFun h k
  rw [mulVec, dotProduct] at h'
  rw [← h']
  exact Finset.sum_congr rfl fun l _ => by rw [christoffel_eq, hs l k, mul_comm]

theorem lowered_congr {G' : E 2 → Matrix (Fin 2) (Fin 2) ℝ} (hW : IsOpen W) (hx : x ∈ W)
    (h : ∀ y ∈ W, G y = G' y) (k i j : Fin 2) : lowered G k i j x = lowered G' k i j x := by
  have h' : ∀ c i j, pd c (fun y => G y i j) x = pd c (fun y => G' y i j) x :=
    fun c i j => pd_congr hW hx (fun y hy => by rw [h y hy]) c
  rw [lowered, lowered, h', h', h']

theorem christoffel_congr {G' : E 2 → Matrix (Fin 2) (Fin 2) ℝ} (hW : IsOpen W) (hx : x ∈ W)
    (h : ∀ y ∈ W, G y = G' y) (k i j : Fin 2) :
    christoffel G k i j x = christoffel G' k i j x := by
  rw [christoffel_eq, christoffel_eq, h x hx, funext fun l => lowered_congr hW hx h l i j]

theorem curvLocal_congr {G' : E 2 → Matrix (Fin 2) (Fin 2) ℝ} (hW : IsOpen W) (hx : x ∈ W)
    (h : ∀ y ∈ W, G y = G' y) : curvLocal G x = curvLocal G' x := by
  have h1 := christoffel_congr hW hx h
  have h2 : ∀ c k i j, pd c (christoffel G k i j) x = pd c (christoffel G' k i j) x :=
    fun c k i j => pd_congr hW hx (fun y hy => christoffel_congr hW hy h k i j) c
  simp only [curvLocal, h1, h2, h x hx]

theorem contDiffOn_lowered (hW : IsOpen W) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) W)
    (k i j : Fin 2) : ContDiffOn ℝ ∞ (lowered G k i j) W :=
  contDiffOn_const.mul (((contDiffOn_pd hW (hG j k) i).add (contDiffOn_pd hW (hG i k) j)).sub
    (contDiffOn_pd hW (hG i j) k))

theorem contDiffOn_inv (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) W)
    (hdet : ∀ y ∈ W, (G y).det ≠ 0) (k l : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => (G y)⁻¹ k l) W := by
  have hd : ContDiffOn ℝ ∞ (fun y => (G y).det) W := by
    simp only [det_fin_two]
    exact ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))
  have ha : ContDiffOn ℝ ∞ (fun y => (G y).adjugate k l) W := by
    simp only [adjugate_fin_two]
    fin_cases k <;> fin_cases l
    · exact hG 1 1
    · exact (hG 0 1).neg
    · exact (hG 1 0).neg
    · exact hG 0 0
  refine ((hd.inv hdet).mul ha).congr fun y _ => ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rfl

theorem contDiffOn_christoffel (hW : IsOpen W)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) W) (hdet : ∀ y ∈ W, (G y).det ≠ 0)
    (k i j : Fin 2) : ContDiffOn ℝ ∞ (christoffel G k i j) W := by
  have h : christoffel G k i j = fun y => ∑ l, (G y)⁻¹ k l * lowered G l i j y := by
    funext y; rw [christoffel_eq]; rfl
  rw [h]
  exact ContDiffOn.sum fun l _ => (contDiffOn_inv hG hdet k l).mul (contDiffOn_lowered hW hG l i j)

/-- The derivative of the lowered symbols in terms of the derivative of the symbols. -/
theorem pd_lowered (hW : IsOpen W) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) W)
    (hdet : ∀ y ∈ W, (G y).det ≠ 0) (hs : ∀ y ∈ W, ∀ i j, G y i j = G y j i) (hx : x ∈ W)
    (c k i j : Fin 2) : pd c (lowered G k i j) x =
      ∑ l, (pd c (christoffel G l i j) x * G x l k +
        christoffel G l i j x * pd c (fun y => G y l k) x) := by
  have hc := fun l => differentiableAt_of hW (contDiffOn_christoffel hW hG hdet l i j) hx
  have hg := fun l => differentiableAt_of hW (hG l k) hx
  exact (pd_congr hW hx (fun y hy =>
    sum_christoffel_mul (isUnit_iff_ne_zero.mpr (hdet y hy)) (hs y hy) k i j) c).symm.trans
      (pd_sum_mul hc hg c)

/-- The curvature in terms of the lowered symbols. -/
theorem curvLocal_mul_det (hW : IsOpen W) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) W)
    (hdet : ∀ y ∈ W, (G y).det ≠ 0) (hs : ∀ y ∈ W, ∀ i j, G y i j = G y j i) (hx : x ∈ W) :
    curvLocal G x * (G x).det = pd 0 (lowered G 0 1 1) x - pd 1 (lowered G 0 0 1) x -
      ((G x)⁻¹ *ᵥ fun l => lowered G l 1 1 x) ⬝ᵥ (fun l => lowered G l 0 0 x) +
      ((G x)⁻¹ *ᵥ fun l => lowered G l 0 1 x) ⬝ᵥ (fun l => lowered G l 0 1 x) := by
  have hu := isUnit_iff_ne_zero.mpr (hdet x hx)
  have h1 := pd_lowered hW hG hdet hs hx 0 0 1 1
  have h2 := pd_lowered hW hG hdet hs hx 1 0 0 1
  have h3 := fun m => sum_christoffel_mul hu (hs x hx) 0 0 m
  have h4 := fun m => sum_christoffel_mul hu (hs x hx) 0 1 m
  have hsym : ∀ c i j, pd c (fun y => G y i j) x = pd c (fun y => G y j i) x :=
    fun c i j => pd_congr hW hx (fun y hy => hs y hy i j) c
  have h5 : ∀ m, pd 0 (fun y => G y m 0) x = lowered G 0 0 m x + lowered G m 0 0 x := by
    intro m; rw [lowered, lowered, hsym 0 0 m]; ring
  have h6 : ∀ m, pd 1 (fun y => G y m 0) x = lowered G 0 1 m x + lowered G m 0 1 x := by
    intro m; rw [lowered, lowered, hsym 1 0 m, hsym m 0 1]; ring
  rw [curvLocal, div_mul_cancel₀ _ (hdet x hx), h1, h2]
  simp only [dotProduct, ← christoffel_eq]
  have h30 := h3 0
  have h31 := h3 1
  have h40 := h4 0
  have h41 := h4 1
  simp only [Fin.sum_univ_two, h5, h6] at h30 h31 h40 h41 ⊢
  linear_combination christoffel G 0 1 1 x * h30 + christoffel G 1 1 1 x * h31 -
    christoffel G 0 0 1 x * h40 - christoffel G 1 0 1 x * h41

end Lowered

section Residual

open Matrix

variable {W : Set (E 2)} {x : E 2} {G : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {k : ℕ}
  {w : Fin k → E 2 → ℝ}

/-- The matrix `G - JᵀJ` for the functions `w`. -/
noncomputable def resid (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin k → E 2 → ℝ) (y : E 2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  .of fun i j => G y i j - ∑ α, pd i (w α) y * pd j (w α) y

theorem contDiffOn_resid (hW : IsOpen W) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) W)
    (hw : ∀ α, ContDiffOn ℝ ∞ (w α) W) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => resid G w y i j) W :=
  (hG i j).sub (ContDiffOn.sum fun α _ =>
    (contDiffOn_pd hW (hw α) i).mul (contDiffOn_pd hW (hw α) j))

theorem pd_resid (hW : IsOpen W) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) W)
    (hw : ∀ α, ContDiffOn ℝ ∞ (w α) W) (hx : x ∈ W) (c i j : Fin 2) :
    pd c (fun y => resid G w y i j) x = pd c (fun y => G y i j) x -
      ∑ α, (pd c (pd i (w α)) x * pd j (w α) x + pd i (w α) x * pd c (pd j (w α)) x) := by
  have hd := fun α i => differentiableAt_of hW (contDiffOn_pd hW (hw α) i) hx
  exact (pd_sub (differentiableAt_of hW (hG i j) hx)
    (differentiableAt_sum_mul (fun α => hd α i) fun α => hd α j) c).trans
      (congrArg _ (pd_sum_mul (fun α => hd α i) (fun α => hd α j) c))

theorem lowered_resid (hW : IsOpen W) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) W)
    (hw : ∀ α, ContDiffOn ℝ ∞ (w α) W) (hx : x ∈ W) (c i j : Fin 2) :
    lowered (resid G w) c i j x =
      lowered G c i j x - ∑ α, pd i (pd j (w α)) x * pd c (w α) x := by
  have h : ∑ α, pd i (pd j (w α)) x * pd c (w α) x = (1 / 2) *
      (∑ α, (pd i (pd j (w α)) x * pd c (w α) x + pd j (w α) x * pd i (pd c (w α)) x) +
       ∑ α, (pd j (pd i (w α)) x * pd c (w α) x + pd i (w α) x * pd j (pd c (w α)) x) -
       ∑ α, (pd c (pd i (w α)) x * pd j (w α) x + pd i (w α) x * pd c (pd j (w α)) x)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pd_comm hW (hw α) hx j i, pd_comm hW (hw α) hx c i, pd_comm hW (hw α) hx c j]
    ring
  rw [h, lowered, lowered, pd_resid hW hG hw hx, pd_resid hW hG hw hx, pd_resid hW hG hw hx]
  ring

theorem pd_lowered_resid (hW : IsOpen W) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) W)
    (hw : ∀ α, ContDiffOn ℝ ∞ (w α) W) (hx : x ∈ W) (b c i j : Fin 2) :
    pd b (lowered (resid G w) c i j) x = pd b (lowered G c i j) x -
      ∑ α, (pd b (pd i (pd j (w α))) x * pd c (w α) x +
        pd i (pd j (w α)) x * pd b (pd c (w α)) x) := by
  have hd := fun α => differentiableAt_of hW (contDiffOn_pd hW (hw α) c) hx
  have hd2 := fun α =>
    differentiableAt_of hW (contDiffOn_pd hW (contDiffOn_pd hW (hw α) j) i) hx
  exact ((pd_congr hW hx (fun y hy => lowered_resid hW hG hw hy c i j) b).trans
    (pd_sub (differentiableAt_of hW (contDiffOn_lowered hW hG c i j) hx)
      (differentiableAt_sum_mul hd2 hd) b)).trans (congrArg _ (pd_sum_mul hd2 hd b))

/-- The derivative terms of the curvature of `resid G w`. The third derivatives of `w` cancel. -/
theorem derivative_terms (hW : IsOpen W) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) W)
    (hw : ∀ α, ContDiffOn ℝ ∞ (w α) W) (hx : x ∈ W) :
    pd 0 (lowered (resid G w) 0 1 1) x - pd 1 (lowered (resid G w) 0 0 1) x =
      pd 0 (lowered G 0 1 1) x - pd 1 (lowered G 0 0 1) x -
        (fun α => pd 1 (pd 1 (w α)) x) ⬝ᵥ (fun α => pd 0 (pd 0 (w α)) x) +
        (fun α => pd 0 (pd 1 (w α)) x) ⬝ᵥ (fun α => pd 0 (pd 1 (w α)) x) := by
  have h : ∑ α, (pd 0 (pd 1 (pd 1 (w α))) x * pd 0 (w α) x +
        pd 1 (pd 1 (w α)) x * pd 0 (pd 0 (w α)) x) -
      ∑ α, (pd 1 (pd 0 (pd 1 (w α))) x * pd 0 (w α) x +
        pd 0 (pd 1 (w α)) x * pd 1 (pd 0 (w α)) x) =
      ∑ α, pd 1 (pd 1 (w α)) x * pd 0 (pd 0 (w α)) x -
        ∑ α, pd 0 (pd 1 (w α)) x * pd 0 (pd 1 (w α)) x := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pd_comm hW (contDiffOn_pd hW (hw α) 1) hx 1 0, pd_comm hW (hw α) hx 1 0]
    ring
  rw [pd_lowered_resid hW hG hw hx, pd_lowered_resid hW hG hw hx]
  simp only [dotProduct]
  linear_combination -h

/-- The Jacobian matrix of the functions `w`. -/
noncomputable def jac (w : Fin k → E 2 → ℝ) (y : E 2) : Matrix (Fin k) (Fin 2) ℝ :=
  .of fun α i => pd i (w α) y

theorem resid_eq (y : E 2) : resid G w y = G y - (jac w y)ᵀ * jac w y := by
  ext i j
  rfl

/-- The curvature of `resid G w`, for the second covariant derivatives `U` of `w`. -/
theorem curvLocal_resid (hW : IsOpen W) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) W)
    (hw : ∀ α, ContDiffOn ℝ ∞ (w α) W) (hGp : ∀ y ∈ W, (G y).PosDef)
    (hHp : ∀ y ∈ W, (resid G w y).PosDef) (hx : x ∈ W) (U : Fin 2 → Fin 2 → Fin k → ℝ)
    (hU : ∀ i j, U i j = (fun α => pd i (pd j (w α)) x) -
      jac w x *ᵥ ((G x)⁻¹ *ᵥ fun l => lowered G l i j x)) :
    curvLocal (resid G w) x * (resid G w x).det = curvLocal G x * (G x).det -
      ((1 - jac w x * (G x)⁻¹ * (jac w x)ᵀ)⁻¹ *ᵥ U 0 0) ⬝ᵥ U 1 1 +
      ((1 - jac w x * (G x)⁻¹ * (jac w x)ᵀ)⁻¹ *ᵥ U 0 1) ⬝ᵥ U 0 1 := by
  have hsymm : ∀ {A : Matrix (Fin 2) (Fin 2) ℝ}, A.PosDef → ∀ i j, A i j = A j i :=
    fun hA i j => congrFun (congrFun (transpose_of_posDef hA) j) i
  have hL : ∀ i j, (fun l => lowered (resid G w) l i j x) =
      (fun l => lowered G l i j x) - (jac w x)ᵀ *ᵥ fun α => pd i (pd j (w α)) x := by
    intro i j
    funext l
    rw [lowered_resid hW hG hw hx]
    exact congrArg _ (Finset.sum_congr rfl fun α _ => mul_comm _ _)
  have hHx : (G x - (jac w x)ᵀ * jac w x).PosDef := resid_eq (G := G) (w := w) x ▸ hHp x hx
  have hQ := posDef_inv_one_sub (hGp x hx) hHx
  rw [curvLocal_mul_det hW (contDiffOn_resid hW hG hw) (fun y hy => (hHp y hy).det_pos.ne')
    (fun y hy => hsymm (hHp y hy)) hx, derivative_terms hW hG hw hx,
    curvLocal_mul_det hW hG (fun y hy => (hGp y hy).det_pos.ne') (fun y hy => hsymm (hGp y hy)) hx,
    hL, hL, hL, resid_eq, dotProduct_mulVec_swap hQ (U 0 0), hU, hU, hU]
  linear_combination -quadratic_terms (hGp x hx) hHx (fun l => lowered G l 0 0 x)
      (fun l => lowered G l 1 1 x) (fun α => pd 0 (pd 0 (w α)) x) (fun α => pd 1 (pd 1 (w α)) x) +
    quadratic_terms (hGp x hx) hHx (fun l => lowered G l 0 1 x)
      (fun l => lowered G l 0 1 x) (fun α => pd 0 (pd 1 (w α)) x) (fun α => pd 0 (pd 1 (w α)) x)

end Residual

end Residual

open Residual in
/-- Lemma 4.3. -/
theorem lemma43 : Paper.Lemma43 := by
  intro k W G u hW hG hu hGp J H hHp x hx Q U
  have hw : ∀ α, ContDiffOn ℝ ∞ (fun y => u y α) W := fun α =>
    (EuclideanSpace.proj α : E k →L[ℝ] ℝ).contDiff.comp_contDiffOn hu
  have hud : ∀ y ∈ W, DifferentiableAt ℝ u y := fun y hy =>
    (hu.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
  have hdu : ∀ j, ContDiffOn ℝ ∞ (pdv j u) W := fun j =>
    (hu.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
  have hJ : ∀ y ∈ W, J y = jac (fun α y => u y α) y := by
    intro y hy
    ext α i
    exact pdv_apply (hud y hy) i α
  have hH : ∀ y ∈ W, H y = resid G (fun α y => u y α) y := by
    intro y hy
    rw [resid_eq, ← hJ y hy]
  have hU : ∀ i j, U i j = (fun α => pd i (pd j fun y => u y α) x) -
      (jac (fun α y => u y α) x).mulVec ((G x)⁻¹.mulVec fun l => lowered G l i j x) := by
    intro i j
    funext α
    have h1 : pdv i (pdv j u) x α = pd i (pd j fun y => u y α) x :=
      (pdv_apply (((hdu j).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)) i α).trans
        (pd_congr hW hx (fun y hy => pdv_apply (hud y hy) j α) i)
    have h2 : ∑ l, christoffel G l i j x * pdv l u x α =
        (jac (fun α y => u y α) x).mulVec ((G x)⁻¹.mulVec fun l => lowered G l i j x) α := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← christoffel_eq, pdv_apply (hud x hx) l α, mul_comm]
      rfl
    exact congrArg₂ (· - ·) h1 h2
  have hQ : Q = (1 - jac (fun α y => u y α) x * (G x)⁻¹ *
      (jac (fun α y => u y α) x).transpose)⁻¹ := by rw [← hJ x hx]
  refine ⟨posDef_inv_one_sub (hGp x hx) (hHp x hx), ?_⟩
  rw [curvLocal_congr hW hx hH, hH x hx, hQ]
  exact curvLocal_resid hW hG hw hGp (fun y hy => hH y hy ▸ hHp y hy) hx U hU

end SurfaceEmbedding
