-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Disks

@[expose] public section

/-!
# The Gauss formula for a local immersion of the plane
-/

namespace SurfaceEmbedding

open Set Topology Manifold
open scoped Manifold ContDiff

/-- The matrix of the metric induced by a map on `ℝ²`. -/
noncomputable def inducedMat {n : ℕ} (G : E 2 → E n) (x : E 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  .of fun i j => inner ℝ (pdv i G x) (pdv j G x)

/-- The normal part of the second derivative `∂ᵢ∂ⱼG`. -/
noncomputable def normalHess {n : ℕ} (G : E 2 → E n) (i j : Fin 2) (x : E 2) : E n :=
  (LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ.starProjection (fderiv ℝ (fderiv ℝ G) x (e i) (e j))

section Derivatives

variable {n : ℕ} {G : E 2 → E n} {x : E 2}

lemma contDiffAt_fderiv (h : ContDiffAt ℝ ∞ G x) : ContDiffAt ℝ ∞ (fderiv ℝ G) x :=
  h.fderiv_right (by simp)

lemma contDiffAt_pdv (h : ContDiffAt ℝ ∞ G x) (i : Fin 2) : ContDiffAt ℝ ∞ (pdv i G) x :=
  (contDiffAt_fderiv h).clm_apply contDiffAt_const

lemma differentiableAt_pdv (h : ContDiffAt ℝ ∞ G x) (i : Fin 2) :
    DifferentiableAt ℝ (pdv i G) x :=
  (contDiffAt_pdv h i).differentiableAt (by simp)

lemma pdv_pdv (h : ContDiffAt ℝ ∞ G x) (i j : Fin 2) :
    pdv i (pdv j G) x = fderiv ℝ (fderiv ℝ G) x (e i) (e j) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ G) x := (contDiffAt_fderiv h).differentiableAt (by simp)
  have h2 := fderiv_clm_apply h1 (differentiableAt_const (e j))
  change fderiv ℝ (fun y => fderiv ℝ G y (e j)) x (e i) = _
  rw [h2]
  simp

lemma pdv_comm (h : ContDiffAt ℝ ∞ G x) (i j : Fin 2) :
    pdv i (pdv j G) x = pdv j (pdv i G) x := by
  rw [pdv_pdv h, pdv_pdv h]
  exact h.isSymmSndFDerivAt (by simp) (e i) (e j)

lemma pdv_congr {G' : E 2 → E n} (h : G =ᶠ[𝓝 x] G') (i : Fin 2) : pdv i G x = pdv i G' x := by
  simp only [pdv, h.fderiv_eq]

lemma pd_congr {φ ψ : E 2 → ℝ} (h : φ =ᶠ[𝓝 x] ψ) (i : Fin 2) : pd i φ x = pd i ψ x := by
  simp only [pd, h.fderiv_eq]

lemma pd_inner {f k : E 2 → E n} (hf : DifferentiableAt ℝ f x) (hk : DifferentiableAt ℝ k x)
    (i : Fin 2) :
    pd i (fun y => inner ℝ (f y) (k y)) x =
      inner ℝ (f x) (pdv i k x) + inner ℝ (pdv i f x) (k x) :=
  fderiv_inner_apply ℝ hf hk (e i)

lemma pd_mul {f k : E 2 → ℝ} (hf : DifferentiableAt ℝ f x) (hk : DifferentiableAt ℝ k x)
    (i : Fin 2) :
    pd i (fun y => f y * k y) x = f x * pd i k x + pd i f x * k x := by
  simp only [pd]
  rw [fderiv_fun_mul hf hk]
  simp [mul_comm]

lemma pd_add {f k : E 2 → ℝ} (hf : DifferentiableAt ℝ f x) (hk : DifferentiableAt ℝ k x)
    (i : Fin 2) :
    pd i (fun y => f y + k y) x = pd i f x + pd i k x := by
  simp only [pd]
  rw [fderiv_fun_add hf hk]
  simp

lemma eq_e_add_e (v : E 2) : v = v 0 • e 0 + v 1 • e 1 := by
  ext i
  fin_cases i <;> simp [e]

lemma fderiv_eq_pdv (v : E 2) : fderiv ℝ G x v = v 0 • pdv 0 G x + v 1 • pdv 1 G x := by
  conv_lhs => rw [eq_e_add_e v]
  simp [pdv]

end Derivatives

section Induced

variable {n : ℕ} {G : E 2 → E n} {x : E 2}

lemma inducedMat_apply (i j : Fin 2) :
    inducedMat G x i j = inner ℝ (pdv i G x) (pdv j G x) := rfl

lemma linearIndependent_pdv (himm : Function.Injective (fderiv ℝ G x)) :
    LinearIndependent ℝ (fun i => pdv i G x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : fderiv ℝ G x (c 0 • e 0 + c 1 • e 1) = 0 := by
    simpa [Fin.sum_univ_two, pdv] using hc
  have h2 : c 0 • e 0 + c 1 • e 1 = (0 : E 2) := himm (by rw [h1, map_zero])
  intro i
  have h3 := congrArg (fun v : E 2 => v i) h2
  fin_cases i <;> simpa [e] using h3

lemma inducedMat_posDef (himm : Function.Injective (fderiv ℝ G x)) : (inducedMat G x).PosDef :=
  Matrix.posDef_gram_of_linearIndependent (linearIndependent_pdv himm)

lemma inducedMat_det_pos (himm : Function.Injective (fderiv ℝ G x)) : 0 < (inducedMat G x).det :=
  (inducedMat_posDef himm).det_pos

lemma pd_inducedMat (h : ContDiffAt ℝ ∞ G x) (k i j : Fin 2) :
    pd k (fun y => inducedMat G y i j) x =
      inner ℝ (pdv i G x) (pdv k (pdv j G) x) + inner ℝ (pdv k (pdv i G) x) (pdv j G x) :=
  pd_inner (differentiableAt_pdv h i) (differentiableAt_pdv h j) k

lemma contDiffAt_inducedMat (h : ContDiffAt ℝ ∞ G x) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun y => inducedMat G y i j) x :=
  (contDiffAt_pdv h i).inner ℝ (contDiffAt_pdv h j)

lemma contDiffAt_inducedMat_det (h : ContDiffAt ℝ ∞ G x) :
    ContDiffAt ℝ ∞ (fun y => (inducedMat G y).det) x := by
  simp only [Matrix.det_fin_two]
  exact ((contDiffAt_inducedMat h 0 0).mul (contDiffAt_inducedMat h 1 1)).sub
    ((contDiffAt_inducedMat h 0 1).mul (contDiffAt_inducedMat h 1 0))

lemma contDiffAt_inducedMat_inv (h : ContDiffAt ℝ ∞ G x)
    (himm : Function.Injective (fderiv ℝ G x)) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun y => (inducedMat G y)⁻¹ i j) x := by
  have hd := (contDiffAt_inducedMat_det h).inv (inducedMat_det_pos himm).ne'
  have hinv : ∀ y, (inducedMat G y)⁻¹ i j =
      ((inducedMat G y).det)⁻¹ * (inducedMat G y).adjugate i j := by
    intro y
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  simp only [hinv, Matrix.adjugate_fin_two]
  refine hd.mul ?_
  fin_cases i <;> fin_cases j
  · exact contDiffAt_inducedMat h 1 1
  · exact (contDiffAt_inducedMat h 0 1).neg
  · exact (contDiffAt_inducedMat h 1 0).neg
  · exact contDiffAt_inducedMat h 0 0

/-- The Christoffel symbols of an induced metric. -/
lemma christoffel_inducedMat (h : ContDiffAt ℝ ∞ G x) (k i j : Fin 2) :
    christoffel (inducedMat G) k i j x =
      ∑ l, (inducedMat G x)⁻¹ k l * inner ℝ (pdv i (pdv j G) x) (pdv l G x) := by
  rw [christoffel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pd_inducedMat h, pd_inducedMat h, pd_inducedMat h, pdv_comm h j i, pdv_comm h l i,
    pdv_comm h l j, real_inner_comm (pdv i (pdv l G) x) (pdv j G x)]
  ring

/-- The Christoffel symbols of the first kind. -/
lemma sum_inducedMat_christoffel (h : ContDiffAt ℝ ∞ G x)
    (himm : Function.Injective (fderiv ℝ G x)) (k i j : Fin 2) :
    ∑ l, inducedMat G x k l * christoffel (inducedMat G) l i j x =
      inner ℝ (pdv i (pdv j G) x) (pdv k G x) := by
  have h1 : inducedMat G x * (inducedMat G x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (inducedMat_det_pos himm).ne'.isUnit
  have h2 : (fun l => christoffel (inducedMat G) l i j x) =
      (inducedMat G x)⁻¹.mulVec (fun l => inner ℝ (pdv i (pdv j G) x) (pdv l G x)) := by
    ext l
    exact christoffel_inducedMat h l i j
  change (inducedMat G x).mulVec (fun l => christoffel (inducedMat G) l i j x) k = _
  rw [h2, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

end Induced

section Gauss

variable {n : ℕ} {G : E 2 → E n} {U : Set (E 2)} {x : E 2}

lemma contDiffAt_christoffel (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (himm : ∀ x ∈ U, Function.Injective (fderiv ℝ G x)) (hx : x ∈ U) (k i j : Fin 2) :
    ContDiffAt ℝ ∞ (christoffel (inducedMat G) k i j) x := by
  have hc : ∀ y ∈ U, ContDiffAt ℝ ∞ G y := fun y hy => hG.contDiffAt (hU.mem_nhds hy)
  have h1 : christoffel (inducedMat G) k i j =ᶠ[𝓝 x] fun y =>
      ∑ l, (inducedMat G y)⁻¹ k l * inner ℝ (pdv i (pdv j G) y) (pdv l G y) := by
    filter_upwards [hU.mem_nhds hx] with y hy using christoffel_inducedMat (hc y hy) k i j
  refine ContDiffAt.congr_of_eventuallyEq ?_ h1
  refine ContDiffAt.sum fun l _ => ?_
  exact (contDiffAt_inducedMat_inv (hc x hx) (himm x hx) k l).mul
    ((contDiffAt_pdv (contDiffAt_pdv (hc x hx) j) i).inner ℝ (contDiffAt_pdv (hc x hx) l))

/-- The derivative of the equation for the Christoffel symbols of the first kind. -/
lemma sum_inducedMat_pd_christoffel (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (himm : ∀ x ∈ U, Function.Injective (fderiv ℝ G x)) (hx : x ∈ U) (m k i j : Fin 2) :
    ∑ l, (inducedMat G x k l * pd m (christoffel (inducedMat G) l i j) x +
      (inner ℝ (pdv k G x) (pdv m (pdv l G) x) + inner ℝ (pdv m (pdv k G) x) (pdv l G x)) *
        christoffel (inducedMat G) l i j x) =
      inner ℝ (pdv i (pdv j G) x) (pdv m (pdv k G) x) +
        inner ℝ (pdv m (pdv i (pdv j G)) x) (pdv k G x) := by
  have hc : ∀ y ∈ U, ContDiffAt ℝ ∞ G y := fun y hy => hG.contDiffAt (hU.mem_nhds hy)
  have h1 : (fun y => inner ℝ (pdv i (pdv j G) y) (pdv k G y)) =ᶠ[𝓝 x]
      fun y => inducedMat G y k 0 * christoffel (inducedMat G) 0 i j y +
        inducedMat G y k 1 * christoffel (inducedMat G) 1 i j y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [← sum_inducedMat_christoffel (hc y hy) (himm y hy) k i j, Fin.sum_univ_two]
  have hg : ∀ l, DifferentiableAt ℝ (fun y => inducedMat G y k l) x := fun l =>
    (contDiffAt_inducedMat (hc x hx) k l).differentiableAt (by simp)
  have hΓ : ∀ l, DifferentiableAt ℝ (christoffel (inducedMat G) l i j) x := fun l =>
    (contDiffAt_christoffel hU hG himm hx l i j).differentiableAt (by simp)
  rw [← pd_inner (differentiableAt_pdv (contDiffAt_pdv (hc x hx) j) i)
    (differentiableAt_pdv (hc x hx) k) m, pd_congr h1 m,
    pd_add ((hg 0).fun_mul (hΓ 0)) ((hg 1).fun_mul (hΓ 1)), pd_mul (hg 0) (hΓ 0), pd_mul (hg 1) (hΓ 1),
    pd_inducedMat (hc x hx), pd_inducedMat (hc x hx), Fin.sum_univ_two]

/-- The normal part of the second derivative, written with the Christoffel symbols. -/
lemma normalHess_eq (h : ContDiffAt ℝ ∞ G x) (himm : Function.Injective (fderiv ℝ G x))
    (i j : Fin 2) :
    normalHess G i j x =
      pdv i (pdv j G) x - ∑ l, christoffel (inducedMat G) l i j x • pdv l G x := by
  rw [normalHess, ← pdv_pdv h]
  refine Submodule.eq_starProjection_of_mem_orthogonal' (z :=
    ∑ l, christoffel (inducedMat G) l i j x • pdv l G x) ?_ ?_ (sub_add_cancel _ _).symm
  · rw [Submodule.mem_orthogonal']
    rintro _ ⟨v, rfl⟩
    have h0 := sum_inducedMat_christoffel h himm 0 i j
    have h1 := sum_inducedMat_christoffel h himm 1 i j
    simp only [Fin.sum_univ_two, inducedMat_apply] at h0 h1
    change inner ℝ _ (fderiv ℝ G x v) = 0
    rw [fderiv_eq_pdv]
    simp only [Fin.sum_univ_two, inner_sub_left, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (pdv 0 G x) (pdv 1 G x)] at h1
    rw [real_inner_comm (pdv 0 G x) (pdv 1 G x)]
    linear_combination (-v 0) * h0 - v 1 * h1
  · rw [Submodule.orthogonal_orthogonal]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    exact ⟨e l, rfl⟩

/-- **Gauss formula** for a local immersion: `K det G = ⟨B₀₀, B₁₁⟩ - |B₀₁|²`. -/
theorem gauss_formula {n : ℕ} {G : E 2 → E n} {U : Set (E 2)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (himm : ∀ x ∈ U, Function.Injective (fderiv ℝ G x)) {x : E 2}
    (hx : x ∈ U) :
    curvLocal (inducedMat G) x * (inducedMat G x).det =
      inner ℝ (normalHess G 0 0 x) (normalHess G 1 1 x) - ‖normalHess G 0 1 x‖ ^ 2 := by
  have hc : ContDiffAt ℝ ∞ G x := hG.contDiffAt (hU.mem_nhds hx)
  have hi := himm x hx
  have hdet := (inducedMat_det_pos hi).ne'
  rw [curvLocal, div_mul_cancel₀ _ hdet, ← real_inner_self_eq_norm_sq]
  have hA := sum_inducedMat_pd_christoffel hU hG himm hx 0 0 1 1
  have hB := sum_inducedMat_pd_christoffel hU hG himm hx 1 0 0 1
  have h3 : pdv 1 (pdv 0 (pdv 1 G)) x = pdv 0 (pdv 1 (pdv 1 G)) x :=
    pdv_comm (contDiffAt_pdv hc 1) 1 0
  have key : ∀ k i j, ∑ l, inducedMat G x k l * christoffel (inducedMat G) l i j x =
      inner ℝ (pdv i (pdv j G) x) (pdv k G x) := sum_inducedMat_christoffel hc hi
  have hs : inducedMat G x 1 0 = inducedMat G x 0 1 :=
    real_inner_comm (pdv 0 G x) (pdv 1 G x)
  have h10 : pdv 1 (pdv 0 G) x = pdv 0 (pdv 1 G) x := pdv_comm hc 1 0
  rw [h3, h10] at hB
  have k000 := key 0 0 0
  have k001 := key 0 0 1
  have k010 := key 0 1 0
  have k011 := key 0 1 1
  have k101 := key 1 0 1
  have k111 := key 1 1 1
  rw [h10] at k010
  rw [normalHess_eq hc hi, normalHess_eq hc hi, normalHess_eq hc hi]
  simp only [Fin.sum_univ_two, inner_sub_left, inner_add_left, inner_sub_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, ← inducedMat_apply]
    at hA hB k000 k001 k010 k011 k101 k111 ⊢
  simp only [real_inner_comm (pdv 0 (pdv 0 G) x) (pdv 1 (pdv 1 G) x),
    real_inner_comm (pdv 0 (pdv 0 G) x) (pdv _ G x),
    real_inner_comm (pdv 0 (pdv 1 G) x) (pdv _ G x),
    real_inner_comm (pdv 1 (pdv 1 G) x) (pdv _ G x)]
    at hA hB k000 k001 k010 k011 k101 k111 ⊢
  simp only [hs, h10] at hA hB k000 k001 k010 k011 k101 k111 ⊢
  linear_combination hA - hB + christoffel (inducedMat G) 0 1 1 x * k000 +
    christoffel (inducedMat G) 1 1 1 x * k001 - christoffel (inducedMat G) 0 0 1 x * k010 -
    christoffel (inducedMat G) 1 0 1 x * k011 - christoffel (inducedMat G) 0 0 0 x * k011 -
    christoffel (inducedMat G) 1 0 0 x * k111 + christoffel (inducedMat G) 0 0 1 x * k001 +
    christoffel (inducedMat G) 1 0 1 x * k101 +
    christoffel (inducedMat G) 0 0 1 x * real_inner_comm (pdv 0 (pdv 1 G) x) (pdv 0 G x)

end Gauss

end SurfaceEmbedding
