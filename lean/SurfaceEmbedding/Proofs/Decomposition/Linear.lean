-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.TensorBasics

@[expose] public section

/-!
# Squares of covectors in the plane

Covectors and bilinear forms of the plane are given by their coefficients. Three pairwise independent
covectors `ξ₀, ξ₁, ξ₂` have squares that form a basis of the symmetric forms. The coefficient of `ξ₀²` in
`H` is `H(v₁, v₂) / (ξ₀(v₁) ξ₀(v₂))`, where `vᵢ` spans the kernel of `ξᵢ`.
-/

namespace SurfaceEmbedding.Decomposition

open Set Topology Filter
open scoped ContDiff

/-- Covectors of the plane. -/
abbrev Cov := Fin 2 → ℝ

/-- Bilinear forms on the plane, and linear maps of the plane, by their coefficients. -/
abbrev Bil := Fin 2 → Fin 2 → ℝ

/-- The determinant of two covectors. -/
def cross (ξ η : Cov) : ℝ := ξ 0 * η 1 - ξ 1 * η 0

/-- The square of a covector. -/
def sqF (ξ : Cov) : Bil := fun i j => ξ i * ξ j

/-- The coefficient of `ξ²` in a bilinear form with respect to the squares of `ξ, η, ζ`. -/
noncomputable def coefL (ξ η ζ : Cov) : Bil →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => (2 * η 1 * ζ 1 * H 0 0 - (η 1 * ζ 0 + ζ 1 * η 0) * (H 0 1 + H 1 0) +
        2 * η 0 * ζ 0 * H 1 1) / (2 * cross η ξ * cross ζ ξ)
      map_add' := fun H K => by
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c H => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

lemma coefL_apply (ξ η ζ : Cov) (H : Bil) :
    coefL ξ η ζ H = (2 * η 1 * ζ 1 * H 0 0 - (η 1 * ζ 0 + ζ 1 * η 0) * (H 0 1 + H 1 0) +
        2 * η 0 * ζ 0 * H 1 1) / (2 * cross η ξ * cross ζ ξ) := rfl

/-- The coefficients for a triple of covectors. -/
noncomputable def coef (Ξ : Fin 3 → Cov) (r : Fin 3) : Bil →L[ℝ] ℝ :=
  coefL (Ξ r) (Ξ (r + 1)) (Ξ (r + 2))

/-- The antisymmetric part of a bilinear form. -/
noncomputable def asymL : Bil →L[ℝ] Bil :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H i j => (1 / 2) * (H i j - H j i)
      map_add' := fun H K => by
        ext i j
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c H => by
        ext i j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

lemma asymL_apply (H : Bil) (i j : Fin 2) : asymL H i j = (1 / 2) * (H i j - H j i) := rfl

lemma asymL_eq_zero {H : Bil} (h : ∀ i j, H i j = H j i) : asymL H = 0 := by
  ext i j
  rw [asymL_apply, h i j, sub_self, mul_zero]
  rfl

/-- Independence of three covectors. -/
def Indep (Ξ : Fin 3 → Cov) : Prop := ∀ r s, r ≠ s → cross (Ξ r) (Ξ s) ≠ 0

/-- The squares of three pairwise independent covectors span the symmetric forms. -/
theorem sum_coef_sqF {Ξ : Fin 3 → Cov} (h : Indep Ξ) (H : Bil) :
    asymL H + ∑ r, coef Ξ r H • sqF (Ξ r) = H := by
  have h10 := h 1 0 (by decide)
  have h20 := h 2 0 (by decide)
  have h21 := h 2 1 (by decide)
  have h01 : cross (Ξ 0) (Ξ 1) = -cross (Ξ 1) (Ξ 0) := by rw [cross, cross]; ring
  have h02 : cross (Ξ 0) (Ξ 2) = -cross (Ξ 2) (Ξ 0) := by rw [cross, cross]; ring
  have h12 : cross (Ξ 1) (Ξ 2) = -cross (Ξ 2) (Ξ 1) := by rw [cross, cross]; ring
  have e1 : ((1 : Fin 3) + 1) = 2 := rfl
  have e2 : ((1 : Fin 3) + 2) = 0 := rfl
  have e3 : ((2 : Fin 3) + 1) = 0 := rfl
  have e4 : ((2 : Fin 3) + 2) = 1 := rfl
  have e5 : ((0 : Fin 3) + 1) = 1 := rfl
  have e6 : ((0 : Fin 3) + 2) = 2 := rfl
  ext i j
  simp only [Fin.sum_univ_three, coef, e1, e2, e3, e4, e5, e6, coefL_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, sqF, asymL_apply, h01, h02, h12]
  have h3 : H i j = (1 / 2) * (H i j - H j i) + (1 / 2) * (H i j + H j i) := by ring
  rw [h3]
  congr 1
  · ring
  set A := cross (Ξ 1) (Ξ 0) with hA
  set B := cross (Ξ 2) (Ξ 0) with hB
  set C := cross (Ξ 2) (Ξ 1) with hC
  rw [cross] at hA hB hC
  field_simp
  rw [hA, hB, hC]
  fin_cases i <;> fin_cases j <;> simp <;> ring

section Natural

/-- The form `(v, w) ↦ H (J v) (J w)`. -/
def pull (H J : Bil) : Bil := fun i j => ∑ a, ∑ b, J a i * J b j * H a b

/-- The covector `v ↦ ξ (J v)`. -/
def pullC (ξ : Cov) (J : Bil) : Cov := fun i => ∑ a, ξ a * J a i

/-- The determinant of a linear map of the plane. -/
def det2 (J : Bil) : ℝ := J 0 0 * J 1 1 - J 0 1 * J 1 0

lemma cross_pullC (ξ η : Cov) (J : Bil) : cross (pullC ξ J) (pullC η J) = det2 J * cross ξ η := by
  simp only [cross, pullC, det2, Fin.sum_univ_two]
  ring

lemma coef_pull {J : Bil} (hJ : det2 J ≠ 0) (Ξ : Fin 3 → Cov) (r : Fin 3) (H : Bil) :
    coef (fun s => pullC (Ξ s) J) r (pull H J) = coef Ξ r H := by
  have h2 : det2 J ^ 2 ≠ 0 := pow_ne_zero 2 hJ
  simp only [coef, coefL_apply, cross_pullC]
  rw [show 2 * (det2 J * cross (Ξ (r + 1)) (Ξ r)) * (det2 J * cross (Ξ (r + 2)) (Ξ r)) =
    det2 J ^ 2 * (2 * cross (Ξ (r + 1)) (Ξ r) * cross (Ξ (r + 2)) (Ξ r)) by ring,
    ← mul_div_mul_left _ (2 * cross (Ξ (r + 1)) (Ξ r) * cross (Ξ (r + 2)) (Ξ r)) h2]
  congr 1
  simp only [pull, pullC, det2, Fin.sum_univ_two]
  ring

lemma sqF_pull (ξ : Cov) (J : Bil) : pull (sqF ξ) J = sqF (pullC ξ J) := by
  ext i j
  simp only [pull, pullC, sqF, Fin.sum_univ_two]
  ring

lemma asymL_pull (H J : Bil) : asymL (pull H J) = pull (asymL H) J := by
  ext i j
  simp only [asymL_apply, pull, Fin.sum_univ_two]
  ring

/-- `pull` as a linear map in the form. -/
noncomputable def pullL (J : Bil) : Bil →L[ℝ] Bil :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => pull H J
      map_add' := fun H K => by
        ext i j
        simp only [pull, Pi.add_apply, Fin.sum_univ_two]
        ring
      map_smul' := fun c H => by
        ext i j
        simp only [pull, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.sum_univ_two]
        ring }

lemma pullL_apply (J H : Bil) : pullL J H = pull H J := rfl

/-- The product of linear maps of the plane. -/
def mulB (J K : Bil) : Bil := fun i j => ∑ a, J i a * K a j

lemma pull_pull (H J K : Bil) : pull (pull H J) K = pull H (mulB J K) := by
  ext i j
  simp only [pull, mulB, Fin.sum_univ_two]
  ring

lemma pullC_pullC (ξ : Cov) (J K : Bil) : pullC (pullC ξ J) K = pullC ξ (mulB J K) := by
  ext i
  simp only [pullC, mulB, Fin.sum_univ_two]
  ring

/-- The inverse of a linear map of the plane. -/
noncomputable def invB (J : Bil) : Bil :=
  fun i j => (det2 J)⁻¹ * (![![J 1 1, -J 0 1], ![-J 1 0, J 0 0]] i j)

/-- The identity. -/
def oneB : Bil := fun i j => if i = j then 1 else 0

lemma mulB_invB {J : Bil} (hJ : det2 J ≠ 0) : mulB J (invB J) = oneB := by
  have h1 : (det2 J)⁻¹ * det2 J = 1 := inv_mul_cancel₀ hJ
  have h2 : ∀ i j, mulB J (invB J) i j = (det2 J)⁻¹ * det2 J * oneB i j := by
    intro i j
    generalize hc : (det2 J)⁻¹ = c
    fin_cases i <;> fin_cases j <;> simp [mulB, invB, oneB, hc] <;> (try simp only [det2]) <;> ring
  ext i j
  rw [h2, h1, one_mul]

lemma invB_mulB {J : Bil} (hJ : det2 J ≠ 0) : mulB (invB J) J = oneB := by
  have h1 : (det2 J)⁻¹ * det2 J = 1 := inv_mul_cancel₀ hJ
  have h2 : ∀ i j, mulB (invB J) J i j = (det2 J)⁻¹ * det2 J * oneB i j := by
    intro i j
    generalize hc : (det2 J)⁻¹ = c
    fin_cases i <;> fin_cases j <;> simp [mulB, invB, oneB, hc] <;> (try simp only [det2]) <;> ring
  ext i j
  rw [h2, h1, one_mul]

lemma pull_oneB (H : Bil) : pull H oneB = H := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pull, oneB]

end Natural

section Smooth

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P}

lemma contDiffAt_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : P → F →L[ℝ] G}
    (h : ∀ v, ContDiffAt ℝ ∞ (fun y => f y v) x) : ContDiffAt ℝ ∞ f x := by
  simp only [← contDiffWithinAt_univ] at h ⊢
  exact contDiffWithinAt_clm_apply.2 h

lemma contDiffAt_cov {ξ : P → Cov} : ContDiffAt ℝ ∞ ξ x ↔ ∀ i, ContDiffAt ℝ ∞ (fun y => ξ y i) x :=
  contDiffAt_pi

lemma contDiffAt_bil {H : P → Bil} :
    ContDiffAt ℝ ∞ H x ↔ ∀ i j, ContDiffAt ℝ ∞ (fun y => H y i j) x := by
  rw [contDiffAt_pi]
  exact forall_congr' fun i => contDiffAt_pi

lemma contDiffAt_cross {ξ η : P → Cov} (hξ : ContDiffAt ℝ ∞ ξ x) (hη : ContDiffAt ℝ ∞ η x) :
    ContDiffAt ℝ ∞ (fun y => cross (ξ y) (η y)) x := by
  rw [contDiffAt_cov] at hξ hη
  exact ((hξ 0).mul (hη 1)).sub ((hξ 1).mul (hη 0))

lemma contDiffAt_sqF {ξ : P → Cov} (hξ : ContDiffAt ℝ ∞ ξ x) :
    ContDiffAt ℝ ∞ (fun y => sqF (ξ y)) x := by
  rw [contDiffAt_cov] at hξ
  exact contDiffAt_bil.2 fun i j => (hξ i).mul (hξ j)

lemma contDiffAt_pull {H J : P → Bil} (hH : ContDiffAt ℝ ∞ H x) (hJ : ContDiffAt ℝ ∞ J x) :
    ContDiffAt ℝ ∞ (fun y => pull (H y) (J y)) x := by
  rw [contDiffAt_bil] at hH hJ
  exact contDiffAt_bil.2 fun i j => ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
    ((hJ a i).mul (hJ b j)).mul (hH a b)

lemma contDiffAt_pullC {ξ : P → Cov} {J : P → Bil} (hξ : ContDiffAt ℝ ∞ ξ x)
    (hJ : ContDiffAt ℝ ∞ J x) : ContDiffAt ℝ ∞ (fun y => pullC (ξ y) (J y)) x := by
  rw [contDiffAt_cov] at hξ
  rw [contDiffAt_bil] at hJ
  exact contDiffAt_cov.2 fun i => ContDiffAt.sum fun a _ => (hξ a).mul (hJ a i)

lemma contDiffAt_coef {Ξ : P → Fin 3 → Cov} (hΞ : ∀ r, ContDiffAt ℝ ∞ (fun y => Ξ y r) x)
    (h : Indep (Ξ x)) (r : Fin 3) : ContDiffAt ℝ ∞ (fun y => coef (Ξ y) r) x := by
  refine contDiffAt_clm fun H => ?_
  simp only [coef, coefL_apply]
  have h1 : r + 1 ≠ r := by fin_cases r <;> decide
  have h2 : r + 2 ≠ r := by fin_cases r <;> decide
  have hc : ∀ s i, ContDiffAt ℝ ∞ (fun y => Ξ y s i) x := fun s => contDiffAt_cov.1 (hΞ s)
  refine ContDiffAt.div ?_ ?_ (mul_ne_zero (mul_ne_zero two_ne_zero (h _ _ h1)) (h _ _ h2))
  · have h3 := hc (r + 1)
    have h4 := hc (r + 2)
    exact ((((contDiffAt_const.mul (h3 1)).mul (h4 1)).mul contDiffAt_const).sub
      ((((h3 1).mul (h4 0)).add ((h4 1).mul (h3 0))).mul contDiffAt_const)).add
      (((contDiffAt_const.mul (h3 0)).mul (h4 0)).mul contDiffAt_const)
  · exact (contDiffAt_const.mul (contDiffAt_cross (hΞ _) (hΞ _))).mul
      (contDiffAt_cross (hΞ _) (hΞ _))

end Smooth

end SurfaceEmbedding.Decomposition
