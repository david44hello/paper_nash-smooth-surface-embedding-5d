-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Core

@[expose] public section

/-!
# The isometric part of an injective linear map from the plane to `ℝ⁴`

For an injective linear map `B` the polar decomposition gives an isometric embedding `A₀` of the plane such
that `⟨A₀ v, B v⟩` is positive definite. In dimension two all terms are explicit. The map `A₀` extends to a
rotation of `ℝ⁴`.
-/

namespace SurfaceEmbedding.LinearPatch

open Set Paper

section Inclusion

lemma incl_add (v w : E 2) : incl (v + w) = incl v + incl w := by
  ext i
  fin_cases i <;> simp [incl]

lemma incl_smul (c : ℝ) (v : E 2) : incl (c • v) = c • incl v := by
  ext i
  fin_cases i <;> simp [incl]

lemma norm_incl (v : E 2) : ‖incl v‖ = ‖v‖ := by
  simp [incl, EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_two]

lemma incl_eq (v : E 2) :
    incl v = v 0 • EuclideanSpace.single (0 : Fin 4) 1 + v 1 • EuclideanSpace.single (1 : Fin 4) 1 := by
  ext i
  fin_cases i <;> simp [incl]

/-- The inclusion of the plane as a linear map. -/
noncomputable def inclLin : E 2 →ₗ[ℝ] E 4 where
  toFun := incl
  map_add' := incl_add
  map_smul' := incl_smul

/-- The inclusion of the plane as a linear isometry. -/
noncomputable def inclIso : E 2 →ₗᵢ[ℝ] E 4 := ⟨inclLin, norm_incl⟩

/-- The isometric embedding `v ↦ A (incl v)` of the plane. -/
noncomputable def frame (A : E 4 ≃ₗᵢ[ℝ] E 4) : E 2 →L[ℝ] E 4 :=
  (A.toLinearIsometry.comp inclIso).toContinuousLinearMap

lemma frame_apply (A : E 4 ≃ₗᵢ[ℝ] E 4) (v : E 2) : frame A v = A (incl v) := rfl

lemma norm_frame (A : E 4 ≃ₗᵢ[ℝ] E 4) (v : E 2) : ‖frame A v‖ = ‖v‖ := by
  rw [frame_apply, A.norm_map, norm_incl]

end Inclusion

section Polar

/-- The Gram determinant of two independent vectors is positive. -/
lemma gram_pos {b₀ b₁ : E 4} (h : ∀ x y : ℝ, x • b₀ + y • b₁ = 0 → x = 0 ∧ y = 0) :
    0 < inner ℝ b₀ b₀ * inner ℝ b₁ b₁ - inner ℝ b₀ b₁ ^ 2 := by
  have h1 : b₁ ≠ 0 := fun h0 => one_ne_zero (h 0 1 (by simp [h0])).2
  have h2 : 0 < inner ℝ b₁ b₁ := real_inner_self_pos.2 h1
  have h3 : inner ℝ b₁ b₁ • b₀ + (-inner ℝ b₀ b₁) • b₁ ≠ 0 := fun h0 => h2.ne' (h _ _ h0).1
  have h4 := real_inner_self_pos.2 h3
  have h5 : inner ℝ (inner ℝ b₁ b₁ • b₀ + (-inner ℝ b₀ b₁) • b₁)
      (inner ℝ b₁ b₁ • b₀ + (-inner ℝ b₀ b₁) • b₁) =
      inner ℝ b₁ b₁ * (inner ℝ b₀ b₀ * inner ℝ b₁ b₁ - inner ℝ b₀ b₁ ^ 2) := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm b₀ b₁]
    ring
  rw [h5] at h4
  exact pos_of_mul_pos_right h4 h2.le

/-- The polar decomposition for two independent vectors. -/
lemma exists_polar_vectors {b₀ b₁ : E 4} (h : ∀ x y : ℝ, x • b₀ + y • b₁ = 0 → x = 0 ∧ y = 0) :
    ∃ a₀ a₁ : E 4, inner ℝ a₀ a₀ = 1 ∧ inner ℝ a₁ a₁ = 1 ∧ inner ℝ a₀ a₁ = 0 ∧
      ∃ c > 0, ∀ x y : ℝ,
        c * (x ^ 2 + y ^ 2) ≤ inner ℝ (x • a₀ + y • a₁) (x • b₀ + y • b₁) := by
  have hD := gram_pos h
  have hE : 0 ≤ inner ℝ b₀ b₀ := real_inner_self_nonneg
  have hG : 0 ≤ inner ℝ b₁ b₁ := real_inner_self_nonneg
  have hq : ∀ x y : ℝ, 0 ≤ x ^ 2 * inner ℝ b₀ b₀ + 2 * (x * y) * inner ℝ b₀ b₁ +
      y ^ 2 * inner ℝ b₁ b₁ := fun x y => by
    have h1 : 0 ≤ inner ℝ (x • b₀ + y • b₁) (x • b₀ + y • b₁) := real_inner_self_nonneg
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm b₀ b₁] at h1
    linarith
  obtain ⟨E', hE'⟩ : ∃ E', E' = inner ℝ b₀ b₀ := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F', F' = inner ℝ b₀ b₁ := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', G' = inner ℝ b₁ b₁ := ⟨_, rfl⟩
  rw [← hE', ← hF', ← hG'] at hD
  rw [← hE'] at hE
  rw [← hG'] at hG
  simp only [← hE', ← hF', ← hG'] at hq
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = E' * G' - F' ^ 2 :=
    ⟨√(E' * G' - F' ^ 2), Real.sqrt_pos.2 hD, Real.sq_sqrt hD.le⟩
  have hT : 0 < E' + G' + 2 * s := by linarith
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℝ, 0 < k ∧ k ^ 2 * ((E' * G' - F' ^ 2) * (E' + G' + 2 * s)) = 1 := by
    have h1 := mul_pos hD hT
    refine ⟨√(((E' * G' - F' ^ 2) * (E' + G' + 2 * s))⁻¹), Real.sqrt_pos.2 (inv_pos.2 h1), ?_⟩
    rw [Real.sq_sqrt (inv_pos.2 h1).le, inv_mul_cancel₀ h1.ne']
  refine ⟨k • ((G' + s) • b₀ - F' • b₁), k • ((E' + s) • b₁ - F' • b₀), ?_, ?_, ?_,
    k * (E' * G' - F' ^ 2), mul_pos hk0 hD, fun x y => ?_⟩
  · simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm b₀ b₁, ← hE', ← hF', ← hG']
    linear_combination hk + k ^ 2 * E' * hs
  · simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm b₀ b₁, ← hE', ← hF', ← hG']
    linear_combination hk + k ^ 2 * G' * hs
  · simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm b₀ b₁, ← hE', ← hF', ← hG']
    linear_combination k ^ 2 * F' * hs
  · have h1 := mul_nonneg (mul_nonneg hk0.le hs0.le) (hq x y)
    simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm b₀ b₁, ← hE', ← hF', ← hG']
    linarith

end Polar

section Rotation

/-- Two orthonormal vectors are the images of the first two basis vectors under a linear isometry. -/
lemma exists_isometry_of_pair {a₀ a₁ : E 4} (h0 : inner ℝ a₀ a₀ = 1) (h1 : inner ℝ a₁ a₁ = 1)
    (h01 : inner ℝ a₀ a₁ = 0) : ∃ A : E 4 ≃ₗᵢ[ℝ] E 4, A (EuclideanSpace.single 0 1) = a₀ ∧
      A (EuclideanSpace.single 1 1) = a₁ := by
  have hn : ∀ a : E 4, inner ℝ a a = 1 → ‖a‖ = 1 := fun a ha => by
    rw [real_inner_self_eq_norm_sq] at ha
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) two_ne_zero).1 ha
  have ho : Orthonormal ℝ (({0, 1} : Set (Fin 4)).domRestrict ![a₀, a₁, 0, 0]) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact hn _ h0
      · exact hn _ h1
    · rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩ hij
      · exact absurd rfl hij
      · exact h01
      · exact (real_inner_comm a₀ a₁).trans h01
      · exact absurd rfl hij
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b.repr.symm, ?_, ?_⟩
  · rw [b.repr_symm_single]
    exact hb 0 (by simp)
  · rw [b.repr_symm_single]
    exact hb 1 (by simp)

/-- The determinant of a linear isometry of `ℝ⁴` is one or minus one. -/
lemma det_isometry (A : E 4 ≃ₗᵢ[ℝ] E 4) :
    LinearMap.det (A.toLinearEquiv : E 4 →ₗ[ℝ] E 4) = 1 ∨
      LinearMap.det (A.toLinearEquiv : E 4 →ₗ[ℝ] E 4) = -1 := by
  let a := EuclideanSpace.basisFun (Fin 4) ℝ
  have h1 := a.det_to_matrix_orthonormalBasis_real (a.map A)
  have h2 := a.toBasis.det_comp (A.toLinearEquiv : E 4 →ₗ[ℝ] E 4) a.toBasis
  rw [a.toBasis.det_self, mul_one] at h2
  have h3 : ((A.toLinearEquiv : E 4 →ₗ[ℝ] E 4) ∘ a.toBasis : Fin 4 → E 4) = a.map A := by
    funext i
    simp
  rw [h3] at h2
  rwa [h2] at h1

/-- A linear isometry of `ℝ⁴` can be changed to one with determinant one, with the same values on the
plane. -/
lemma exists_rotation (A₀ : E 4 ≃ₗᵢ[ℝ] E 4) : ∃ A : E 4 ≃ₗᵢ[ℝ] E 4,
    LinearMap.det (A.toLinearEquiv : E 4 →ₗ[ℝ] E 4) = 1 ∧ ∀ v, A (incl v) = A₀ (incl v) := by
  rcases det_isometry A₀ with h | h
  · exact ⟨A₀, h, fun _ => rfl⟩
  let w : E 4 := EuclideanSpace.single 3 1
  let K : Submodule ℝ (E 4) := (Submodule.span ℝ {w})ᗮ
  have hw : w ≠ 0 := fun h0 => by simpa [w] using congrArg (fun z : E 4 => z 3) h0
  have hK : LinearMap.det K.reflection.toLinearMap = -1 := by
    rw [K.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hw, pow_one]
  refine ⟨K.reflection.trans A₀, ?_, fun v => ?_⟩
  · have h1 : ((K.reflection.trans A₀).toLinearEquiv : E 4 →ₗ[ℝ] E 4) =
        (A₀.toLinearEquiv : E 4 →ₗ[ℝ] E 4) ∘ₗ K.reflection.toLinearMap := rfl
    rw [h1, LinearMap.det_comp, h, hK]
    norm_num
  · have h2 : incl v ∈ K := by
      refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
      simp [w, incl, EuclideanSpace.inner_single_left]
    exact congrArg A₀ (K.reflection_mem_subspace_eq_self h2)

end Rotation

/-- The rotation that belongs to an injective linear map of the plane. -/
theorem exists_frame {B : E 2 →L[ℝ] E 4} (hB : Function.Injective B) : ∃ A : E 4 ≃ₗᵢ[ℝ] E 4,
    LinearMap.det (A.toLinearEquiv : E 4 →ₗ[ℝ] E 4) = 1 ∧
      ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ inner ℝ (frame A v) (B v) := by
  have hv : ∀ v : E 2, B v = v 0 • B (e 0) + v 1 • B (e 1) := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp [e]
  have hli : ∀ x y : ℝ, x • B (e 0) + y • B (e 1) = 0 → x = 0 ∧ y = 0 := fun x y h => by
    have h1 : B (WithLp.toLp 2 ![x, y]) = 0 := (hv _).trans h
    have h2 : (WithLp.toLp 2 ![x, y] : E 2) = 0 := hB (h1.trans (map_zero B).symm)
    exact ⟨congrArg (fun z : E 2 => z 0) h2, congrArg (fun z : E 2 => z 1) h2⟩
  obtain ⟨a₀, a₁, h0, h1, h01, c, hc, hpos⟩ := exists_polar_vectors hli
  obtain ⟨A₀, hA0, hA1⟩ := exists_isometry_of_pair h0 h1 h01
  obtain ⟨A, hdet, hA⟩ := exists_rotation A₀
  refine ⟨A, hdet, c, hc, fun v => ?_⟩
  have h2 : frame A v = v 0 • a₀ + v 1 • a₁ := by
    rw [frame_apply, hA, incl_eq, map_add, map_smul, map_smul, hA0, hA1]
  have h3 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [h2, h3, hv v]
  exact hpos _ _

end SurfaceEmbedding.LinearPatch
