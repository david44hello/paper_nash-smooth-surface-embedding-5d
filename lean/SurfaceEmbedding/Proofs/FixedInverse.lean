-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Core
public import SurfaceEmbedding.Proofs.TensorBasics

@[expose] public section

/-!
# A smooth right inverse for a fixed list of disks

Let `ξ_i = dx_i`. For a linear form `Λ` on the bilinear forms at a point put
`A Λ = ∑ b_i² Λ(ξ_i²) ξ_i²`. The image of `A` is the span of the `ξ_i²` with `b_i ≠ 0`, so on `U` every
symmetric form `T` is `A Λ` for some `Λ`, and `μ_i(T) = Λ(ξ_i²)` is the coefficient that we need. In a chart
`Λ` has three coordinates on the squares, and `A` is a symmetric `3 × 3` matrix, the Gram matrix of the list.
It is smooth, and invertible on `U`. In the coordinates of the disk `i` the form `ξ_i` is `(1, 0)`, and so
`μ_i` is the first row of the inverse Gram matrix. A cutoff that is one on `K` with support in `U` makes it
smooth on the whole coordinate domain.
-/

namespace SurfaceEmbedding.FixedInverse

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff Matrix

universe u

section Duality

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]

/-- A combination of the vectors `v i` with `a i ≠ 0` has coefficients `a i * Λ (v i)` with one linear
form `Λ`, if the weights `a i` are nonnegative. -/
lemma exists_functional (v : ι → V) (a c : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, a i = 0 → c i = 0) :
    ∃ Λ : V →ₗ[ℝ] ℝ, ∑ i, c i • v i = ∑ i, (a i * Λ (v i)) • v i := by
  let A : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] V := ∑ i, a i • (LinearMap.applyₗ (v i)).smulRight (v i)
  have hA : ∀ Λ, A Λ = ∑ i, (a i * Λ (v i)) • v i := fun Λ => by simp [A, mul_smul]
  by_contra! h
  have h1 : ∑ i, c i • v i ∉ LinearMap.range A := by
    rintro ⟨Λ, hΛ⟩
    exact h Λ (by rw [← hA, hΛ])
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_le_ker_of_notMem h1
  have h2 : ∑ i, a i * f (v i) * f (v i) = 0 := by
    have h3 : f (A f) = 0 := hf0 ⟨f, rfl⟩
    simpa [hA] using h3
  have h4 : ∀ i, a i * f (v i) * f (v i) = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
      rw [mul_assoc]
      exact mul_nonneg (ha i) (mul_self_nonneg _)).1 h2 i (Finset.mem_univ i)
  refine hf ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  rcases mul_eq_zero.1 (h4 i) with h5 | h5
  · rcases mul_eq_zero.1 h5 with h6 | h6
    · rw [hc i h6, zero_mul]
    · rw [h6, mul_zero]
  · rw [h5, mul_zero]

end Duality

section Matrices

/-- The three products of the coefficients of a linear form. -/
def quad (ξ : Fin 2 → ℝ) : Fin 3 → ℝ := ![ξ 0 ^ 2, ξ 0 * ξ 1, ξ 1 ^ 2]

/-- The three entries of a symmetric matrix. -/
def symv (A : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → ℝ := ![A 0 0, A 0 1, A 1 1]

variable {A : E 2 → Matrix (Fin 3) (Fin 3) ℝ} {x : E 2}

lemma contDiffAt_det (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) :
    ContDiffAt ℝ ∞ (fun y => (A y).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hA _ _)

lemma contDiffAt_adjugate (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => (A y).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  refine contDiffAt_det fun k l => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hA k l

/-- The entries of the inverse of a smooth invertible matrix are smooth. -/
lemma contDiffAt_inv (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) (h0 : (A x).det ≠ 0)
    (i j : Fin 3) : ContDiffAt ℝ ∞ (fun y => (A y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((contDiffAt_det hA).inv h0).mul (contDiffAt_adjugate hA i j)

end Matrices

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The bilinear forms on a tangent space. -/
abbrev Form (p : M) := TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ

/-- The coefficients of `dx` in a chart. -/
noncomputable def cf (d : CoordDisk M) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) : Fin 2 → ℝ :=
  fun a => d.dxL (φ.symm x) (coordVec φ a x)

/-- The Gram matrix of the list in a chart. -/
noncomputable def gram {ι : Type} [Fintype ι] (d : ι → CoordDisk M) (b : ι → M → ℝ)
    (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  .of fun k l => ∑ j, b j (φ.symm x) ^ 2 * (quad (cf (d j) φ x) k * quad (cf (d j) φ x) l)

/-- The coefficient matrices of the right inverse, with a cutoff `χ`. -/
noncomputable def mu {ι : Type} [Fintype ι] (d : ι → CoordDisk M) (b : ι → M → ℝ) (χ : M → ℝ) (i : ι)
    (x : E 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  χ ((d i).coord.symm x) • !![(gram d b (d i).coord x)⁻¹ 0 0, (gram d b (d i).coord x)⁻¹ 0 1;
    0, (gram d b (d i).coord x)⁻¹ 0 2]

variable [IsManifold (𝓡 2) ∞ M]

section Pointwise

variable {φ : OpenPartialHomeomorph M (E 2)} {x : E 2}

/-- The linear forms dual to the coordinate vectors. -/
lemma exists_dual_family (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hx : x ∈ φ.target) :
    ∃ η : Fin 2 → (TangentSpace (𝓡 2) (φ.symm x) →L[ℝ] ℝ),
      ∀ a c, η a (coordVec φ c x) = if a = c then 1 else 0 := by
  refine ⟨fun a => (EuclideanSpace.proj (𝕜 := ℝ) a).comp (mfderiv (𝓡 2) (𝓡 2) φ (φ.symm x)),
    fun a c => ?_⟩
  have h1 := congrArg (fun L => L (e c)) ((mdifferentiable_of_mem hφ).comp_symm_deriv hx)
  have h2 : (mfderiv (𝓡 2) (𝓡 2) φ (φ.symm x) (coordVec φ c x) : E 2) = e c := h1
  refine (congrArg (fun v : E 2 => v a) h2).trans ?_
  fin_cases a <;> fin_cases c <;> simp [e]

/-- In its own coordinates the form `dx` is `(1, 0)`. -/
lemma cf_self (d : CoordDisk M) (hx : x ∈ d.coord.target) : cf d d.coord x = ![1, 0] := by
  have h2 : ∀ c, (mfderiv (𝓡 2) (𝓡 2) d.coord (d.coord.symm x) (coordVec d.coord c x) : E 2) = e c :=
    fun c => congrArg (fun L => L (e c)) ((mdifferentiable_of_mem d.coord_mem).comp_symm_deriv hx)
  have h3 : ∀ c, cf d d.coord x c = (e c) 0 := fun c => congrArg (fun v : E 2 => v 0) (h2 c)
  ext c
  rw [h3]
  fin_cases c <;> simp [e]

/-- A linear form on the bilinear forms, evaluated on squares. -/
lemma exists_quad (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hx : x ∈ φ.target)
    (Λ : Form (φ.symm x) →ₗ[ℝ] ℝ) : ∃ P : Fin 3 → ℝ, ∀ ξ : TangentSpace (𝓡 2) (φ.symm x) →L[ℝ] ℝ,
      Λ (ξ.smulRight ξ) = quad (fun a => ξ (coordVec φ a x)) ⬝ᵥ P := by
  obtain ⟨η, hη⟩ := exists_dual_family hφ hx
  refine ⟨![Λ ((η 0).smulRight (η 0)), Λ ((η 0).smulRight (η 1)) + Λ ((η 1).smulRight (η 0)),
    Λ ((η 1).smulRight (η 1))], fun ξ => ?_⟩
  have h : ξ.smulRight ξ = (ξ (coordVec φ 0 x) ^ 2) • (η 0).smulRight (η 0) +
      (ξ (coordVec φ 0 x) * ξ (coordVec φ 1 x)) • ((η 0).smulRight (η 1) + (η 1).smulRight (η 0)) +
      (ξ (coordVec φ 1 x) ^ 2) • (η 1).smulRight (η 1) := by
    ext v w
    obtain ⟨s, rfl⟩ := eq_sum_coordVec hφ hx v
    obtain ⟨t, rfl⟩ := eq_sum_coordVec hφ hx w
    simp [Fin.sum_univ_two, hη]
    ring
  rw [h]
  simp only [map_add, map_smul, quad, dotProduct, Fin.sum_univ_three, smul_eq_mul]
  simp

variable {ι : Type} [Fintype ι] {d : ι → CoordDisk M} {b : ι → M → ℝ}

omit [IsManifold (𝓡 2) ∞ M] in
/-- The equation `T = ∑ b_i² Λ(ξ_i²) ξ_i²` in a chart. -/
lemma gram_mulVec {T : Form (φ.symm x)} {Λ : Form (φ.symm x) →ₗ[ℝ] ℝ} {P : Fin 3 → ℝ}
    (hT : T = ∑ j, (b j (φ.symm x) ^ 2 *
      Λ (((d j).dxL (φ.symm x)).smulRight ((d j).dxL (φ.symm x)))) •
        ((d j).dxL (φ.symm x)).smulRight ((d j).dxL (φ.symm x)))
    (hP : ∀ ξ : TangentSpace (𝓡 2) (φ.symm x) →L[ℝ] ℝ,
      Λ (ξ.smulRight ξ) = quad (fun a => ξ (coordVec φ a x)) ⬝ᵥ P) :
    gram d b φ x *ᵥ P = symv (.of fun i j => T (coordVec φ i x) (coordVec φ j x)) := by
  have h1 : ∀ i j, T (coordVec φ i x) (coordVec φ j x) =
      ∑ m, (b m (φ.symm x) ^ 2 * (quad (cf (d m) φ x) ⬝ᵥ P)) * (cf (d m) φ x i * cf (d m) φ x j) := by
    intro i j
    have h2 := congrArg (fun S : Form (φ.symm x) => S (coordVec φ i x) (coordVec φ j x)) hT
    refine h2.trans ?_
    simp only [hP, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    rfl
  have h3 : ∀ k, (gram d b φ x *ᵥ P) k =
      ∑ m, (b m (φ.symm x) ^ 2 * (quad (cf (d m) φ x) ⬝ᵥ P)) * quad (cf (d m) φ x) k := by
    intro k
    simp only [Matrix.mulVec, dotProduct, gram, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  ext k
  rw [h3]
  fin_cases k <;> simp only [symv, Matrix.of_apply, h1, quad] <;>
    refine Finset.sum_congr rfl fun m _ => ?_ <;> simp [sq]

variable [LinearOrder ι] {U : Set M}

omit [IsManifold (𝓡 2) ∞ M] in
/-- On `U` every symmetric form is `∑ b_i² Λ(ξ_i²) ξ_i²` for some `Λ`. -/
lemma exists_form (hL : FixedList d b U) {p : M} (hp : p ∈ U) (T : Form p)
    (hT : ∀ v w, T v w = T w v) : ∃ Λ : Form p →ₗ[ℝ] ℝ,
      T = ∑ j, (b j p ^ 2 * Λ (((d j).dxL p).smulRight ((d j).dxL p))) •
        ((d j).dxL p).smulRight ((d j).dxL p) := by
  obtain ⟨c, hc, h⟩ := hL.spanning p hp T hT
  obtain ⟨Λ, hΛ⟩ := exists_functional (fun j => ((d j).dxL p).smulRight ((d j).dxL p))
    (fun j => b j p ^ 2) c (fun j => sq_nonneg _) fun j hj => hc j fun hpj =>
      (hL.pos_b j p hpj).ne' (pow_eq_zero_iff two_ne_zero |>.1 hj)
  exact ⟨Λ, h.trans hΛ⟩

/-- The Gram matrix is invertible on `U`. -/
lemma isUnit_gram (hL : FixedList d b U) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hx : x ∈ φ.target) (hp : φ.symm x ∈ U) : IsUnit (gram d b φ x) := by
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  intro t
  obtain ⟨η, hη⟩ := exists_dual_family hφ hx
  let T : Form (φ.symm x) := t 0 • (η 0).smulRight (η 0) +
    t 1 • ((η 0).smulRight (η 1) + (η 1).smulRight (η 0)) + t 2 • (η 1).smulRight (η 1)
  obtain ⟨Λ, hΛ⟩ := exists_form hL hp T fun v w => by
    simp [T]
    ring
  obtain ⟨P, hP⟩ := exists_quad hφ hx Λ
  refine ⟨P, (gram_mulVec hΛ hP).trans ?_⟩
  ext k
  fin_cases k <;> simp [symv, T, hη]

/-- The matrix `μ_i` gives the coefficient `Λ(ξ_i²)`. -/
lemma sum_mu (hL : FixedList d b U) {χ : M → ℝ} (i : ι) (hx : x ∈ (d i).coord.target)
    (hp : (d i).coord.symm x ∈ U) (hχ : χ ((d i).coord.symm x) = 1) {T : Ten M}
    {Λ : Form ((d i).coord.symm x) →ₗ[ℝ] ℝ}
    (hΛ : T ((d i).coord.symm x) = ∑ j, (b j ((d i).coord.symm x) ^ 2 *
      Λ (((d j).dxL ((d i).coord.symm x)).smulRight ((d j).dxL ((d i).coord.symm x)))) •
        ((d j).dxL ((d i).coord.symm x)).smulRight ((d j).dxL ((d i).coord.symm x))) :
    ∑ j, ∑ k, mu d b χ i x j k * tenMat T (d i).coord x j k =
      Λ (((d i).dxL ((d i).coord.symm x)).smulRight ((d i).dxL ((d i).coord.symm x))) := by
  obtain ⟨P, hP⟩ := exists_quad (d i).coord_mem hx Λ
  have h1 : gram d b (d i).coord x *ᵥ P = symv (tenMat T (d i).coord x) := gram_mulVec hΛ hP
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_gram hL (d i).coord_mem hx hp)
  have h2 : (gram d b (d i).coord x)⁻¹ *ᵥ symv (tenMat T (d i).coord x) = P := by
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have h3 : Λ (((d i).dxL ((d i).coord.symm x)).smulRight ((d i).dxL ((d i).coord.symm x))) = P 0 := by
    refine (hP _).trans ?_
    change quad (cf (d i) (d i).coord x) ⬝ᵥ P = P 0
    rw [cf_self (d i) hx]
    simp [quad, dotProduct, Fin.sum_univ_three]
  rw [h3, ← congrFun h2 0]
  simp [mu, hχ, symv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]

/-- The coefficient of the operator of the disk `i`. -/
lemma ell_mu (hL : FixedList d b U) {χ : M → ℝ} (i : ι) {p : M} (hs : p ∈ (d i).coord.source)
    (hp : p ∈ U) (hχ : χ p = 1) {T : Ten M} {Λ : Form p →ₗ[ℝ] ℝ}
    (hΛ : T p = ∑ j, (b j p ^ 2 * Λ (((d j).dxL p).smulRight ((d j).dxL p))) •
      ((d j).dxL p).smulRight ((d j).dxL p)) :
    ell (d i) (mu d b χ i) T p = Λ (((d i).dxL p).smulRight ((d i).dxL p)) := by
  have hx := (d i).coord.map_source hs
  have hq := (d i).coord.left_inv hs
  unfold ell
  generalize (d i).coord p = x at hx hq ⊢
  subst hq
  exact sum_mu hL i hx hp hχ hΛ

end Pointwise

section Smoothness

variable {φ : OpenPartialHomeomorph M (E 2)} {x : E 2} {ι : Type} [Fintype ι] [LinearOrder ι]
  {d : ι → CoordDisk M} {b : ι → M → ℝ} {U : Set M}

lemma contDiffAt_quad (d : CoordDisk M) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hx : x ∈ φ.target) (hp : φ.symm x ∈ d.coord.source) (k : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => quad (cf d φ y) k) x := by
  have h : ∀ a, ContDiffAt ℝ ∞ (fun y => cf d φ y a) x := fun a => d.contDiffAt_dxL hφ hx hp a
  fin_cases k
  · exact (h 0).pow 2
  · exact (h 0).mul (h 1)
  · exact (h 1).pow 2

/-- The Gram matrix is smooth in every chart. -/
lemma contDiffAt_gram [T2Space M] (hL : FixedList d b U)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hx : x ∈ φ.target) (k l : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => gram d b φ y k l) x := by
  simp only [gram, Matrix.of_apply]
  refine ContDiffAt.sum fun j _ => ?_
  by_cases hp : φ.symm x ∈ (d j).coord.source
  · exact (((contDiffOn_read_real (hL.smooth_b j) hφ).contDiffAt (φ.open_target.mem_nhds hx)).pow
      2).mul ((contDiffAt_quad (d j) hφ hx hp k).mul (contDiffAt_quad (d j) hφ hx hp l))
  · have h1 : φ.symm x ∈ (d j).closedDiskᶜ := fun h => hp ((d j).image_subset h)
    have h2 := (φ.continuousAt_symm hx).eventually
      ((d j).isCompact_closedDisk.isClosed.isOpen_compl.mem_nhds h1)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h2] with y hy
    rw [hL.zero_b j _ fun h => hy ((d j).carrier_subset h)]
    ring

/-- The product of the cutoff and the inverse Gram matrix is smooth in every chart. -/
lemma contDiffAt_cut_inv [T2Space M] (hL : FixedList d b U) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ χ) (hχU : ∀ p ∉ U, ∀ᶠ q in 𝓝 p, χ q = 0)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hx : x ∈ φ.target) (k l : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => χ (φ.symm y) * (gram d b φ y)⁻¹ k l) x := by
  by_cases hp : φ.symm x ∈ U
  · exact ((contDiffOn_read_real hχ hφ).contDiffAt (φ.open_target.mem_nhds hx)).mul
      (contDiffAt_inv (contDiffAt_gram hL hφ hx)
        ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_gram hL hφ hx hp)).ne_zero k l)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(φ.continuousAt_symm hx).eventually (hχU _ hp)] with y hy
    rw [hy, zero_mul]

lemma contDiffOn_mu [T2Space M] (hL : FixedList d b U) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ χ) (hχU : ∀ p ∉ U, ∀ᶠ q in 𝓝 p, χ q = 0) (i : ι) (j k : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => mu d b χ i x j k) (d i).coord.target := fun x hx => by
  refine ContDiffAt.contDiffWithinAt ?_
  have h := contDiffAt_cut_inv hL hχ hχU (d i).coord_mem hx 0
  fin_cases j <;> fin_cases k
  · exact h 0
  · exact h 1
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (.of_forall fun y => mul_zero _)
  · exact h 2

end Smoothness

/-- A cutoff that is one on `K` and vanishes near every point off `U`. -/
lemma exists_cutoff [T2Space M] [SecondCountableTopology M] {U K : Set M} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) : ∃ χ : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ p ∈ K, χ p = 1) ∧ ∀ p ∉ U, ∀ᶠ q in 𝓝 p, χ q = 0 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E 2) M
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 2) (n := (⊤ : ℕ∞))
    hU.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKU)
  exact ⟨χ, χ.contMDiff, fun p hp => h1.self_of_nhdsSet p hp,
    fun p hp => (eventually_nhdsSet_iff_forall.1 h0) p hp⟩

end SurfaceEmbedding.FixedInverse

namespace SurfaceEmbedding

open Set Topology Manifold FixedInverse

universe u

/-- The fixed list has a smooth right inverse on every compact part of `U`. -/
theorem fixedInverse : Paper.FixedInverse.{u} := by
  intro M _ _ _ _ _ ι _ _ d b U K hL hU hK hKU
  obtain ⟨χ, hχ, hχK, hχU⟩ := exists_cutoff hU hK hKU
  refine ⟨mu d b χ, fun i => ⟨(d i).coord.target, (d i).coord.open_target, ?_,
    contDiffOn_mu hL hχ hχU i⟩, fun T hT q hq => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (d i).coord.map_source ((d i).image_subset hp)
  · obtain ⟨Λ, hΛ⟩ := exists_form hL (hKU hq) (T q) (hT q)
    refine hΛ.trans ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (b i q ^ 2 * Paper.ell (d i) (mu d b χ i) T q) • ((d i).dxL q).smulRight ((d i).dxL q)
    by_cases hi : q ∈ (d i).carrier
    · rw [ell_mu hL i ((d i).image_subset ((d i).carrier_subset hi)) (hKU hq) (hχK q hq) hΛ]
    · simp [hL.zero_b i q hi]

end SurfaceEmbedding
