-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Isotopy
public import SurfaceEmbedding.Proofs.MeanCurvature

@[expose] public section

/-!
# Basic facts on smooth symmetric tensors on a surface
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Bundle
open scoped Manifold ContDiff

section Matrices

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- A vector of `ℝ²` in the standard basis. -/
lemma eq_sum_e (v : E 2) : v = ∑ i, v i • e i := by
  rw [Fin.sum_univ_two]
  exact eq_e_add_e v

/-- The derivative of an inverse chart in terms of the coordinate vectors. -/
lemma mfderiv_symm_eq_sum (φ : OpenPartialHomeomorph M (E 2)) (x v : E 2) :
    (mfderiv (𝓡 2) (𝓡 2) φ.symm x v : TangentSpace (𝓡 2) (φ.symm x)) =
      ∑ i, v i • coordVec φ i x := by
  have h1 := congrArg (mfderiv (𝓡 2) (𝓡 2) φ.symm x) (eq_sum_e v)
  refine h1.trans ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  refine (map_add _ _ _).trans ?_
  exact congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _)

lemma tenMat_apply (T : Ten M) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) (i j : Fin 2) :
    tenMat T φ x i j = T (φ.symm x) (coordVec φ i x) (coordVec φ j x) := rfl

/-- Evaluation of a tensor through its matrix in a chart. -/
lemma ten_apply_sum (T : Ten M) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) (a b : Fin 2 → ℝ) :
    T (φ.symm x) (∑ i, a i • coordVec φ i x) (∑ j, b j • coordVec φ j x) =
      ∑ i, ∑ j, a i * b j * tenMat T φ x i j := by
  simp only [Fin.sum_univ_two, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, tenMat_apply]
  ring

lemma tenMat_add (S T : Ten M) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) :
    tenMat (S + T) φ x = tenMat S φ x + tenMat T φ x := rfl

lemma tenMat_sub (S T : Ten M) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) :
    tenMat (S - T) φ x = tenMat S φ x - tenMat T φ x := rfl

lemma tenMat_smul (c : M → ℝ) (T : Ten M) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) :
    tenMat (fun p => c p • T p : Ten M) φ x = c (φ.symm x) • tenMat T φ x := rfl

lemma tenMat_sq (d : CoordDisk M) (c : M → ℝ) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2)
    (i j : Fin 2) :
    tenMat (d.sq c) φ x i j = c (φ.symm x) *
      (d.dxL (φ.symm x) (coordVec φ i x) * d.dxL (φ.symm x) (coordVec φ j x)) := rfl

lemma gam_apply {n : ℕ} (F : M → E n) (p : M) (v w : TangentSpace (𝓡 2) p) :
    gam F p v w = inner ℝ (dmap F p v) (dmap F p w) := rfl

/-- The matrix of a metric is its matrix as a tensor. -/
lemma metMat_eq_tenMat [IsManifold (𝓡 2) ∞ M] (g : Met M) (φ : OpenPartialHomeomorph M (E 2)) :
    metMat g φ = tenMat (fun p => g.inner p : Ten M) φ := rfl

end Matrices

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

/-- A chart of the maximal atlas and its inverse are differentiable. -/
theorem mdifferentiable_of_mem {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) : φ.MDifferentiable (𝓡 2) (𝓡 2) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩

/-- A tangent vector in terms of the coordinate vectors of a chart. -/
theorem eq_sum_coordVec {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target)
    (v : TangentSpace (𝓡 2) (φ.symm x)) :
    ∃ c : Fin 2 → ℝ, v = ∑ i, c i • coordVec φ i x := by
  obtain ⟨u, hu⟩ := (mdifferentiable_of_mem hφ).symm.mfderiv_surjective hx v
  exact ⟨fun i => (show E 2 from u) i, hu.symm.trans (mfderiv_symm_eq_sum φ x u)⟩

/-- Coordinate vectors are independent. -/
theorem coordVec_combination_ne_zero {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target) {c : Fin 2 → ℝ}
    (hc : c ≠ 0) : ∑ i, c i • coordVec φ i x ≠ 0 := by
  intro h0
  have h1 := mfderiv_symm_eq_sum φ x (WithLp.toLp 2 c)
  have h2 := (mdifferentiable_of_mem hφ).symm.mfderiv_injective hx
    ((h1.trans h0).trans (map_zero (mfderiv (𝓡 2) (𝓡 2) φ.symm x)).symm)
  exact hc (congrArg WithLp.ofLp h2)

section Forms

/-- The bilinear form `(v, w) ↦ B (A v) (A w)`. -/
noncomputable def pullForm (B : E 2 →L[ℝ] E 2 →L[ℝ] ℝ) (A : E 2 →L[ℝ] E 2) :
    E 2 →L[ℝ] E 2 →L[ℝ] ℝ := B.bilinearComp A A

/-- A tensor read in a chart, as a bilinear form on `ℝ²`. -/
noncomputable def tenForm (T : Ten M) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) :
    E 2 →L[ℝ] E 2 →L[ℝ] ℝ :=
  pullForm (T (φ.symm x)) (mfderiv (𝓡 2) (𝓡 2) φ.symm x)

variable {T : Ten M} {φ : OpenPartialHomeomorph M (E 2)}

omit [IsManifold (𝓡 2) ∞ M] in
lemma tenForm_apply (x v w : E 2) :
    tenForm T φ x v w = T (φ.symm x) (mfderiv (𝓡 2) (𝓡 2) φ.symm x v)
      (mfderiv (𝓡 2) (𝓡 2) φ.symm x w) := rfl

omit [IsManifold (𝓡 2) ∞ M] in
lemma tenForm_eq_sum (x v w : E 2) :
    tenForm T φ x v w = ∑ i, ∑ j, v i * w j * tenMat T φ x i j := by
  rw [tenForm_apply, mfderiv_symm_eq_sum, mfderiv_symm_eq_sum, ten_apply_sum]

omit [IsManifold (𝓡 2) ∞ M] in
/-- The form of a smooth tensor is a smooth function of the coordinates. -/
lemma IsSmoothSym.contDiffOn_tenForm (hT : IsSmoothSym T)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) : ContDiffOn ℝ ∞ (tenForm T φ) φ.target := by
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
  simp only [tenForm_eq_sum]
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => contDiffOn_const.mul (hT.2 φ hφ i j)

/-- A tensor at a point of a chart, read in the chart. -/
lemma ten_eq_tenForm (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target)
    (v w : TangentSpace (𝓡 2) (φ.symm x)) :
    ∃ a b : E 2, v = mfderiv (𝓡 2) (𝓡 2) φ.symm x a ∧ w = mfderiv (𝓡 2) (𝓡 2) φ.symm x b ∧
      ∀ T : Ten M, T (φ.symm x) v w = tenForm T φ x a b := by
  obtain ⟨a, ha⟩ := (mdifferentiable_of_mem hφ).symm.mfderiv_surjective hx v
  obtain ⟨b, hb⟩ := (mdifferentiable_of_mem hφ).symm.mfderiv_surjective hx w
  exact ⟨a, b, ha.symm, hb.symm, fun T =>
    (congrArg₂ (fun v w => T (φ.symm x) v w) ha hb).symm⟩

lemma mfderiv_symm_ne_zero (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) {v : E 2} (hv : v ≠ 0) :
    (mfderiv (𝓡 2) (𝓡 2) φ.symm x v : TangentSpace (𝓡 2) (φ.symm x)) ≠ 0 := fun h0 =>
  hv ((mdifferentiable_of_mem hφ).symm.mfderiv_injective hx (h0.trans (map_zero _).symm))

lemma IsPos.tenForm_pos (hpos : IsPos T) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) {v : E 2} (hv : v ≠ 0) : 0 < tenForm T φ x v v :=
  hpos _ _ (mfderiv_symm_ne_zero hφ hx hv)

/-- The matrix of a positive definite symmetric tensor is positive definite. -/
lemma IsPos.posDef_tenMat (hpos : IsPos T) (hsymm : ∀ p v w, T p v w = T p w v)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target) :
    (tenMat T φ x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc => ?_
  · ext i j
    exact hsymm _ _ _
  · have h1 := hpos _ _ (coordVec_combination_ne_zero hφ hx hc)
    rw [ten_apply_sum] at h1
    refine h1.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial]
    ring

/-- Positivity can be checked on the matrices in charts. -/
lemma isPos_of_posDef (h : ∀ p : M, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, p ∈ φ.source ∧
    (tenMat T φ (φ p)).PosDef) : IsPos T := by
  intro p
  obtain ⟨φ, hφ, hp, h1⟩ := h p
  have hx := φ.map_source hp
  generalize hq : φ p = x at h1 hx
  obtain rfl : φ.symm x = p := by rw [← hq, φ.left_inv hp]
  intro v hv
  obtain ⟨c, rfl⟩ := eq_sum_coordVec hφ hx v
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hv
  rw [ten_apply_sum]
  refine (h1.dotProduct_mulVec_pos hc).trans_eq ?_
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial]
  ring

/-- Two tensors with the same matrices in charts around every point are equal. -/
lemma ten_ext {S : Ten M} (h : ∀ p : M, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, p ∈ φ.source ∧
    tenMat S φ (φ p) = tenMat T φ (φ p)) : S = T := by
  funext p
  obtain ⟨φ, hφ, hp, h1⟩ := h p
  have hx := φ.map_source hp
  generalize hq : φ p = x at h1 hx
  obtain rfl : φ.symm x = p := by rw [← hq, φ.left_inv hp]
  ext v w
  obtain ⟨a, rfl⟩ := eq_sum_coordVec hφ hx v
  obtain ⟨b, rfl⟩ := eq_sum_coordVec hφ hx w
  rw [ten_apply_sum, ten_apply_sum, h1]

end Forms

section ChartChange

variable {T : Ten M} {φ ψ : OpenPartialHomeomorph M (E 2)}

omit [IsManifold (𝓡 2) ∞ M] in
lemma ten_congr_point (T : Ten M) {p q : M} (h : p = q) (v w : E 2) :
    (T p : E 2 →L[ℝ] E 2 →L[ℝ] ℝ) v w = (T q : E 2 →L[ℝ] E 2 →L[ℝ] ℝ) v w := by
  subst h
  rfl

omit [IsManifold (𝓡 2) ∞ M] in
/-- The change of coordinates between two charts is smooth. -/
lemma contDiffAt_chart_change (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {y : E 2} (hy : y ∈ ψ.target)
    (hy' : ψ.symm y ∈ φ.source) : ContDiffAt ℝ ∞ (φ ∘ ψ.symm) y :=
  contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp y (contMDiffAt_of_mem_maximalAtlas hφ hy')
    (contMDiffAt_symm_of_mem_maximalAtlas hψ hy))

/-- The derivatives of two inverse charts differ by the derivative of the change of
coordinates. -/
lemma mfderiv_symm_change (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {y : E 2} (hy : y ∈ ψ.target)
    (hy' : ψ.symm y ∈ φ.source) (v : E 2) :
    (mfderiv (𝓡 2) (𝓡 2) ψ.symm y v : E 2) =
      mfderiv (𝓡 2) (𝓡 2) φ.symm (φ (ψ.symm y)) (fderiv ℝ (φ ∘ ψ.symm) y v) := by
  have h1 : ψ.symm =ᶠ[𝓝 y] φ.symm ∘ (φ ∘ ψ.symm) := by
    filter_upwards [(ψ.continuousAt_symm hy).eventually (φ.open_source.mem_nhds hy')] with z hz
    exact (φ.left_inv hz).symm
  have h2 := mfderiv_comp y ((mdifferentiable_of_mem hφ).mdifferentiableAt_symm
    (φ.map_source hy')) ((contDiffAt_chart_change hφ hψ hy hy').differentiableAt
      (by simp)).mdifferentiableAt
  have h3 := congrArg (fun L => L v) (h1.mfderiv_eq.trans h2)
  rw [mfderiv_eq_fderiv] at h3
  exact h3

/-- The matrix of a tensor under a change of coordinates. -/
lemma tenMat_change (T : Ten M) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {y : E 2} (hy : y ∈ ψ.target)
    (hy' : ψ.symm y ∈ φ.source) :
    tenMat T ψ y = (jac (φ ∘ ψ.symm) y).transpose * tenMat T φ (φ (ψ.symm y)) *
      jac (φ ∘ ψ.symm) y := by
  ext i j
  have h1 : tenMat T ψ y i j = tenForm T φ (φ (ψ.symm y)) (fderiv ℝ (φ ∘ ψ.symm) y (e i))
      (fderiv ℝ (φ ∘ ψ.symm) y (e j)) := by
    refine Eq.trans ?_ (ten_congr_point T (φ.left_inv hy').symm _ _)
    exact congrArg₂ (fun v w : E 2 => (T (ψ.symm y) : E 2 →L[ℝ] E 2 →L[ℝ] ℝ) v w)
      (mfderiv_symm_change hφ hψ hy hy' (e i)) (mfderiv_symm_change hφ hψ hy hy' (e j))
  rw [h1, tenForm_eq_sum]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, jac, Matrix.of_apply]
  ring

/-- Smoothness of a tensor can be checked in one chart around each point. -/
lemma isSmoothSym_of_charts (hsymm : ∀ p v w, T p v w = T p w v)
    (h : ∀ p : M, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, p ∈ φ.source ∧
      ∀ i j, ContDiffAt ℝ ∞ (fun x => tenMat T φ x i j) (φ p)) : IsSmoothSym T := by
  refine ⟨hsymm, fun ψ hψ i j y hy => ContDiffAt.contDiffWithinAt ?_⟩
  obtain ⟨φ, hφ, hp, h1⟩ := h (ψ.symm y)
  have hc := contDiffAt_chart_change hφ hψ hy hp
  have hJ : ∀ a b, ContDiffAt ℝ ∞ (fun z => jac (φ ∘ ψ.symm) z a b) y := fun a b =>
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt.comp y (contDiffAt_pdv hc b)
  have hT : ∀ a b, ContDiffAt ℝ ∞ (fun z => tenMat T φ (φ (ψ.symm z)) a b) y := fun a b =>
    ContDiffAt.comp (g := fun x => tenMat T φ x a b) (f := φ ∘ ψ.symm) y (h1 a b) hc
  have h2 : (fun z => tenMat T ψ z i j) =ᶠ[𝓝 y] fun z => ∑ b, (∑ a,
      jac (φ ∘ ψ.symm) z a i * tenMat T φ (φ (ψ.symm z)) a b) * jac (φ ∘ ψ.symm) z b j := by
    filter_upwards [ψ.open_target.mem_nhds hy,
      (ψ.continuousAt_symm hy).eventually (φ.open_source.mem_nhds hp)] with z hz hz'
    rw [tenMat_change T hφ hψ hz hz']
    rfl
  refine ContDiffAt.congr_of_eventuallyEq ?_ h2
  exact ContDiffAt.sum fun b _ => (ContDiffAt.sum fun a _ => (hJ a i).mul (hT a b)).mul (hJ b j)

end ChartChange

section Positive

omit [IsManifold (𝓡 2) ∞ M]

lemma IsPos.add {S T : Ten M} (hS : IsPos S) (hT : IsPos T) : IsPos (S + T) :=
  fun p v hv => add_pos (hS p v hv) (hT p v hv)

lemma IsPos.smul {T : Ten M} (hT : IsPos T) {c : M → ℝ} (hc : ∀ p, 0 < c p) :
    IsPos (fun p => c p • T p : Ten M) := fun p v hv => mul_pos (hc p) (hT p v hv)

lemma gam_nonneg {n : ℕ} (F : M → E n) (p : M) (v : TangentSpace (𝓡 2) p) : 0 ≤ gam F p v v :=
  real_inner_self_nonneg (x := dmap F p v)

/-- The metric induced by an immersion is positive definite. -/
lemma Imm.isPos_gam {n : ℕ} {F : M → E n} (hF : Imm F) : IsPos (gam F) := fun p _ hv =>
  real_inner_self_pos.2 fun h0 => hv (hF.2 p (h0.trans (map_zero (dmap F p)).symm))

end Positive

/-- A map is strictly short exactly when the metric minus the induced metric is positive. -/
lemma short_iff {n : ℕ} {g : Met M} {f : M → E n} :
    Short g f ↔ Smooth f ∧ IsPos ((fun p => g.inner p : Ten M) - gam f) :=
  and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    sub_pos.symm

/-- A map is isometric exactly when the induced metric is the given one. -/
lemma iso_iff {n : ℕ} {g : Met M} {f : M → E n} :
    Iso g f ↔ Smooth f ∧ gam f = (fun p => g.inner p : Ten M) :=
  and_congr_right fun _ => ⟨fun h => funext fun p => ContinuousLinearMap.ext fun v =>
    ContinuousLinearMap.ext fun w => h p v w, fun h p v w => by rw [← gam_apply, h]⟩

/-- A coordinate field is a smooth map to the tangent bundle. -/
lemma contMDiffAt_coordVec {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target) (i : Fin 2) :
    ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, E 2)) ∞
      (fun y => TotalSpace.mk' (E 2) (E := fun p : M => TangentSpace (𝓡 2) p) (φ.symm y)
        (coordVec φ i y)) x := by
  have h1 : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, E 2)) ∞
      (fun y : E 2 => (⟨y, e i⟩ : TangentBundle (𝓡 2) (E 2))) x :=
    contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const
  have h2 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ φ.symm x := contMDiffAt_symm_of_mem_maximalAtlas hφ hx
  exact ContMDiffAt.comp x
    (ContMDiffAt.contMDiffAt_tangentMap (X := (⟨x, e i⟩ : TangentBundle (𝓡 2) (E 2))) h2
      (by simp)) h1

/-- A Riemannian metric is a smooth symmetric tensor. -/
theorem isSmoothSym_met (g : Met M) : IsSmoothSym (fun p => g.inner p : Ten M) := by
  refine ⟨g.symm, fun φ hφ i j x hx => ContDiffAt.contDiffWithinAt ?_⟩
  have hb : ContMDiffAt (𝓡 2) (𝓡 2) ∞ φ.symm x := contMDiffAt_symm_of_mem_maximalAtlas hφ hx
  have h1 : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun y => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (φ.symm y)
        (g.inner (φ.symm y) (coordVec φ i y) (coordVec φ j y))) x := by
    apply ContMDiffAt.clm_bundle_apply₂ (F₁ := E 2) (F₂ := E 2)
    · exact ContMDiffAt.comp x g.contMDiff.contMDiffAt hb
    · exact contMDiffAt_coordVec hφ hx i
    · exact contMDiffAt_coordVec hφ hx j
  simp only [contMDiffAt_totalSpace] at h1
  exact h1.2.contDiffAt

/-- The induced metric of a smooth map in a chart. -/
theorem tenMat_gam {n : ℕ} {F : M → E n} (hF : Smooth F) {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target) (i j : Fin 2) :
    tenMat (gam F) φ x i j = inner ℝ (pdv i (F ∘ φ.symm) x) (pdv j (F ∘ φ.symm) x) := by
  rw [pdv, pdv, fderiv_read hF hφ hx, fderiv_read hF hφ hx]
  rfl

theorem isSmoothSym_gam {n : ℕ} {F : M → E n} (hF : Smooth F) : IsSmoothSym (gam F) := by
  refine ⟨fun p v w => real_inner_comm (dmap F p w) (dmap F p v), fun φ hφ i j => ?_⟩
  refine ContDiffOn.congr (fun x hx => ?_) fun x hx => tenMat_gam hF hφ hx i j
  exact (contDiffAt_inducedMat ((contDiffOn_read hF hφ).contDiffAt (φ.open_target.mem_nhds hx))
    i j).contDiffWithinAt

theorem IsSmoothSym.add {S T : Ten M} (hS : IsSmoothSym S) (hT : IsSmoothSym T) :
    IsSmoothSym (S + T) :=
  ⟨fun p v w => congrArg₂ (· + ·) (hS.1 p v w) (hT.1 p v w),
    fun φ hφ i j => (hS.2 φ hφ i j).add (hT.2 φ hφ i j)⟩

theorem IsSmoothSym.sub {S T : Ten M} (hS : IsSmoothSym S) (hT : IsSmoothSym T) :
    IsSmoothSym (S - T) :=
  ⟨fun p v w => congrArg₂ (· - ·) (hS.1 p v w) (hT.1 p v w),
    fun φ hφ i j => (hS.2 φ hφ i j).sub (hT.2 φ hφ i j)⟩

omit [IsManifold (𝓡 2) ∞ M] in
/-- A smooth function read in a chart. -/
lemma contDiffOn_read_real {c : M → ℝ} (hc : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ c)
    {φ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) :
    ContDiffOn ℝ ∞ (fun x => c (φ.symm x)) φ.target :=
  contMDiffOn_iff_contDiffOn.1
    (ContMDiff.comp_contMDiffOn hc (contMDiffOn_symm_of_mem_maximalAtlas hφ))

theorem isSmoothSym_smul {T : Ten M} (hT : IsSmoothSym T) {c : M → ℝ}
    (hc : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ c) : IsSmoothSym (fun p => c p • T p : Ten M) :=
  ⟨fun p v w => congrArg (c p * ·) (hT.1 p v w),
    fun φ hφ i j => (contDiffOn_read_real hc hφ).mul (hT.2 φ hφ i j)⟩

section Disk

omit [IsManifold (𝓡 2) ∞ M] in
lemma CoordDisk.isCompact_closedDisk (d : CoordDisk M) : IsCompact d.closedDisk :=
  (isCompact_closedBall d.center d.radius).image_of_continuousOn
    (d.round.continuousOn_symm.mono d.closedBall_subset)

omit [IsManifold (𝓡 2) ∞ M] in
lemma CoordDisk.carrier_subset (d : CoordDisk M) : d.carrier ⊆ d.closedDisk :=
  image_mono Metric.ball_subset_closedBall

/-- The differential of `x` on the coordinate vectors of a chart is smooth where `x` is defined. -/
lemma CoordDisk.contDiffAt_dxL (d : CoordDisk M) {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target)
    (hp : φ.symm x ∈ d.coord.source) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun y => d.dxL (φ.symm y) (coordVec φ i y)) x := by
  have hs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ φ.symm x := contMDiffAt_symm_of_mem_maximalAtlas hφ hx
  have h1 : ContDiffAt ℝ ∞ (d.coord ∘ φ.symm) x :=
    contMDiffAt_iff_contDiffAt.1
      (ContMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas d.coord_mem hp) hs)
  have h2 : ContDiffAt ℝ ∞ (fun y => (pdv i (d.coord ∘ φ.symm) y) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp x (contDiffAt_pdv h1 i)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_target.mem_nhds hx,
    hs.continuousAt.eventually (d.coord.open_source.mem_nhds hp)] with y hy hy'
  have h3 := mfderiv_comp y ((mdifferentiable_of_mem d.coord_mem).mdifferentiableAt hy')
    ((mdifferentiable_of_mem hφ).mdifferentiableAt_symm hy)
  have h4 := congrArg (fun L => L (e i)) h3
  rw [mfderiv_eq_fderiv] at h4
  exact (congrArg (fun v : E 2 => v 0) h4).symm

/-- The tensor `c dx²` of a disk is smooth on a Hausdorff surface if `c` is smooth and vanishes off
the disk. -/
theorem isSmoothSym_sq [T2Space M] (d : CoordDisk M) {c : M → ℝ}
    (hc : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ c) (h0 : ∀ p ∉ d.carrier, c p = 0) :
    IsSmoothSym (d.sq c) := by
  refine ⟨fun p v w => congrArg (c p * ·) (mul_comm _ _), fun φ hφ i j x hx => ?_⟩
  refine ContDiffAt.contDiffWithinAt ?_
  simp only [tenMat_sq]
  by_cases hp : φ.symm x ∈ d.coord.source
  · exact ((contDiffOn_read_real hc hφ).contDiffAt (φ.open_target.mem_nhds hx)).mul
      ((d.contDiffAt_dxL hφ hx hp i).mul (d.contDiffAt_dxL hφ hx hp j))
  · have h1 : φ.symm x ∈ d.closedDiskᶜ := fun h => hp (d.image_subset h)
    have h2 := (φ.continuousAt_symm hx).eventually
      (d.isCompact_closedDisk.isClosed.isOpen_compl.mem_nhds h1)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h2] with y hy
    rw [h0 _ fun h => hy (d.carrier_subset h), zero_mul]

end Disk

section Metric

/-- A positive definite form on `ℝ²` is bounded below by a multiple of the squared norm. -/
lemma exists_pos_mul_le {B : E 2 →L[ℝ] E 2 →L[ℝ] ℝ} (hB : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ m > 0, ∀ v, m * ‖v‖ ^ 2 ≤ B v v := by
  have hc : Continuous fun v => B v v := by fun_prop
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E 2) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hc.continuousOn
  have hu0 : u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u, hu⟩
  refine ⟨B u u, hB u hu0, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h1 : B u u ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin (by simp [norm_smul, hn.ne'])
    simp only [map_smul, smul_apply, smul_eq_mul] at h1
    calc B u u * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * B v v) * ‖v‖ ^ 2 := by gcongr
      _ = B v v := by field_simp

/-- The unit ball of a positive definite form is bounded. -/
lemma isVonNBounded_of_pos {B : E 2 →L[ℝ] E 2 →L[ℝ] ℝ} (hB : ∀ v, v ≠ 0 → 0 < B v v) :
    Bornology.IsVonNBounded ℝ {v | B v v < 1} := by
  obtain ⟨m, hm, h1⟩ := exists_pos_mul_le hB
  refine (NormedSpace.isVonNBounded_iff ℝ).2 (isBounded_iff_forall_norm_le.2 ⟨m⁻¹ + 1, ?_⟩)
  intro v hv
  have h2 : m * ‖v‖ ^ 2 < 1 := (h1 v).trans_lt hv
  have h3 := mul_lt_mul_of_pos_left h2 (inv_pos.2 hm)
  rw [inv_mul_cancel_left₀ hm.ne', mul_one] at h3
  nlinarith [norm_nonneg v, inv_pos.2 hm]

/-- The inverse of the trivialization of the tangent bundle is the derivative of the inverse
chart. -/
lemma trivializationAt_symm_eq {p : M} {x : E 2} (hx : x ∈ (chartAt (E 2) p).target) (v : E 2) :
    (trivializationAt (E 2) (fun p : M => TangentSpace (𝓡 2) p) p).symm
      ((chartAt (E 2) p).symm x) v = mfderiv (𝓡 2) (𝓡 2) (chartAt (E 2) p).symm x v := by
  have hq := (chartAt (E 2) p).map_target hx
  have h1 := congrArg (fun L => L v) (TangentBundle.symmL_trivializationAt (I := 𝓡 2) hq)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h1
  refine Eq.trans ((Trivialization.symmL_apply (R := ℝ)
    (trivializationAt (E 2) (fun p : M => TangentSpace (𝓡 2) p) p) hq v).symm.trans h1) ?_
  exact congrArg (fun y => (mfderiv (𝓡 2) (𝓡 2) (chartAt (E 2) p).symm y v : E 2))
    ((chartAt (E 2) p).right_inv hx)

/-- A smooth tensor is a smooth section of the bundle of bilinear forms. -/
lemma IsSmoothSym.contMDiff {T : Ten M} (hT : IsSmoothSym T) :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, E 2 →L[ℝ] E 2 →L[ℝ] ℝ)) ∞
      (fun p : M => TotalSpace.mk' (E 2 →L[ℝ] E 2 →L[ℝ] ℝ)
        (E := fun p : M => TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ) p (T p)) := by
  intro p
  rw [contMDiffAt_section]
  have hφ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ (chartAt (E 2) p).source := mem_chart_source _ p
  have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, E 2 →L[ℝ] E 2 →L[ℝ] ℝ) ∞
      (tenForm T (chartAt (E 2) p) ∘ chartAt (E 2) p) p :=
    ContMDiffAt.comp p ((hT.contDiffOn_tenForm hφ).contDiffAt
      ((chartAt (E 2) p).open_target.mem_nhds ((chartAt (E 2) p).map_source hp))).contMDiffAt
      (contMDiffAt_of_mem_maximalAtlas hφ hp)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (E 2) p).open_source.mem_nhds hp] with q hq
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (chartAt (E 2) p).target, (chartAt (E 2) p).symm x = q :=
    ⟨_, (chartAt (E 2) p).map_source hq, (chartAt (E 2) p).left_inv hq⟩
  refine Eq.trans ?_ (congrArg (tenForm T (chartAt (E 2) p)) ((chartAt (E 2) p).right_inv hx)).symm
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have h2 := inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₁ := E 2) (F₂ := E 2) (F₃ := ℝ)
    (E₁ := fun p : M => TangentSpace (𝓡 2) p) (E₂ := fun p : M => TangentSpace (𝓡 2) p)
    (E₃ := Bundle.Trivial M ℝ) (x₀ := p) (x := (chartAt (E 2) p).symm x)
    (ϕ := T ((chartAt (E 2) p).symm x)) (v := v) (w := w) hq hq (mem_univ _)
  refine Eq.trans h2 ?_
  rw [trivializationAt_symm_eq hx, trivializationAt_symm_eq hx]
  simp
  rfl

end Metric

/-- A positive definite smooth symmetric tensor is a Riemannian metric. -/
theorem exists_met {T : Ten M} (hT : IsSmoothSym T) (hpos : IsPos T) :
    ∃ g : Met M, ∀ p, g.inner p = T p :=
  ⟨{ inner := T
     symm := hT.1
     pos := hpos
     isVonNBounded := fun p => isVonNBounded_of_pos (B := T p) (hpos p)
     contMDiff := hT.contMDiff }, fun _ => rfl⟩

section Compact

lemma eventually_norm_sub_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E 2 → V}
    {x : E 2} (hf : ContDiffAt ℝ ∞ f x) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ < ε := by
  have h1 := Metric.continuousAt_iff'.1 hf.continuousAt ε hε
  simpa only [dist_eq_norm] using h1

/-- Near a point of a chart a tensor is bounded by a multiple of a positive definite tensor. -/
lemma eventually_tenForm_le {S T : Ten M} (hS : IsSmoothSym S) (hpos : IsPos S)
    (hT : IsSmoothSym T) {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target) :
    ∃ C > 0, ∀ᶠ y in 𝓝 x, ∀ v, |tenForm T φ y v v| ≤ C * tenForm S φ y v v := by
  have hnhds := φ.open_target.mem_nhds hx
  obtain ⟨m, hm, h1⟩ := exists_pos_mul_le fun v hv => hpos.tenForm_pos hφ hx hv
  have e1 := eventually_norm_sub_lt ((hT.contDiffOn_tenForm hφ).contDiffAt hnhds) one_pos
  have e2 := eventually_norm_sub_lt ((hS.contDiffOn_tenForm hφ).contDiffAt hnhds) (half_pos hm)
  refine ⟨(‖tenForm T φ x‖ + 1) / (m / 2), by positivity, ?_⟩
  filter_upwards [e1, e2] with y hy₀ hy' v
  have hy : ‖tenForm T φ y‖ ≤ ‖tenForm T φ x‖ + 1 := by
    linarith [norm_le_norm_add_norm_sub' (tenForm T φ y) (tenForm T φ x)]
  have h2 : |tenForm T φ y v v| ≤ (‖tenForm T φ x‖ + 1) * ‖v‖ ^ 2 := by
    have h3 := (tenForm T φ y).le_opNorm₂ v v
    rw [Real.norm_eq_abs, mul_assoc, ← sq] at h3
    exact h3.trans (by gcongr)
  have h4 : m / 2 * ‖v‖ ^ 2 ≤ tenForm S φ y v v := by
    have h5 := (tenForm S φ y - tenForm S φ x).le_opNorm₂ v v
    rw [Real.norm_eq_abs, mul_assoc, ← sq] at h5
    have h6 := (neg_le_of_abs_le h5)
    simp only [sub_apply] at h6
    have h7 := h1 v
    have h8 : ‖tenForm S φ y - tenForm S φ x‖ * ‖v‖ ^ 2 ≤ m / 2 * ‖v‖ ^ 2 := by gcongr
    linarith
  calc |tenForm T φ y v v| ≤ (‖tenForm T φ x‖ + 1) * ‖v‖ ^ 2 := h2
    _ = (‖tenForm T φ x‖ + 1) / (m / 2) * (m / 2 * ‖v‖ ^ 2) := by field_simp
    _ ≤ _ := by gcongr

/-- On a compact set a tensor is bounded by a multiple of a positive definite tensor. -/
lemma exists_bound_on_compact {S T : Ten M} (hS : IsSmoothSym S) (hpos : IsPos S)
    (hT : IsSmoothSym T) {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∀ p ∈ K, ∀ v : TangentSpace (𝓡 2) p, |T p v v| ≤ C * S p v v := by
  have hnn : ∀ p, ∀ v : TangentSpace (𝓡 2) p, 0 ≤ S p v v := fun p v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hpos p v hv).le
  refine hK.induction_on
    (p := fun K => ∃ C > 0, ∀ p ∈ K, ∀ v : TangentSpace (𝓡 2) p, |T p v v| ≤ C * S p v v)
    ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun p hp => absurd hp (notMem_empty p)⟩
  · rintro s t hst ⟨C, hC, h⟩
    exact ⟨C, hC, fun p hp => h p (hst hp)⟩
  · rintro s t ⟨C, hC, h⟩ ⟨C', hC', h'⟩
    refine ⟨C + C', by positivity, fun p hp v => ?_⟩
    have := hnn p v
    rcases hp with hp | hp
    · nlinarith [h p hp v, mul_nonneg hC'.le this]
    · nlinarith [h' p hp v, mul_nonneg hC.le this]
  · intro p _
    have hφ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
      IsManifold.chart_mem_maximalAtlas p
    have hp : p ∈ (chartAt (E 2) p).source := mem_chart_source _ p
    obtain ⟨C, hC, h⟩ := eventually_tenForm_le hS hpos hT hφ ((chartAt (E 2) p).map_source hp)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem ((chartAt (E 2) p).open_source.mem_nhds hp)
      (((chartAt (E 2) p).continuousAt hp).eventually h)), C, hC, ?_⟩
    rintro q ⟨hq, hq'⟩ v
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (chartAt (E 2) p).target, (chartAt (E 2) p).symm x = q :=
      ⟨_, (chartAt (E 2) p).map_source hq, (chartAt (E 2) p).left_inv hq⟩
    obtain ⟨a, rfl⟩ := (mdifferentiable_of_mem hφ).symm.mfderiv_surjective hx v
    have h1 := hq' a
    rw [(chartAt (E 2) p).right_inv hx] at h1
    exact h1

end Compact

/-- On a closed surface a tensor is bounded by a multiple of the metric. -/
theorem exists_bound_of_compact [CompactSpace M] (g : Met M) {T : Ten M} (hT : IsSmoothSym T) :
    ∃ C > 0, ∀ p, ∀ v : TangentSpace (𝓡 2) p, |T p v v| ≤ C * g.inner p v v := by
  obtain ⟨C, hC, h⟩ := exists_bound_on_compact (isSmoothSym_met g) g.pos hT isCompact_univ
  exact ⟨C, hC, fun p v => h p (mem_univ p) v⟩

/-- On a closed surface a small multiple of a smooth map is strictly short. -/
theorem exists_smul_short [CompactSpace M] (g : Met M) {n : ℕ} {f : M → E n} (hf : Smooth f) :
    ∃ c : ℝ, 0 < c ∧ Short g (fun p => c • f p) := by
  obtain ⟨C, hC, hb⟩ := exists_bound_of_compact g (isSmoothSym_gam hf)
  refine ⟨(1 + C)⁻¹, by positivity, hf.const_mul _, fun p v hv => ?_⟩
  have h3 := (le_abs_self _).trans (hb p v)
  have h4 := g.pos p v hv
  rw [hf.dmap_const_mul]
  change inner ℝ ((1 + C)⁻¹ • dmap f p v) ((1 + C)⁻¹ • dmap f p v) < _
  rw [inner_smul_left, inner_smul_right]
  change inner ℝ (dmap f p v) (dmap f p v) ≤ _ at h3
  have h5 : (1 + C)⁻¹ * (1 + C) = 1 := inv_mul_cancel₀ (by positivity)
  have h6 : 0 < (1 + C)⁻¹ := by positivity
  have h7 : (1 + C)⁻¹ * C < 1 := by nlinarith
  have h8 : (1 + C)⁻¹ < 1 := by nlinarith
  simp only [conj_trivial]
  calc (1 + C)⁻¹ * ((1 + C)⁻¹ * inner ℝ (dmap f p v) (dmap f p v))
      ≤ (1 + C)⁻¹ * ((1 + C)⁻¹ * (C * g.inner p v v)) := by gcongr
    _ = (1 + C)⁻¹ * (((1 + C)⁻¹ * C) * g.inner p v v) := by ring
    _ < 1 * (1 * g.inner p v v) := by
        apply mul_lt_mul'' h8 _ h6.le (by positivity)
        exact mul_lt_mul_of_pos_right h7 h4
    _ = g.inner p v v := by ring

end SurfaceEmbedding
