-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.GaussFormula

@[expose] public section

/-!
# Positive curvature gives a normal field without zeros
-/

namespace SurfaceEmbedding

open Set Topology Manifold
open scoped Manifold ContDiff

/-- The trace of the second fundamental form of a map on `ℝ²` (twice the mean curvature vector). -/
noncomputable def meanVec {n : ℕ} (G : E 2 → E n) (x : E 2) : E n :=
  ∑ i, ∑ j, (inducedMat G x)⁻¹ i j • normalHess G i j x

section Congr

variable {n : ℕ} {G G' : E 2 → E n} {x : E 2}

lemma inducedMat_congr (h : G =ᶠ[𝓝 x] G') : inducedMat G x = inducedMat G' x := by
  ext i j
  rw [inducedMat_apply, inducedMat_apply, pdv_congr h, pdv_congr h]

lemma normalHess_congr (h : G =ᶠ[𝓝 x] G') (i j : Fin 2) :
    normalHess G i j x = normalHess G' i j x := by
  simp only [normalHess, h.fderiv.fderiv_eq, h.fderiv_eq]

lemma meanVec_congr (h : G =ᶠ[𝓝 x] G') : meanVec G x = meanVec G' x := by
  simp only [meanVec, inducedMat_congr h, normalHess_congr h]

lemma christoffel_congr {A B : E 2 → Matrix (Fin 2) (Fin 2) ℝ} (h : A =ᶠ[𝓝 x] B) (k i j : Fin 2) :
    christoffel A k i j x = christoffel B k i j x := by
  have hp : ∀ m a b, pd m (fun y => A y a b) x = pd m (fun y => B y a b) x := fun m a b =>
    pd_congr (h.fun_comp (fun C : Matrix (Fin 2) (Fin 2) ℝ => C a b)) m
  simp only [christoffel, hp, h.eq_of_nhds]

lemma curvLocal_congr {A B : E 2 → Matrix (Fin 2) (Fin 2) ℝ} (h : A =ᶠ[𝓝 x] B) :
    curvLocal A x = curvLocal B x := by
  have hc : ∀ k i j, christoffel A k i j =ᶠ[𝓝 x] christoffel B k i j := fun k i j => by
    filter_upwards [h.eventuallyEq_nhds] with y hy using christoffel_congr hy k i j
  have hp : ∀ m k i j, pd m (christoffel A k i j) x = pd m (christoffel B k i j) x :=
    fun m k i j => pd_congr (hc k i j) m
  simp only [curvLocal, hp, christoffel_congr h, h.eq_of_nhds]

end Congr

section Local

variable {n : ℕ} {G : E 2 → E n} {U : Set (E 2)} {x : E 2}

lemma contDiffAt_normalHess (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (himm : ∀ x ∈ U, Function.Injective (fderiv ℝ G x)) (hx : x ∈ U) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (normalHess G i j) x := by
  have hc : ∀ y ∈ U, ContDiffAt ℝ ∞ G y := fun y hy => hG.contDiffAt (hU.mem_nhds hy)
  have h1 : normalHess G i j =ᶠ[𝓝 x] fun y =>
      pdv i (pdv j G) y - ∑ l, christoffel (inducedMat G) l i j y • pdv l G y := by
    filter_upwards [hU.mem_nhds hx] with y hy using normalHess_eq (hc y hy) (himm y hy) i j
  refine ContDiffAt.congr_of_eventuallyEq ?_ h1
  refine (contDiffAt_pdv (contDiffAt_pdv (hc x hx) j) i).sub (ContDiffAt.sum fun l _ => ?_)
  exact (contDiffAt_christoffel hU hG himm hx l i j).smul (contDiffAt_pdv (hc x hx) l)

lemma contDiffAt_meanVec (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (himm : ∀ x ∈ U, Function.Injective (fderiv ℝ G x)) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (meanVec G) x := by
  have hc : ContDiffAt ℝ ∞ G x := hG.contDiffAt (hU.mem_nhds hx)
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  exact (contDiffAt_inducedMat_inv hc (himm x hx) i j).smul
    (contDiffAt_normalHess hU hG himm hx i j)

lemma inner_fderiv_normalHess (v : E 2) (i j : Fin 2) :
    inner ℝ (fderiv ℝ G x v) (normalHess G i j x) = 0 :=
  Submodule.inner_right_of_mem_orthogonal (K := LinearMap.range (fderiv ℝ G x).toLinearMap)
    ⟨v, rfl⟩ (Submodule.starProjection_apply_mem _ _)

/-- The mean curvature vector is normal. -/
lemma inner_fderiv_meanVec (v : E 2) : inner ℝ (fderiv ℝ G x v) (meanVec G x) = 0 := by
  simp only [meanVec, inner_sum, real_inner_smul_right, inner_fderiv_normalHess, mul_zero,
    Finset.sum_const_zero]

/-- A trace-free second fundamental form has nonpositive determinant. -/
lemma meanVec_ne_zero (himm : Function.Injective (fderiv ℝ G x))
    (hpos : 0 < inner ℝ (normalHess G 0 0 x) (normalHess G 1 1 x) - ‖normalHess G 0 1 x‖ ^ 2)
    (hsymm : normalHess G 1 0 x = normalHess G 0 1 x) : meanVec G x ≠ 0 := by
  intro h0
  have hdet := inducedMat_det_pos himm
  have hs : inducedMat G x 1 0 = inducedMat G x 0 1 := real_inner_comm (pdv 0 G x) (pdv 1 G x)
  have ha : 0 < inducedMat G x 0 0 := (inducedMat_posDef himm).diag_pos
  have h1 : inducedMat G x 1 1 • normalHess G 0 0 x
      - (2 * inducedMat G x 0 1) • normalHess G 0 1 x
      + inducedMat G x 0 0 • normalHess G 1 1 x = 0 := by
    have h2 : (inducedMat G x).det • meanVec G x = 0 := by rw [h0, smul_zero]
    rw [← h2]
    simp only [meanVec, Fin.sum_univ_two, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
      Matrix.adjugate_fin_two, smul_eq_mul, hsymm, smul_add, smul_smul,
      mul_inv_cancel_left₀ hdet.ne', hs]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    module
  rw [Matrix.det_fin_two, hs] at hdet
  generalize inducedMat G x 0 0 = a at *
  generalize inducedMat G x 0 1 = b at *
  generalize inducedMat G x 1 1 = c at *
  generalize normalHess G 0 0 x = P at *
  generalize normalHess G 0 1 x = Q at *
  generalize normalHess G 1 1 x = R at *
  have h3 : c * inner ℝ P P - 2 * b * inner ℝ P Q + a * inner ℝ P R = 0 := by
    have h4 := congrArg (fun v => inner ℝ P v) h1
    simpa only [inner_add_right, inner_sub_right, real_inner_smul_right, inner_zero_right] using h4
  have h5 : 0 ≤ inner ℝ (a • Q - b • P) (a • Q - b • P) := real_inner_self_nonneg
  have h6 : 0 ≤ inner ℝ P P := real_inner_self_nonneg
  rw [← real_inner_self_eq_norm_sq] at hpos
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm P Q] at h5
  have h7 := mul_nonneg hdet.le h6
  have h8 := mul_pos (mul_pos ha ha) hpos
  nlinarith

lemma normalHess_symm (h : ContDiffAt ℝ ∞ G x) (i j : Fin 2) :
    normalHess G i j x = normalHess G j i x := by
  rw [normalHess, normalHess, ← pdv_pdv h, ← pdv_pdv h, pdv_comm h]

end Local

section ChangeOfVariables

variable {n : ℕ} {G : E 2 → E n} {ψ : E 2 → E 2} {y : E 2}

/-- The Jacobian matrix. -/
noncomputable def jac (ψ : E 2 → E 2) (y : E 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  .of fun a i => fderiv ℝ ψ y (e i) a

lemma fderiv_comp_plane (hG : ContDiffAt ℝ ∞ G (ψ y)) (hψ : ContDiffAt ℝ ∞ ψ y) :
    fderiv ℝ (G ∘ ψ) y = (fderiv ℝ G (ψ y)).comp (fderiv ℝ ψ y) :=
  fderiv_comp y (hG.differentiableAt (by simp)) (hψ.differentiableAt (by simp))

lemma eventually_fderiv_comp (hG : ContDiffAt ℝ ∞ G (ψ y)) (hψ : ContDiffAt ℝ ∞ ψ y) :
    fderiv ℝ (G ∘ ψ) =ᶠ[𝓝 y] fun z => (fderiv ℝ G (ψ z)).comp (fderiv ℝ ψ z) := by
  have h1 : ∀ᶠ z in 𝓝 (ψ y), ContDiffAt ℝ 1 G z :=
    (hG.of_le (by simp)).eventually (by simp)
  have h2 : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 1 ψ z := (hψ.of_le (by simp)).eventually (by simp)
  filter_upwards [hψ.continuousAt.eventually h1, h2] with z hz hz'
  exact fderiv_comp z (hz.differentiableAt (by simp)) (hz'.differentiableAt (by simp))

lemma fderiv_fderiv_comp (hG : ContDiffAt ℝ ∞ G (ψ y)) (hψ : ContDiffAt ℝ ∞ ψ y) (v w : E 2) :
    fderiv ℝ (fderiv ℝ (G ∘ ψ)) y v w =
      fderiv ℝ G (ψ y) (fderiv ℝ (fderiv ℝ ψ) y v w) +
        fderiv ℝ (fderiv ℝ G) (ψ y) (fderiv ℝ ψ y v) (fderiv ℝ ψ y w) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ G) (ψ y) :=
    (contDiffAt_fderiv hG).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fderiv ℝ ψ) y :=
    (contDiffAt_fderiv hψ).differentiableAt (by simp)
  have h3 : DifferentiableAt ℝ ψ y := hψ.differentiableAt (by simp)
  have h4 : DifferentiableAt ℝ (fun z => fderiv ℝ G (ψ z)) y := h1.comp y h3
  have h5 : fderiv ℝ (fun z => fderiv ℝ G (ψ z)) y =
      (fderiv ℝ (fderiv ℝ G) (ψ y)).comp (fderiv ℝ ψ y) := fderiv_comp y h1 h3
  rw [(eventually_fderiv_comp hG hψ).fderiv_eq, fderiv_clm_comp h4 h2, h5]
  simp

lemma pdv_comp (hG : ContDiffAt ℝ ∞ G (ψ y)) (hψ : ContDiffAt ℝ ∞ ψ y) (i : Fin 2) :
    pdv i (G ∘ ψ) y = ∑ a, jac ψ y a i • pdv a G (ψ y) := by
  rw [pdv, fderiv_comp_plane hG hψ, ContinuousLinearMap.comp_apply, fderiv_eq_pdv,
    Fin.sum_univ_two]
  rfl

lemma inducedMat_comp (hG : ContDiffAt ℝ ∞ G (ψ y)) (hψ : ContDiffAt ℝ ∞ ψ y) :
    inducedMat (G ∘ ψ) y = (jac ψ y).transpose * inducedMat G (ψ y) * jac ψ y := by
  ext i j
  rw [inducedMat_apply, pdv_comp hG hψ, pdv_comp hG hψ]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, Matrix.transpose_apply, inducedMat_apply]
  ring

lemma injective_fderiv_of_comp (hG : ContDiffAt ℝ ∞ G (ψ y)) (hψ : ContDiffAt ℝ ∞ ψ y)
    (himm : Function.Injective (fderiv ℝ (G ∘ ψ) y)) : Function.Injective (fderiv ℝ ψ y) := by
  rw [fderiv_comp_plane hG hψ] at himm
  exact Function.Injective.of_comp (f := fderiv ℝ G (ψ y)) himm

lemma range_fderiv_comp (hG : ContDiffAt ℝ ∞ G (ψ y)) (hψ : ContDiffAt ℝ ∞ ψ y)
    (himm : Function.Injective (fderiv ℝ (G ∘ ψ) y)) :
    LinearMap.range (fderiv ℝ (G ∘ ψ) y).toLinearMap =
      LinearMap.range (fderiv ℝ G (ψ y)).toLinearMap := by
  have h1 : Function.Surjective (fderiv ℝ ψ y).toLinearMap :=
    LinearMap.injective_iff_surjective.1 (injective_fderiv_of_comp hG hψ himm)
  rw [fderiv_comp_plane hG hψ, ContinuousLinearMap.toLinearMap_comp]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 h1)

lemma normalHess_comp (hG : ContDiffAt ℝ ∞ G (ψ y)) (hψ : ContDiffAt ℝ ∞ ψ y)
    (himm : Function.Injective (fderiv ℝ (G ∘ ψ) y)) (i j : Fin 2) :
    normalHess (G ∘ ψ) i j y =
      ∑ a, ∑ b, (jac ψ y a i * jac ψ y b j) • normalHess G a b (ψ y) := by
  simp only [normalHess, range_fderiv_comp hG hψ himm]
  rw [fderiv_fderiv_comp hG hψ, map_add]
  have h1 : (LinearMap.range (fderiv ℝ G (ψ y)).toLinearMap)ᗮ.starProjection
      (fderiv ℝ G (ψ y) (fderiv ℝ (fderiv ℝ ψ) y (e i) (e j))) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero ⟨_, rfl⟩
  rw [h1, zero_add]
  conv_lhs => rw [eq_e_add_e (fderiv ℝ ψ y (e i)), eq_e_add_e (fderiv ℝ ψ y (e j))]
  simp only [map_add, map_smul, add_apply, smul_apply,
    Fin.sum_univ_two, smul_add, smul_smul, jac, Matrix.of_apply]
  module

lemma inv_conj {g J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J.det ≠ 0) :
    J * (J.transpose * g * J)⁻¹ * J.transpose = g⁻¹ := by
  have h1 : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv _ hJ.isUnit
  have h2 : (J.transpose)⁻¹ * J.transpose = 1 :=
    Matrix.nonsing_inv_mul _ (by rw [Matrix.det_transpose]; exact hJ.isUnit)
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, h1, Matrix.one_mul,
    Matrix.mul_assoc, h2, Matrix.mul_one]

/-- The mean curvature vector does not depend on the coordinates. -/
lemma meanVec_comp (hG : ContDiffAt ℝ ∞ G (ψ y)) (hψ : ContDiffAt ℝ ∞ ψ y)
    (himm : Function.Injective (fderiv ℝ (G ∘ ψ) y)) :
    meanVec (G ∘ ψ) y = meanVec G (ψ y) := by
  have hJ : (jac ψ y).det ≠ 0 := by
    intro h0
    have h1 := inducedMat_det_pos himm
    rw [inducedMat_comp hG hψ, Matrix.det_mul, h0, mul_zero] at h1
    exact lt_irrefl _ h1
  have h2 := inv_conj (g := inducedMat G (ψ y)) hJ
  rw [← inducedMat_comp hG hψ] at h2
  simp only [meanVec, normalHess_comp hG hψ himm, ← h2]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  module

end ChangeOfVariables

section Charts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {n : ℕ} {g : Met M} {f : M → E n} {φ φ' : OpenPartialHomeomorph M (E 2)}

omit [IsManifold (𝓡 2) ∞ M] in
lemma chart_mdifferentiable (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) :
    φ.MDifferentiable (𝓡 2) (𝓡 2) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩

omit [IsManifold (𝓡 2) ∞ M] in
lemma contDiffOn_read (hf : Smooth f) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) :
    ContDiffOn ℝ ∞ (f ∘ φ.symm) φ.target :=
  contMDiffOn_iff_contDiffOn.1
    (ContMDiff.comp_contMDiffOn hf (contMDiffOn_symm_of_mem_maximalAtlas hφ))

omit [IsManifold (𝓡 2) ∞ M] in
lemma fderiv_read (hf : Smooth f) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) (v : E 2) :
    fderiv ℝ (f ∘ φ.symm) x v = dmap f (φ.symm x) (mfderiv (𝓡 2) (𝓡 2) φ.symm x v) := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 n) f (φ.symm x) :=
    (hf (φ.symm x)).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp x h1 ((chart_mdifferentiable hφ).mdifferentiableAt_symm hx)
  have h3 := congrArg (fun L => L v) h2
  rw [mfderiv_eq_fderiv] at h3
  exact h3

lemma Iso.injective_dmap (hf : Iso g f) (p : M) : Function.Injective (dmap f p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  have h1 := g.pos p v hne
  rw [← hf.2 p v v, hv, inner_zero_left] at h1
  exact lt_irrefl _ h1

lemma injective_fderiv_read (hf : Iso g f) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) : Function.Injective (fderiv ℝ (f ∘ φ.symm) x) := by
  intro v w hvw
  rw [fderiv_read hf.1 hφ hx, fderiv_read hf.1 hφ hx] at hvw
  exact (chart_mdifferentiable hφ).symm.mfderiv_injective hx (hf.injective_dmap _ hvw)

lemma metMat_eq_inducedMat (hf : Iso g f) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) : metMat g φ x = inducedMat (f ∘ φ.symm) x := by
  ext i j
  rw [inducedMat_apply, pdv, pdv, fderiv_read hf.1 hφ hx, fderiv_read hf.1 hφ hx, hf.2]
  rfl

omit [IsManifold (𝓡 2) ∞ M] in
/-- Tangent vectors of the map, read in a chart. -/
lemma dmap_eq_fderiv_read (hf : Smooth f) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M}
    (hp : p ∈ φ.source) (v : TangentSpace (𝓡 2) p) :
    dmap f p v = fderiv ℝ (f ∘ φ.symm) (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p v) := by
  have h1 : f =ᶠ[𝓝 p] (f ∘ φ.symm) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hp] with q hq
    simp [φ.left_inv hq]
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 n) (f ∘ φ.symm) (φ p) :=
    (((contDiffOn_read hf hφ).contDiffAt
      (φ.open_target.mem_nhds (φ.map_source hp))).differentiableAt (by simp)).mdifferentiableAt
  have h3 := mfderiv_comp p h2 ((chart_mdifferentiable hφ).mdifferentiableAt hp)
  rw [dmap, h1.mfderiv_eq, h3, mfderiv_eq_fderiv]
  rfl

/-- The mean curvature vector is the same in all charts. -/
lemma meanVec_chart (hf : Iso g f) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hφ' : φ' ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M} (hp : p ∈ φ.source)
    (hp' : p ∈ φ'.source) :
    meanVec (f ∘ φ'.symm) (φ' p) = meanVec (f ∘ φ.symm) (φ p) := by
  have hy : φ' p ∈ φ'.target := φ'.map_source hp'
  have hinv : φ'.symm (φ' p) = p := φ'.left_inv hp'
  have hψp : (φ ∘ φ'.symm) (φ' p) = φ p := by simp [hinv]
  have hmem : ∀ᶠ z in 𝓝 (φ' p), φ'.symm z ∈ φ.source :=
    (φ'.continuousAt_symm hy).eventually (φ.open_source.mem_nhds (by rwa [hinv]))
  have h1 : f ∘ φ'.symm =ᶠ[𝓝 (φ' p)] (f ∘ φ.symm) ∘ (φ ∘ φ'.symm) := by
    filter_upwards [hmem] with z hz
    simp [φ.left_inv hz]
  have hψ : ContDiffAt ℝ ∞ (φ ∘ φ'.symm) (φ' p) := by
    refine contMDiffAt_iff_contDiffAt.1 ?_
    refine ContMDiffAt.comp (φ' p) ?_ (contMDiffAt_symm_of_mem_maximalAtlas hφ' hy)
    exact contMDiffAt_of_mem_maximalAtlas hφ (by rwa [hinv])
  have hG : ContDiffAt ℝ ∞ (f ∘ φ.symm) ((φ ∘ φ'.symm) (φ' p)) := by
    rw [hψp]
    exact (contDiffOn_read hf.1 hφ).contDiffAt (φ.open_target.mem_nhds (φ.map_source hp))
  have himm : Function.Injective (fderiv ℝ ((f ∘ φ.symm) ∘ (φ ∘ φ'.symm)) (φ' p)) := by
    rw [← h1.fderiv_eq]
    exact injective_fderiv_read hf hφ' hy
  rw [meanVec_congr h1, meanVec_comp hG hψ himm, hψp]

/-- The mean curvature field of a map on the surface. -/
noncomputable def meanField (f : M → E n) (p : M) : E n :=
  meanVec (f ∘ (chartAt (E 2) p).symm) (chartAt (E 2) p p)

lemma contMDiff_meanField (hf : Iso g f) : ContMDiff (𝓡 2) (𝓡 n) ∞ (meanField f) := by
  intro p
  have hφ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ (chartAt (E 2) p).source := mem_chart_source _ p
  have h1 : meanField f =ᶠ[𝓝 p]
      meanVec (f ∘ (chartAt (E 2) p).symm) ∘ chartAt (E 2) p := by
    filter_upwards [(chartAt (E 2) p).open_source.mem_nhds hp] with q hq
    exact meanVec_chart hf hφ (IsManifold.chart_mem_maximalAtlas q) hq (mem_chart_source _ q)
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
  have h2 : ContDiffAt ℝ ∞ (meanVec (f ∘ (chartAt (E 2) p).symm)) (chartAt (E 2) p p) :=
    contDiffAt_meanVec (chartAt (E 2) p).open_target (contDiffOn_read hf.1 hφ)
      (fun x hx => injective_fderiv_read hf hφ hx) ((chartAt (E 2) p).map_source hp)
  exact ContMDiffAt.comp p h2.contMDiffAt (contMDiffAt_of_mem_maximalAtlas hφ hp)

lemma inner_dmap_meanField (hf : Iso g f) (p : M) (v : TangentSpace (𝓡 2) p) :
    inner ℝ (dmap f p v) (meanField f p) = 0 := by
  rw [dmap_eq_fderiv_read hf.1 (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source _ p)]
  exact inner_fderiv_meanVec _

lemma meanField_ne_zero (hf : Iso g f) {p : M} (hK : 0 < gaussK g p) : meanField f p ≠ 0 := by
  have hφ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hx : chartAt (E 2) p p ∈ (chartAt (E 2) p).target := mem_chart_target _ p
  have ho := (chartAt (E 2) p).open_target
  have hG := contDiffOn_read hf.1 hφ
  have himm := fun x hx => injective_fderiv_read (x := x) hf hφ hx
  have h1 : metMat g (chartAt (E 2) p) =ᶠ[𝓝 (chartAt (E 2) p p)]
      inducedMat (f ∘ (chartAt (E 2) p).symm) := by
    filter_upwards [ho.mem_nhds hx] with x hx using metMat_eq_inducedMat hf hφ hx
  rw [gaussK, curvLocal_congr h1] at hK
  refine meanVec_ne_zero (himm _ hx) ?_ (normalHess_symm (hG.contDiffAt (ho.mem_nhds hx)) 1 0)
  rw [← gauss_formula ho hG himm hx]
  exact mul_pos hK (inducedMat_det_pos (himm _ hx))

end Charts

/-- An isometric immersion in `ℝ⁴` of a surface with positive curvature has normal Euler number
zero. The mean curvature field has no zeros. -/
theorem hasNormalEuler_zero_of_gaussK_pos {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold (𝓡 2) ∞ M] {g : Met M} {f : M → E 4} (hf : Iso g f) (hK : ∀ p, 0 < gaussK g p) :
    HasNormalEuler f 0 := by
  have h0 : ∀ p, meanField f p ≠ 0 := fun p => meanField_ne_zero hf (hK p)
  have hempty : {p | meanField f p = 0} = ∅ := by
    ext p
    simp [h0 p]
  refine ⟨meanField f, ⟨(contMDiff_meanField hf).contMDiffOn, fun p _ v =>
    inner_dmap_meanField hf p v⟩, ?_, fun p hp => absurd hp (h0 p), ?_⟩
  · rw [hempty]
    exact finite_empty
  · rw [hempty]
    simp

end SurfaceEmbedding
