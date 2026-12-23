-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CrossingControl.Frames
public import SurfaceEmbedding.Proofs.LocalCore.Glue

@[expose] public section

/-!
# The normal field at a centre

On the coordinate ball the map is `y + A Φ`. The field `τ = A B_Φ(rot x, rot x)` is a smooth normal field.
The tests for the second form of `Φ` pass to the map on the surface, since `A` keeps inner products.
-/

namespace SurfaceEmbedding.LocalCore

open Set Topology Manifold Filter Paper Asymptotics CrossingControl
open scoped Manifold ContDiff

universe u

section Plane

/-- The tests for the second form of a map of the plane on the ball of radius `a`. -/
structure Tests (κ s θ a : ℝ) (Φ : E 2 → E 4) : Prop where
  smooth : ContDiff ℝ ∞ Φ
  inj : ∀ x, Function.Injective (fderiv ℝ Φ x)
  deriv_zero : ∀ v, fderiv ℝ Φ 0 v = incl v
  nonzero : ∀ x ∈ Metric.ball (0 : E 2) a, ∃ v w : E 2, secondForm Φ x v w ≠ 0
  ang : ∀ x ∈ Metric.ball (0 : E 2) a, x ≠ 0 → secondForm Φ x (rot x) (rot x) ≠ 0 ∧
    ∀ v w : E 2, v ≠ 0 → w ≠ 0 → NearAngular θ x v → NearAngular θ x w →
      0 < inner ℝ (secondForm Φ x v v) (secondForm Φ x (rot x) (rot x)) ∧ 0 < crossTest Φ x v w
  quad : (fun x : E 2 => secondForm Φ x (rot x) (rot x) -
    WithLp.toLp 2 ![0, 0, κ * (x 1 ^ 2 - x 0 ^ 2), -(2 * κ * s * (x 0 * x 1))]) =o[𝓝 0] fun x => ‖x‖ ^ 2

/-- A map of the plane whose projected derivative has positive symmetric part is an immersion. -/
lemma injective_of_firstTwo {Φ : E 2 → E 4}
    (h : ∀ x v : E 2, v ≠ 0 → 0 < inner ℝ v (firstTwo (fderiv ℝ Φ x v))) (x : E 2) :
    Function.Injective (fderiv ℝ Φ x) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  have h1 := h x v hne
  have h2 : firstTwo (0 : E 4) = 0 := by ext i; fin_cases i <;> simp [firstTwo]
  rw [hv, h2, inner_zero_right] at h1
  exact lt_irrefl _ h1

/-- The tests hold for a map that agrees with `J` on a ball. -/
lemma tests_congr {κ s θ a : ℝ} {J Φ : E 2 → E 4} (ha : 0 < a) (hΦ : ContDiff ℝ ∞ Φ)
    (hinj : ∀ x, Function.Injective (fderiv ℝ Φ x)) (hJ : ∀ v, fderiv ℝ J 0 v = incl v)
    (heq : ∀ x ∈ Metric.ball (0 : E 2) a, Φ x = J x)
    (h1 : ∀ x ∈ Metric.ball (0 : E 2) a, ∃ v w : E 2, secondForm J x v w ≠ 0)
    (h2 : ∀ x ∈ Metric.ball (0 : E 2) a, x ≠ 0 → secondForm J x (rot x) (rot x) ≠ 0 ∧
      ∀ v w : E 2, v ≠ 0 → w ≠ 0 → NearAngular θ x v → NearAngular θ x w →
        0 < inner ℝ (secondForm J x v v) (secondForm J x (rot x) (rot x)) ∧ 0 < crossTest J x v w)
    (h3 : (fun x : E 2 => secondForm J x (rot x) (rot x) -
      WithLp.toLp 2 ![0, 0, κ * (x 1 ^ 2 - x 0 ^ 2), -(2 * κ * s * (x 0 * x 1))]) =o[𝓝 0]
        fun x => ‖x‖ ^ 2) : Tests κ s θ a Φ := by
  have hg : ∀ x ∈ Metric.ball (0 : E 2) a, Φ =ᶠ[𝓝 x] J := fun x hx => by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz using heq z hz
  have hs : ∀ x ∈ Metric.ball (0 : E 2) a, secondForm Φ x = secondForm J x := fun x hx =>
    CoreAssembly.secondForm_congr (hg x hx)
  refine ⟨hΦ, hinj, fun v => ?_, fun x hx => ?_, fun x hx hx0 => ?_, ?_⟩
  · rw [(hg 0 (Metric.mem_ball_self ha)).fderiv_eq, hJ]
  · rw [hs x hx]
    exact h1 x hx
  · rw [hs x hx]
    refine ⟨(h2 x hx hx0).1, fun v w hv hw hv' hw' => ?_⟩
    rw [CoreAssembly.crossTest_congr (hg x hx)]
    exact (h2 x hx hx0).2 v w hv hw hv' hw'
  · refine h3.congr' ?_ EventuallyEq.rfl
    filter_upwards [Metric.ball_mem_nhds (0 : E 2) ha] with x hx
    rw [hs x hx]

variable {Φ : E 2 → E 4}

lemma imm_plane (h : ContDiff ℝ ∞ Φ) (hinj : ∀ x, Function.Injective (fderiv ℝ Φ x)) : Imm Φ := by
  refine ⟨h.contMDiff, fun x => ?_⟩
  rw [dmap, mfderiv_eq_fderiv]
  exact hinj x

/-- The second form of a map of the plane, with the normal parts of the second derivatives. -/
lemma secondForm_plane (h : ContDiff ℝ ∞ Φ) (hinj : ∀ x, Function.Injective (fderiv ℝ Φ x))
    (x v w : E 2) : secondForm Φ x v w = form (normalHess Φ 0 0 x) (normalHess Φ 0 1 x)
      (normalHess Φ 1 1 x) (v 0) (v 1) (w 0) (w 1) := by
  have hm : OpenPartialHomeomorph.refl (E 2) ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (E 2) := by
    have h1 := IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) (n := ∞) x
    rwa [chartAt_self_eq] at h1
  have h2 : ∀ v : E 2, dchart (OpenPartialHomeomorph.refl (E 2)) x v = v := fun v => by
    have h3 : mfderiv (𝓡 2) (𝓡 2) (OpenPartialHomeomorph.refl (E 2)) x = fderiv ℝ id x :=
      mfderiv_eq_fderiv
    have h4 := congrArg (fun L => L v) h3
    rw [fderiv_id] at h4
    exact h4
  have h5 := secondForm_eq_form (imm_plane h hinj) hm (mem_univ x) v w
  rw [h2 v, h2 w] at h5
  exact h5

lemma contDiff_rot : ContDiff ℝ ∞ rot := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff

/-- The pure second form on the angular field is smooth. -/
lemma contDiff_angular (h : ContDiff ℝ ∞ Φ) (hinj : ∀ x, Function.Injective (fderiv ℝ Φ x)) :
    ContDiff ℝ ∞ fun x => secondForm Φ x (rot x) (rot x) := by
  simp only [secondForm_plane h hinj, form]
  have h1 : ∀ i j, ContDiff ℝ ∞ (normalHess Φ i j) := fun i j =>
    contDiff_iff_contDiffAt.2 fun x =>
      contDiffAt_normalHess isOpen_univ h.contDiffOn (fun x _ => hinj x) (mem_univ x) i j
  have h2 : ∀ i, ContDiff ℝ ∞ fun x => rot x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_rot
  exact ((((h2 0).mul (h2 0)).smul (h1 0 0)).add
    ((((h2 0).mul (h2 1)).add ((h2 1).mul (h2 0))).smul (h1 0 1))).add
    (((h2 1).mul (h2 1)).smul (h1 1 1))

end Plane

section Isometry

lemma crossVal_isometry (A : E 4 ≃ₗᵢ[ℝ] E 4) (X Y Z : E 4) :
    crossVal (A X) (A Y) (A Z) = crossVal X Y Z := by
  simp only [crossVal, A.norm_map, A.inner_map_map, ← map_smul, ← map_sub]

/-- The rows `A e₀, …, A e₃` have the determinant of `A`. -/
lemma det_rows (A : E 4 ≃ₗᵢ[ℝ] E 4) :
    Matrix.det (Matrix.of fun i j : Fin 4 => (A (EuclideanSpace.single i 1)) j) =
      LinearMap.det (A.toLinearEquiv : E 4 →ₗ[ℝ] E 4) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, ← Matrix.det_transpose]
  congr 1

end Isometry

section Surface

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]
  {φ : OpenPartialHomeomorph M (E 2)} {F : M → E 4} {y : E 4} {A : E 4 ≃ₗᵢ[ℝ] E 4}
  {Φ : E 2 → E 4} {κ s θ a : ℝ}

/-- The normal field of the angular direction, with leading coefficient one at the centre. -/
noncomputable def tau (κ : ℝ) (φ : OpenPartialHomeomorph M (E 2)) (A : E 4 ≃ₗᵢ[ℝ] E 4)
    (Φ : E 2 → E 4) (q : M) : E 4 := κ⁻¹ • A (secondForm Φ (φ q) (rot (φ q)) (rot (φ q)))

variable [IsManifold (𝓡 2) ∞ M] (htra : SecondFormTransfer.{u}) (hF : Reads φ F y A Φ a)
  (hT : Tests κ s θ a Φ)
include htra hF hT

/-- The second form of the map on the surface. -/
lemma secondForm_read {q : M} (hq : q ∈ φ.symm '' Metric.ball 0 a) (v w : E 2) :
    secondForm F q v w = A (secondForm Φ (φ q) (dchart φ q v) (dchart φ q w)) :=
  htra M F φ (Metric.ball 0 a) Φ A y hF.mem Metric.isOpen_ball hF.sub hT.smooth.contDiffOn
    (fun x _ => hT.inj x) hF.eq q hq v w

omit [IsManifold (𝓡 2) ∞ M] htra hT in
lemma mem_source {q : M} (hq : q ∈ φ.symm '' Metric.ball 0 a) : q ∈ φ.source ∧
    φ q ∈ Metric.ball (0 : E 2) a := by
  obtain ⟨x, hx, rfl⟩ := hq
  rw [φ.right_inv (hF.sub hx)]
  exact ⟨φ.map_target (hF.sub hx), hx⟩

omit htra hT in
/-- Every vector of the plane is the image of a tangent vector. -/
lemma exists_dchart {q : M} (hq : q ∈ φ.symm '' Metric.ball 0 a) (w : E 2) :
    ∃ v : E 2, dchart φ q v = w :=
  (mdifferentiable_of_mem hF.mem).mfderiv_surjective (mem_source hF hq).1 w

/-- The field `τ` is a multiple of a value of the second form. -/
lemma tau_eq {q : M} (hq : q ∈ φ.symm '' Metric.ball 0 a) :
    ∃ v : E 2, tau κ φ A Φ q = κ⁻¹ • secondForm F q v v := by
  obtain ⟨v, hv⟩ := exists_dchart hF hq (rot (φ q))
  exact ⟨v, by rw [secondForm_read htra hF hT hq, hv, tau]⟩

theorem isNormalOn_tau : IsNormalOn F (tau κ φ A Φ) (φ.symm '' Metric.ball 0 a) := by
  refine ⟨fun q hq => ContMDiffAt.contMDiffWithinAt ?_, fun q hq v => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun x => κ⁻¹ • A (secondForm Φ x (rot x) (rot x)) :=
      (κ⁻¹ • (A.toContinuousLinearEquiv : E 4 →L[ℝ] E 4)).contDiff.comp
        (contDiff_angular hT.smooth hT.inj)
    exact ContMDiffAt.comp q (g := fun x => κ⁻¹ • A (secondForm Φ x (rot x) (rot x)))
      h1.contDiffAt.contMDiffAt (contMDiffAt_of_mem_maximalAtlas hF.mem (mem_source hF hq).1)
  · obtain ⟨w, hw⟩ := tau_eq htra hF hT hq
    rw [hw, real_inner_smul_right, mem_normalSpace.1 (secondForm_mem F q w w) v, mul_zero]

omit [IsManifold (𝓡 2) ∞ M] htra in
theorem tau_ne_zero (hκ : 0 < κ) {q : M} (hq : q ∈ φ.symm '' Metric.ball 0 a) (h0 : φ q ≠ 0) :
    tau κ φ A Φ q ≠ 0 := by
  have h1 := (hT.ang (φ q) (mem_source hF hq).2 h0).1
  exact smul_ne_zero (inv_ne_zero hκ.ne') fun h => h1 ((map_eq_zero_iff A A.injective).1 h)

theorem nonzeroOn : NonzeroOn F (φ.symm '' Metric.ball 0 a) := by
  intro q hq
  obtain ⟨v, w, h1⟩ := hT.nonzero (φ q) (mem_source hF hq).2
  obtain ⟨v', hv⟩ := exists_dchart hF hq v
  obtain ⟨w', hw⟩ := exists_dchart hF hq w
  refine ⟨v', w', ?_⟩
  rw [secondForm_read htra hF hT hq, hv, hw]
  exact fun h => h1 ((map_eq_zero_iff A A.injective).1 h)

/-- The tests on the surface for two almost angular directions. -/
theorem tests_read (hκ : 0 < κ) {q : M} (hq : q ∈ φ.symm '' Metric.ball 0 a) (h0 : φ q ≠ 0) {v w : E 2}
    (hv : v ≠ 0) (hw : w ≠ 0) (hv' : NearAngular θ (φ q) (dchart φ q v))
    (hw' : NearAngular θ (φ q) (dchart φ q w)) :
    0 < inner ℝ (secondForm F q v v) (tau κ φ A Φ q) ∧ 0 < crossTest F q v w := by
  obtain ⟨hs, hx⟩ := mem_source hF hq
  have hne : ∀ v : E 2, v ≠ 0 → dchart φ q v ≠ 0 := fun v hv h1 =>
    hv ((mdifferentiable_of_mem hF.mem).mfderiv_injective hs (h1.trans (map_zero _).symm))
  have h2 := (hT.ang (φ q) hx h0).2 _ _ (hne v hv) (hne w hw) hv' hw'
  refine ⟨?_, ?_⟩
  · rw [secondForm_read htra hF hT hq, tau, real_inner_smul_right, A.inner_map_map]
    exact mul_pos (inv_pos.2 hκ) h2.1
  · rw [crossTest_eq, secondForm_read htra hF hT hq, secondForm_read htra hF hT hq,
      secondForm_read htra hF hT hq, crossVal_isometry, ← crossTest_eq]
    exact h2.2

omit [IsManifold (𝓡 2) ∞ M] htra in
/-- The quadratic zero at the centre. -/
theorem quadZero_tau {p : M} (hp : p ∈ φ.source) (h0 : φ p = 0) (ha : 0 < a) (hκ : 0 < κ)
    (hdet : LinearMap.det (A.toLinearEquiv : E 4 →ₗ[ℝ] E 4) = 1) : QuadZero F (tau κ φ A Φ) p s := by
  have hmem : (0 : E 2) ∈ Metric.ball (0 : E 2) a := Metric.mem_ball_self ha
  have hd : ∀ v, fderiv ℝ (F ∘ φ.symm) 0 v = A (incl v) := fun v => by
    rw [hF.fderiv_eq hmem, hT.deriv_zero]
  have hn : ∀ i : Fin 4, (∀ v : E 2, incl v i = 0) →
      A (EuclideanSpace.single i 1) ∈ normalSpace F p := fun i hi => by
    refine mem_normalSpace.2 fun v => ?_
    have h1 : dmap F p v = A (incl (mfderiv (𝓡 2) (𝓡 2) φ p v)) :=
      (dmap_eq_fderiv_read hF.smooth hF.mem hp v).trans (by rw [h0]; exact hd _)
    have h2 : ∀ w : E 2, inner ℝ (incl w) (EuclideanSpace.single i (1 : ℝ)) = 0 := fun w => by
      rw [EuclideanSpace.inner_single_right, hi]
      simp
    rw [h1, A.inner_map_map]
    exact h2 _
  refine ⟨φ, hF.mem, hp, h0, 1, one_pos, A (EuclideanSpace.single 2 1), A (EuclideanSpace.single 3 1),
    hn 2 fun v => by simp [incl], hn 3 fun v => by simp [incl], by simp [A.norm_map],
    by simp [A.norm_map], ?_, ?_, ?_⟩
  · rw [A.inner_map_map]
    simp [EuclideanSpace.inner_single_right]
  · have h1 : (Matrix.of fun i j : Fin 4 => (![fderiv ℝ (F ∘ φ.symm) 0 (e 0),
        fderiv ℝ (F ∘ φ.symm) 0 (e 1), A (EuclideanSpace.single 2 1),
        A (EuclideanSpace.single 3 1)] i) j) =
        Matrix.of fun i j : Fin 4 => (A (EuclideanSpace.single i 1)) j := by
      have e0 : incl (e 0) = EuclideanSpace.single 0 1 := by
        ext i; fin_cases i <;> simp [incl, e]
      have e1 : incl (e 1) = EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp [incl, e]
      ext i j
      rw [hd, hd, e0, e1]
      fin_cases i <;> rfl
    rw [h1, det_rows, hdet]
    exact one_pos
  · have h2 : ∀ x : E 2, x ∈ Metric.ball (0 : E 2) a →
        κ⁻¹ • A (secondForm Φ x (rot x) (rot x) -
          WithLp.toLp 2 ![0, 0, κ * (x 1 ^ 2 - x 0 ^ 2), -(2 * κ * s * (x 0 * x 1))]) =
        tau κ φ A Φ (φ.symm x) - ((x 1 ^ 2 - x 0 ^ 2) • A (EuclideanSpace.single 2 1) -
          (2 * s * (x 0 * x 1)) • A (EuclideanSpace.single 3 1)) := fun x hx => by
      have h3 : (WithLp.toLp 2 ![0, 0, κ * (x 1 ^ 2 - x 0 ^ 2), -(2 * κ * s * (x 0 * x 1))] : E 4) =
          κ • ((x 1 ^ 2 - x 0 ^ 2) • EuclideanSpace.single 2 1 -
            (2 * s * (x 0 * x 1)) • EuclideanSpace.single 3 1) := by
        ext i
        fin_cases i <;> simp
        ring
      rw [h3, map_sub, map_smul, smul_sub, inv_smul_smul₀ hκ.ne', map_sub, map_smul, map_smul, tau,
        φ.right_inv (hF.sub hx)]
    simp only [one_smul]
    refine IsLittleO.congr' ?_ (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : E 2) ha) h2)
      EventuallyEq.rfl
    refine IsLittleO.const_smul_left (IsLittleO.of_norm_left ?_) κ⁻¹
    simp only [A.norm_map]
    exact hT.quad.norm_left

end Surface

end SurfaceEmbedding.LocalCore
