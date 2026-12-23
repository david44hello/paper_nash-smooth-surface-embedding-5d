-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.EulerInvariant

@[expose] public section

/-!
# A finite-dimensional family of maps with free values and derivatives at two points

Let `e : M → ℝⁿ` be an embedding of a closed surface. The maps `p ↦ a x x x` with `x = (e p, 1)` and
a trilinear map `a` with values in `ℝ⁴` are the cubic polynomials on `ℝⁿ`, restricted to `M`. At two
different points the difference of the values and one difference of derivatives take all values.
-/

namespace SurfaceEmbedding.EulerEven

open Set Topology Filter Manifold Module
open scoped ContDiff Manifold

section Cubic

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {k : ℕ} (P : E k →L[ℝ] V →L[ℝ] V →L[ℝ] W)

/-- The value `P (a x) x x` of a cubic form, as a linear function of the form. The map `P` describes
the bilinear maps by Euclidean coordinates. -/
noncomputable def cubic (x : V) : (V →L[ℝ] E k) →L[ℝ] W :=
  (ContinuousLinearMap.apply ℝ W x).comp ((ContinuousLinearMap.apply ℝ (V →L[ℝ] W) x).comp
    (P.comp (ContinuousLinearMap.apply ℝ (E k) x)))

theorem cubic_apply (x : V) (a : V →L[ℝ] E k) : cubic P x a = P (a x) x x := rfl

theorem contDiff_cubic [FiniteDimensional ℝ V] : ContDiff ℝ ∞ (cubic P) :=
  contDiff_clm_apply_iff.2 fun a =>
    ((P.contDiff.comp a.contDiff).clm_apply contDiff_id).clm_apply contDiff_id

theorem hasFDerivAt_comp₃ {S Y : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Q : E k →L[ℝ] S) (a : V →L[ℝ] E k) {g : Y → V}
    {g' : Y →L[ℝ] V} {y : Y} (h : HasFDerivAt g g' y) :
    HasFDerivAt (fun y => Q (a (g y))) (Q.comp (a.comp g')) y :=
  Q.hasFDerivAt.comp y (a.hasFDerivAt.comp y h)

theorem hasFDerivAt_apply₂ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : Y → V}
    {g' : Y →L[ℝ] V} {y : Y} {c : Y → V →L[ℝ] V →L[ℝ] W} {c' : Y →L[ℝ] V →L[ℝ] V →L[ℝ] W}
    (hc : HasFDerivAt c c' y) (h : HasFDerivAt g g' y) : HasFDerivAt (fun y => c y (g y) (g y))
      ((c y (g y)).comp g' + ((c y).comp g' + c'.flip (g y)).flip (g y)) y := by
  have h1 : HasFDerivAt (fun y => c y (g y)) ((c y).comp g' + c'.flip (g y)) y := hc.clm_apply h
  exact h1.clm_apply h

/-- The derivative of the values of a cubic form along a map. -/
theorem fderiv_cubic [FiniteDimensional ℝ V] {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : Y → V} {y : Y} (hg : DifferentiableAt ℝ g y) (v : Y)
    (a : V →L[ℝ] E k) : fderiv ℝ (fun y => cubic P (g y)) y v a =
      P (a (fderiv ℝ g y v)) (g y) (g y) + P (a (g y)) (fderiv ℝ g y v) (g y) +
        P (a (g y)) (g y) (fderiv ℝ g y v) := by
  have h1 : DifferentiableAt ℝ (fun y => cubic P (g y)) y :=
    ((contDiff_cubic P).contDiffAt.differentiableAt (by simp)).comp y hg
  have h2 := (h1.hasFDerivAt.clm_apply (hasFDerivAt_const a y)).fderiv
  have h3 := hg.hasFDerivAt
  have h6 : HasFDerivAt (fun y => P (a (g y))) (P.comp (a.comp (fderiv ℝ g y))) y :=
    hasFDerivAt_comp₃ (S := V →L[ℝ] V →L[ℝ] W) P a h3
  have h4 := (hasFDerivAt_apply₂ h6 h3).fderiv
  have h5 := congrArg (fun S => S v) (h2.symm.trans h4)
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    _root_.zero_apply, map_zero, zero_add] at h5
  rw [h5]
  abel

variable {P}

/-- Free values and derivatives at `x`, with zero values and derivatives at `x'`. -/
theorem exists_tri (hP : Function.Surjective P) {x x' u : V} {α β : V →L[ℝ] ℝ} (h1 : α x = 1)
    (h2 : α x' = 0) (h3 : β x = 0) (h4 : β u = 1) (z₁ z₂ : W) :
    ∃ a : V →L[ℝ] E k, P (a x) x x - P (a x') x' x' = z₁ ∧
      ∀ u', (P (a u) x x + P (a x) u x + P (a x) x u) -
        (P (a u') x' x' + P (a x') u' x' + P (a x') x' u') = z₂ := by
  obtain ⟨b₁, hb₁⟩ := hP (α.smulRight (α.smulRight z₁))
  obtain ⟨b₂, hb₂⟩ := hP (α.smulRight (α.smulRight (z₂ - (3 * α u) • z₁)))
  have h5 : ∀ y y' y'' : V, P ((α.smulRight b₁ + β.smulRight b₂) y) y' y'' =
      α y • α y' • α y'' • z₁ + β y • α y' • α y'' • (z₂ - (3 * α u) • z₁) := by
    intro y y' y''
    simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul, hb₁, hb₂,
      _root_.smul_apply]
  refine ⟨α.smulRight b₁ + β.smulRight b₂, ?_, fun u' => ?_⟩
  · simp only [h5, h1, h2, h3, zero_smul, smul_zero, add_zero, one_smul, sub_zero]
  · simp only [h5, h1, h2, h3, h4, zero_smul, smul_zero, add_zero, one_smul, sub_zero]
    module

/-- Free derivatives at `x`. -/
theorem exists_tri_deriv (hP : Function.Surjective P) {x u : V} {α β : V →L[ℝ] ℝ} (h1 : α x = 1)
    (h3 : β x = 0) (h4 : β u = 1) (z : W) :
    ∃ a : V →L[ℝ] E k, P (a u) x x + P (a x) u x + P (a x) x u = z := by
  obtain ⟨b, hb⟩ := hP (α.smulRight (α.smulRight z))
  refine ⟨β.smulRight b, ?_⟩
  simp only [ContinuousLinearMap.smulRight_apply, hb, h1, h3, h4, map_zero, _root_.zero_apply,
    zero_smul, add_zero, one_smul]

end Cubic

/-- Euclidean coordinates on the spaces of forms. -/
theorem exists_coordinates (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    ∃ (k m : ℕ) (P : E k →L[ℝ] V →L[ℝ] V →L[ℝ] W) (J : E m →L[ℝ] V →L[ℝ] E k),
      Function.Surjective P ∧ Function.Surjective J :=
  ⟨finrank ℝ (V →L[ℝ] V →L[ℝ] W), finrank ℝ (V →L[ℝ] E (finrank ℝ (V →L[ℝ] V →L[ℝ] W))),
    LinearMap.toContinuousLinearMap
      (LinearEquiv.ofFinrankEq _ _ finrank_euclideanSpace_fin).toLinearMap,
    LinearMap.toContinuousLinearMap
      (LinearEquiv.ofFinrankEq _ _ finrank_euclideanSpace_fin).toLinearMap,
    LinearEquiv.surjective _, LinearEquiv.surjective _⟩

section Forms

variable {n : ℕ}

/-- The affine function `x ↦ ⟨x - y, u⟩ / |u|²` on `ℝⁿ`, as a linear form on `ℝⁿ × ℝ`. -/
noncomputable def aff (y u : E n) : E n × ℝ →L[ℝ] ℝ :=
  (‖u‖ ^ 2)⁻¹ • ((innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ (E n) ℝ) -
    (inner ℝ u y) • ContinuousLinearMap.snd ℝ (E n) ℝ)

theorem aff_apply (y u x : E n) (s : ℝ) :
    aff y u (x, s) = (‖u‖ ^ 2)⁻¹ * (inner ℝ u x - inner ℝ u y * s) := by
  simp [aff]

theorem aff_self (y u : E n) : aff y u (y, 1) = 0 := by simp [aff_apply]

theorem aff_sub {y u x : E n} (hu : u ≠ 0) (h : x - y = u) : aff y u (x, 1) = 1 := by
  rw [aff_apply, mul_one, ← inner_sub_right, h, real_inner_self_eq_norm_sq]
  exact inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hu))

theorem aff_dir {y u : E n} (hu : u ≠ 0) : aff y u (u, 0) = 1 := by
  rw [aff_apply, mul_zero, sub_zero, real_inner_self_eq_norm_sq]
  exact inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hu))

end Forms

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The derivatives of `K` and the differences of its values are onto. -/
structure Rich {m : ℕ} (K : M → E m →L[ℝ] E 4) : Prop where
  smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E m →L[ℝ] E 4) ∞ K
  tangent : ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, ∀ y ∈ φ.target, ∀ v ≠ 0, ∀ z, ∃ a,
    fderiv ℝ (K ∘ φ.symm) y v a = z
  pair : ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, ∀ ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M,
    ∀ y ∈ φ.target, ∀ y' ∈ ψ.target, φ.symm y ≠ ψ.symm y' → ∀ v v' : E 2, (v, v') ≠ 0 →
      ∀ z₁ z₂, ∃ a, K (φ.symm y) a - K (ψ.symm y') a = z₁ ∧
        fderiv ℝ (K ∘ φ.symm) y v a - fderiv ℝ (K ∘ ψ.symm) y' v' a = z₂

/-- A closed surface has a finite-dimensional rich family. -/
theorem exists_rich [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M] :
    ∃ (m : ℕ) (K : M → E m →L[ℝ] E 4), Rich K := by
  obtain ⟨n, f, hf, hfe, hfi⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := M)
  have hf' : Smooth f := hf
  have hfi' : ∀ p, Function.Injective (dmap f p) := hfi
  obtain ⟨k, m, P, J, hP, hJ⟩ := exists_coordinates (E n × ℝ) (E 4)
  let K : M → E m →L[ℝ] E 4 := fun p => (cubic P (f p, 1)).comp J
  -- the derivative in a chart
  have hg : ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, ∀ y ∈ φ.target,
      HasFDerivAt (fun y => ((f (φ.symm y), 1) : E n × ℝ))
        ((fderiv ℝ (f ∘ φ.symm) y).prod 0) y := fun φ hφ y hy =>
    (Oblique.differentiableAt_read hf' hφ hy).hasFDerivAt.prodMk (hasFDerivAt_const 1 y)
  have hK : ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, ∀ y ∈ φ.target, ∀ v a,
      fderiv ℝ (K ∘ φ.symm) y v a =
        P (J a (fderiv ℝ (f ∘ φ.symm) y v, 0)) (f (φ.symm y), 1) (f (φ.symm y), 1) +
        P (J a (f (φ.symm y), 1)) (fderiv ℝ (f ∘ φ.symm) y v, 0) (f (φ.symm y), 1) +
        P (J a (f (φ.symm y), 1)) (f (φ.symm y), 1) (fderiv ℝ (f ∘ φ.symm) y v, 0) := by
    intro φ hφ y hy v a
    have h1 := fderiv_cubic P (hg φ hφ y hy).differentiableAt v (J a)
    rw [(hg φ hφ y hy).fderiv] at h1
    have h2 : DifferentiableAt ℝ (fun y => cubic P (f (φ.symm y), 1)) y :=
      ((contDiff_cubic P).contDiffAt.differentiableAt (by simp)).comp y
        (hg φ hφ y hy).differentiableAt
    have h3 : HasFDerivAt (K ∘ φ.symm) _ y :=
      h2.hasFDerivAt.clm_comp (hasFDerivAt_const J y)
    rw [h3.fderiv]
    refine Eq.trans ?_ h1
    simp
  have hinj : ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, ∀ y ∈ φ.target, ∀ v ≠ 0,
      fderiv ℝ (f ∘ φ.symm) y v ≠ 0 := by
    intro φ hφ y hy v hv h
    rw [Oblique.fderiv_read_apply hf' hφ hy] at h
    have h1 := hfi' _ (h.trans (map_zero _).symm)
    exact hv ((chart_mdifferentiable hφ).symm.mfderiv_injective hy (h1.trans (map_zero _).symm))
  have key : ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, ∀ ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M,
      ∀ y ∈ φ.target, ∀ y' ∈ ψ.target, φ.symm y ≠ ψ.symm y' → ∀ v v' : E 2, v ≠ 0 →
      ∀ z₁ z₂, ∃ a, K (φ.symm y) a - K (ψ.symm y') a = z₁ ∧
        fderiv ℝ (K ∘ φ.symm) y v a - fderiv ℝ (K ∘ ψ.symm) y' v' a = z₂ := by
    intro φ hφ ψ hψ y hy y' hy' hne v v' hv z₁ z₂
    have h1 : f (φ.symm y) - f (ψ.symm y') ≠ 0 := sub_ne_zero.2 fun h => hne (hfe.injective h)
    have h2 := hinj φ hφ y hy v hv
    obtain ⟨b, h3, h4⟩ := exists_tri hP (aff_sub h1 rfl) (aff_self (f (ψ.symm y')) _)
      (aff_self (f (φ.symm y)) _) (aff_dir (y := f (φ.symm y)) h2) z₁ z₂
    obtain ⟨a, rfl⟩ := hJ b
    refine ⟨a, h3, ?_⟩
    rw [hK φ hφ y hy, hK ψ hψ y' hy']
    exact h4 _
  refine ⟨m, K, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun x : E n => (cubic P (x, 1)).comp J :=
      ((contDiff_cubic P).comp (contDiff_id.prodMk contDiff_const)).clm_comp contDiff_const
    exact h1.contMDiff.comp hf
  · intro φ hφ y hy v hv z
    have h2 := hinj φ hφ y hy v hv
    obtain ⟨b, hb⟩ := exists_tri_deriv hP (x := (f (φ.symm y), 1)) (u := (_, 0))
      (α := ContinuousLinearMap.snd ℝ (E n) ℝ) rfl (aff_self (f (φ.symm y)) _) (aff_dir h2) z
    obtain ⟨a, rfl⟩ := hJ b
    exact ⟨a, (hK φ hφ y hy v a).trans hb⟩
  · intro φ hφ ψ hψ y hy y' hy' hne v v' hvv z₁ z₂
    by_cases hv : v = 0
    · have hv' : v' ≠ 0 := fun h => hvv (by rw [hv, h]; rfl)
      obtain ⟨a, h1, h2⟩ := key ψ hψ φ hφ y' hy' y hy hne.symm v' v hv' (-z₁) (-z₂)
      exact ⟨a, by rw [← neg_sub, h1, neg_neg], by rw [← neg_sub, h2, neg_neg]⟩
    · exact key φ hφ ψ hψ y hy y' hy' hne v v' hv z₁ z₂

end SurfaceEmbedding.EulerEven
