-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.ProjectivePlane.Charts
public import SurfaceEmbedding.Proofs.ProjectivePlane.Curvature

@[expose] public section

/-!
# The Veronese map

The map `z ↦ z ⊗ z` of the unit sphere descends to an injective map of the projective plane. It
multiplies the round metric by `2`.
-/

namespace SurfaceEmbedding.ProjPlane

open Set Topology Manifold Filter
open scoped Manifold ContDiff

/-- The space of `3 × 3` matrices with the Euclidean inner product. -/
abbrev E33 := EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- The map `z ↦ z ⊗ z`. -/
noncomputable def ver (z : E 3) : E33 := WithLp.toLp 2 fun k => z k.1 * z k.2

theorem inner_ver (z w : E 3) : inner ℝ (ver z) (ver w) = inner ℝ z w ^ 2 := by
  simp only [ver, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial]
  ring

theorem ver_neg (z : E 3) : ver (-z) = ver z := by
  ext k
  simp [ver]

theorem contDiff_ver : ContDiff ℝ ∞ ver := by
  refine contDiff_euclidean.2 fun k => ?_
  exact (contDiff_euclidean.1 contDiff_id k.1).mul (contDiff_euclidean.1 contDiff_id k.2)

/-- The Veronese map of the projective plane. -/
noncomputable def verRP : RP2 → E33 := Quotient.lift (fun z : S2 => ver z) (by
  rintro z w (h | h)
  · rw [h]
  · rw [h, coe_neg_sphere, ver_neg])

theorem verRP_mk (z : S2) : verRP (mk z) = ver z := rfl

theorem injective_verRP : Function.Injective verRP := by
  intro p q h
  obtain ⟨z, rfl⟩ := surjective_mk p
  obtain ⟨w, rfl⟩ := surjective_mk q
  have h1 : inner ℝ (z : E 3) (w : E 3) ^ 2 = 1 := by
    rw [← inner_ver, ← verRP_mk z, h, verRP_mk, inner_ver, inner_self_S2, one_pow]
  refine mk_eq_iff.2 ((mul_self_eq_one_iff.1 ((sq _).symm.trans h1)).imp
    (sphere_ext_iff z w).2 fun h2 => ?_)
  refine (sphere_ext_iff z (-w)).2 ?_
  rw [coe_neg_sphere, inner_neg_right, h2, neg_neg]

theorem continuous_verRP : Continuous verRP :=
  (contDiff_ver.continuous.comp continuous_subtype_val).quotient_lift _

theorem t2_RP2 : T2Space RP2 := T2Space.of_injective_continuous injective_verRP continuous_verRP

/-- The Veronese map in a chart. -/
theorem verRP_comp_chart_symm (v : S2) : verRP ∘ (chart v).symm = ver ∘ sy v := rfl

section Derivative

variable {y : E 2 → E 3}

/-- The Veronese map multiplies the metric of the sphere by `2`. -/
theorem inner_fderiv_ver (hy : ContDiff ℝ ∞ y) (h1 : ∀ x, inner ℝ (y x) (y x) = 1) (x a b : E 2) :
    inner ℝ (fderiv ℝ (ver ∘ y) x a) (fderiv ℝ (ver ∘ y) x b) =
      2 * inner ℝ (fderiv ℝ y x a) (fderiv ℝ y x b) := by
  have hd : Differentiable ℝ y := hy.differentiable (by simp)
  have hV : Differentiable ℝ (ver ∘ y) := (contDiff_ver.comp hy).differentiable (by simp)
  have h0 : ∀ c, inner ℝ (fderiv ℝ y x c) (y x) = 0 := fun c => by
    have h2 := congrArg (fun L : E 2 →L[ℝ] ℝ => L c)
      (congrArg (fun g => fderiv ℝ g x) (funext h1))
    simp only [fderiv_inner_apply ℝ (hd x) (hd x), fderiv_const_apply, zero_apply] at h2
    rw [real_inner_comm (fderiv ℝ y x c)] at h2
    linarith
  have h2 : ∀ t, inner ℝ (fderiv ℝ (ver ∘ y) x a) (ver (y t)) =
      2 * inner ℝ (y x) (y t) * inner ℝ (fderiv ℝ y x a) (y t) := fun t => by
    have h3 : (fun s => inner ℝ ((ver ∘ y) s) (ver (y t))) = fun s => inner ℝ (y s) (y t) ^ 2 :=
      funext fun s => inner_ver _ _
    have h4 : HasFDerivAt (fun s => inner ℝ (y s) (y t)) (fderiv ℝ (fun s => inner ℝ (y s) (y t)) x)
        x := ((hd x).inner ℝ (differentiableAt_const _)).hasFDerivAt
    have h5 := congrArg (fun L : E 2 →L[ℝ] ℝ => L a) (congrArg (fun g => fderiv ℝ g x) h3)
    simp only [(h4.pow 2).fderiv, fderiv_inner_apply ℝ (hV x) (differentiableAt_const _),
      smul_apply, fderiv_inner_apply ℝ (hd x) (differentiableAt_const _), fderiv_const_apply,
      zero_apply, inner_zero_right, zero_add] at h5
    simpa using h5
  have h3 := congrArg (fun L : E 2 →L[ℝ] ℝ => L b)
    (congrArg (fun g => fderiv ℝ g x) (funext h2))
  have h4 : DifferentiableAt ℝ (fun t => 2 * inner ℝ (y x) (y t)) x :=
    ((differentiableAt_const _).inner ℝ (hd x)).const_mul 2
  have h5 : DifferentiableAt ℝ (fun t => inner ℝ (fderiv ℝ y x a) (y t)) x :=
    (differentiableAt_const _).inner ℝ (hd x)
  have h6 : fderiv ℝ (fun t => inner ℝ (fderiv ℝ (ver ∘ y) x a) (ver (y t))) x b =
      inner ℝ (fderiv ℝ (ver ∘ y) x a) (fderiv ℝ (ver ∘ y) x b) := by
    have h7 := fderiv_inner_apply ℝ (differentiableAt_const (fderiv ℝ (ver ∘ y) x a)) (hV x) b
    simpa using h7
  have h8 : fderiv ℝ (fun t => inner ℝ (fderiv ℝ y x a) (y t)) x b =
      inner ℝ (fderiv ℝ y x a) (fderiv ℝ y x b) := by
    have h7 := fderiv_inner_apply ℝ (differentiableAt_const (fderiv ℝ y x a)) (hd x) b
    simpa using h7
  simp only [h6, fderiv_fun_mul h4 h5, add_apply, smul_apply, h8, h0, h1, smul_eq_mul] at h3
  rw [h3]
  ring

theorem injective_fderiv_ver (hy : ContDiff ℝ ∞ y) (h1 : ∀ x, inner ℝ (y x) (y x) = 1) {x : E 2}
    (h2 : Function.Injective (fderiv ℝ y x)) : Function.Injective (fderiv ℝ (ver ∘ y) x) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  have h3 := inner_fderiv_ver hy h1 x a a
  rw [ha, inner_zero_left] at h3
  have h4 : fderiv ℝ y x a = 0 := inner_self_eq_zero.1 (by linarith : inner ℝ _ _ = (0 : ℝ))
  exact h2 (h4.trans (map_zero _).symm)

/-- The metric of the Veronese map is the metric of the sphere of radius `√2`. -/
theorem inducedMat_scaled (hy : ContDiff ℝ ∞ y) (h1 : ∀ x, inner ℝ (y x) (y x) = 1) (x : E 2) :
    (.of fun i j => inner ℝ (fderiv ℝ (ver ∘ y) x (e i)) (fderiv ℝ (ver ∘ y) x (e j)) :
      Matrix (Fin 2) (Fin 2) ℝ) = inducedMat (√2 • y) x := by
  have hd : DifferentiableAt ℝ y x := hy.differentiable (by simp) x
  ext i j
  simp only [inducedMat, pdv, Matrix.of_apply, inner_fderiv_ver hy h1, fderiv_const_smul hd,
    smul_apply, real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc, Real.mul_self_sqrt zero_le_two]

theorem curvLocal_scaled_pos (hy : ContDiff ℝ ∞ y) (h1 : ∀ x, inner ℝ (y x) (y x) = 1)
    (h2 : ∀ x, Function.Injective (fderiv ℝ y x)) (x : E 2) :
    0 < curvLocal (inducedMat (√2 • y)) x := by
  refine curvLocal_sphere_pos (r := 2) isOpen_univ (hy.const_smul √2).contDiffOn
    (fun t _ => ?_) (fun t _ => ?_) two_pos (mem_univ x)
  · rw [fderiv_fun_const_smul (hy.differentiable (by simp) t)]
    exact (smul_right_injective (E 3) (Real.sqrt_ne_zero'.2 two_pos)).comp (h2 t)
  · simp only [real_inner_smul_left, real_inner_smul_right, h1, mul_one]
    exact Real.mul_self_sqrt zero_le_two

end Derivative

end SurfaceEmbedding.ProjPlane
