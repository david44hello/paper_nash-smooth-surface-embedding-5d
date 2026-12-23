-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Linear

@[expose] public section

/-!
# The Hessian of a phase in the direction of its level lines

Let `X` be a function with differential `ξ` and second derivative `q ⟨·, ·⟩`, and let `v` span the kernel
of `ξ`. `hessF` is the Hessian of `X` at `(v, v)` for a metric with matrix `G` and first derivatives `D`.
In coordinates with first coordinate `X` it is, up to the square of a determinant, `-Γ⁰₁₁`.
-/

namespace SurfaceEmbedding.Decomposition

open Set Topology Filter
open scoped ContDiff

/-- The covector `u ↦ (D_v G)(v, u) - (D_u G)(v, v) / 2`. -/
noncomputable def koszul (v : Fin 2 → ℝ) (D : Fin 2 → Bil) (u : Fin 2) : ℝ :=
  ∑ k, ∑ l, v k * v l * D k l u - (1 / 2) * ∑ k, ∑ l, v k * v l * D u k l

/-- The Hessian of a phase at the vector that spans the kernel of its differential. -/
noncomputable def hessF (ξ : Cov) (q : ℝ) (G : Bil) (D : Fin 2 → Bil) : ℝ :=
  q * (ξ 0 ^ 2 + ξ 1 ^ 2) -
    (koszul ![-ξ 1, ξ 0] D 0 * (-ξ 1 * G 0 1 + ξ 0 * G 1 1) -
      koszul ![-ξ 1, ξ 0] D 1 * (-ξ 1 * G 0 0 + ξ 0 * G 1 0)) / det2 G

/-- The derivative of the entries of a form pulled back by a Jacobian matrix. -/
noncomputable def dpull (G J : Bil) (S D : Fin 2 → Bil) (k i j : Fin 2) : ℝ :=
  ∑ a, ∑ b, ((S k a i * J b j + J a i * S k b j) * G a b + J a i * J b j * ∑ c, J c k * D c a b)

/-- The transformation law of the Hessian, as an identity between numbers. -/
lemma christoffel_algebra {G J : Bil} {S D : Fin 2 → Bil} {ξ : Cov} {q : ℝ} (hG : G 1 0 = G 0 1)
    (hD : ∀ k, D k 1 0 = D k 0 1) (hS : ∀ a, S 0 a 1 = S 1 a 0) (hJ : det2 J ≠ 0)
    (hdet : det2 G ≠ 0) (h0 : ∑ a, ξ a * J a 0 = 1) (h1 : ∑ a, ξ a * J a 1 = 0)
    (h2 : ∑ a, ξ a * S 1 a 1 + q * (J 0 1 ^ 2 + J 1 1 ^ 2) = 0) :
    (1 / 2) * (det2 (pull G J))⁻¹ *
      (pull G J 1 1 * (2 * dpull G J S D 1 0 1 - dpull G J S D 0 1 1) -
        pull G J 0 1 * dpull G J S D 1 1 1) = -(det2 J) ^ 2 * hessF ξ q G D := by
  have e0 : ξ 0 = J 1 1 / det2 J := by
    rw [eq_div_iff hJ]
    simp only [Fin.sum_univ_two, det2] at h0 h1 ⊢
    linear_combination J 1 1 * h0 - J 1 0 * h1
  have e1 : ξ 1 = -J 0 1 / det2 J := by
    rw [eq_div_iff hJ]
    simp only [Fin.sum_univ_two, det2] at h0 h1 ⊢
    linear_combination -J 0 1 * h0 + J 0 0 * h1
  have hS' : J 1 1 * S 1 0 1 - J 0 1 * S 1 1 1 = -(q * det2 J * (J 0 1 ^ 2 + J 1 1 ^ 2)) := by
    rw [Fin.sum_univ_two, e0, e1] at h2
    field_simp at h2
    linear_combination h2
  have hdp : det2 (pull G J) = det2 J ^ 2 * det2 G := by
    simp only [det2, pull, Fin.sum_univ_two]
    ring
  set B : Fin 2 → ℝ := ![J 0 1, J 1 1] with hB
  have hN : pull G J 1 1 * (2 * dpull G J S D 1 0 1 - dpull G J S D 0 1 1) -
        pull G J 0 1 * dpull G J S D 1 1 1 =
      2 * (det2 J * (koszul B D 0 * (J 0 1 * G 0 1 + J 1 1 * G 1 1) -
        koszul B D 1 * (J 0 1 * G 0 0 + J 1 1 * G 1 0)) +
        det2 J * det2 G * (J 1 1 * S 1 0 1 - J 0 1 * S 1 1 1)) := by
    simp only [dpull, pull, koszul, det2, Fin.sum_univ_two, hB, hG, hD, hS, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hK : ∀ u, koszul ![-ξ 1, ξ 0] D u = koszul B D u / det2 J ^ 2 := by
    intro u
    simp only [koszul, Fin.sum_univ_two, hB, Matrix.cons_val_zero, Matrix.cons_val_one, e0, e1]
    field_simp
  rw [hN, hdp, hS', hessF, hK, hK, e0, e1]
  field_simp
  ring

/-- The first derivatives of a function with values in the forms. -/
noncomputable def pdB (G : E 2 → Bil) (x : E 2) (k : Fin 2) : Bil := fderiv ℝ G x (e k)

lemma pdB_apply {G : E 2 → Bil} {x : E 2} (hG : DifferentiableAt ℝ G x) (k i j : Fin 2) :
    pdB G x k i j = pd k (fun y => G y i j) x := by
  have h1 : HasFDerivAt (fun y => G y i j)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℝ) i)).comp
        (fderiv ℝ G x)) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℝ) i)).hasFDerivAt.comp x
      hG.hasFDerivAt
  rw [pd, h1.fderiv]
  rfl

/-- The Jacobian matrix of a map of the plane. -/
noncomputable def jacB (Ψ : E 2 → E 2) (z : E 2) : Bil := fun a i => fderiv ℝ Ψ z (e i) a

/-- The second derivatives of a map of the plane. -/
noncomputable def jacS (Ψ : E 2 → E 2) (z : E 2) (k : Fin 2) : Bil :=
  fun a i => fderiv ℝ (fderiv ℝ Ψ) z (e k) (e i) a

section Transform

variable {Ψ : E 2 → E 2} {z : E 2} {G : E 2 → Bil}

lemma hasFDerivAt_jacB (hΨ : ContDiffAt ℝ ∞ Ψ z) (a i : Fin 2) :
    DifferentiableAt ℝ (fun y => jacB Ψ y a i) z ∧
      ∀ k, pd k (fun y => jacB Ψ y a i) z = jacS Ψ z k a i := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ Ψ) z :=
    (hΨ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun y => jacB Ψ y a i)
      ((EuclideanSpace.proj (𝕜 := ℝ) a).comp ((fderiv ℝ (fderiv ℝ Ψ) z).flip (e i))) z := by
    have h3 : HasFDerivAt (fun y => fderiv ℝ Ψ y (e i)) ((fderiv ℝ (fderiv ℝ Ψ) z).flip (e i)) z := by
      simpa using! h1.hasFDerivAt.clm_apply (hasFDerivAt_const (e i) z)
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp z h3
  refine ⟨h2.differentiableAt, fun k => ?_⟩
  rw [pd, h2.fderiv]
  rfl

lemma pd_comp_bil (hΨ : ContDiffAt ℝ ∞ Ψ z) (hG : ContDiffAt ℝ ∞ G (Ψ z)) (k a b : Fin 2) :
    DifferentiableAt ℝ (fun y => G (Ψ y) a b) z ∧
      pd k (fun y => G (Ψ y) a b) z = ∑ c, jacB Ψ z c k * pdB G (Ψ z) c a b := by
  have h0 : ContDiffAt ℝ ∞ (fun y => G y a b) (Ψ z) := contDiffAt_bil.1 hG a b
  have h1 := h0.differentiableAt (by simp)
  have h2 := hΨ.differentiableAt (by simp)
  refine ⟨h1.comp z h2, ?_⟩
  have h3 : fderiv ℝ (fun y => G (Ψ y) a b) z =
      (fderiv ℝ (fun y => G y a b) (Ψ z)).comp (fderiv ℝ Ψ z) := fderiv_comp z h1 h2
  have h4 : ∀ v : E 2, fderiv ℝ (fun y => G y a b) (Ψ z) v =
      ∑ c, v c * pd c (fun y => G y a b) (Ψ z) := by
    intro v
    conv_lhs => rw [eq_sum_e v]
    simp [Fin.sum_univ_two, pd]
  rw [pd, h3, ContinuousLinearMap.comp_apply, h4]
  exact Finset.sum_congr rfl fun c _ => by
    rw [pdB_apply (hG.differentiableAt (by simp))]
    rfl

/-- The derivatives of a pulled back form. -/
lemma pd_pull (hΨ : ContDiffAt ℝ ∞ Ψ z) (hG : ContDiffAt ℝ ∞ G (Ψ z)) (k i j : Fin 2) :
    pd k (fun y => pull (G (Ψ y)) (jacB Ψ y) i j) z =
      dpull (G (Ψ z)) (jacB Ψ z) (jacS Ψ z) (pdB G (Ψ z)) k i j := by
  have hJ := fun a i => hasFDerivAt_jacB hΨ a i
  have hc := fun a b => pd_comp_bil hΨ hG k a b
  have h1 : ∀ a b, HasFDerivAt (fun y => jacB Ψ y a i * jacB Ψ y b j * G (Ψ y) a b)
      ((jacB Ψ z a i * jacB Ψ z b j) • fderiv ℝ (fun y => G (Ψ y) a b) z +
        G (Ψ z) a b • (jacB Ψ z a i • fderiv ℝ (fun y => jacB Ψ y b j) z +
          jacB Ψ z b j • fderiv ℝ (fun y => jacB Ψ y a i) z)) z := fun a b =>
    ((hJ a i).1.hasFDerivAt.mul (hJ b j).1.hasFDerivAt).mul (hc a b).1.hasFDerivAt
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun b _ => h1 a b
  have h3 : pd k (fun y => pull (G (Ψ y)) (jacB Ψ y) i j) z = _ :=
    congrArg (fun L => L (e k)) h2.fderiv
  rw [h3, dpull]
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h4 := (hJ a i).2 k
  have h5 := (hJ b j).2 k
  have h6 := (hc a b).2
  rw [pd] at h4 h5 h6
  rw [h4, h5, h6]
  ring

/-- The transformation law: in coordinates whose first coordinate is `X` the Hessian of `X` in the
direction `∂₁` is a positive multiple of `hessF`. -/
theorem christoffel_eq_hessF {g : E 2 → Matrix (Fin 2) (Fin 2) ℝ} (hΨ : ContDiffAt ℝ ∞ Ψ z)
    (hG : ContDiffAt ℝ ∞ G (Ψ z)) (hsymm : ∀ᶠ x in 𝓝 (Ψ z), G x 1 0 = G x 0 1)
    (hg : ∀ᶠ y in 𝓝 z, ∀ i j, g y i j = pull (G (Ψ y)) (jacB Ψ y) i j)
    (hJ : det2 (jacB Ψ z) ≠ 0) (hdet : det2 (G (Ψ z)) ≠ 0) {ξ : Cov} {q : ℝ}
    (h0 : ∑ a, ξ a * jacB Ψ z a 0 = 1) (h1 : ∑ a, ξ a * jacB Ψ z a 1 = 0)
    (h2 : ∑ a, ξ a * jacS Ψ z 1 a 1 + q * (jacB Ψ z 0 1 ^ 2 + jacB Ψ z 1 1 ^ 2) = 0) :
    -christoffel g 0 1 1 z = det2 (jacB Ψ z) ^ 2 * hessF ξ q (G (Ψ z)) (pdB G (Ψ z)) := by
  have hd : ∀ k i j, pd k (fun y => g y i j) z =
      dpull (G (Ψ z)) (jacB Ψ z) (jacS Ψ z) (pdB G (Ψ z)) k i j := by
    intro k i j
    rw [← pd_pull hΨ hG]
    exact pd_congr (by filter_upwards [hg] with y hy using hy i j) k
  have hz := hg.self_of_nhds
  have hdg : (g z).det = det2 (pull (G (Ψ z)) (jacB Ψ z)) := by
    rw [Matrix.det_fin_two, hz, hz, hz, hz, det2]
  have h3 : (g z)⁻¹ 0 0 = (det2 (pull (G (Ψ z)) (jacB Ψ z)))⁻¹ * pull (G (Ψ z)) (jacB Ψ z) 1 1 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv', hdg]
    simp [hz]
  have h4 : (g z)⁻¹ 0 1 =
      -((det2 (pull (G (Ψ z)) (jacB Ψ z)))⁻¹ * pull (G (Ψ z)) (jacB Ψ z) 0 1) := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv', hdg]
    simp [hz]
  have hGs := hsymm.self_of_nhds
  have hDs : ∀ k, pdB G (Ψ z) k 1 0 = pdB G (Ψ z) k 0 1 := by
    intro k
    rw [pdB_apply (hG.differentiableAt (by simp)), pdB_apply (hG.differentiableAt (by simp))]
    exact pd_congr hsymm k
  have hSs : ∀ a, jacS Ψ z 0 a 1 = jacS Ψ z 1 a 0 := fun a =>
    congrArg (fun v : E 2 => v a) (hΨ.isSymmSndFDerivAt (by simp) (e 0) (e 1))
  have h5 := christoffel_algebra hGs hDs hSs hJ hdet h0 h1 h2
  have h6 : dpull (G (Ψ z)) (jacB Ψ z) (jacS Ψ z) (pdB G (Ψ z)) 1 1 0 =
      dpull (G (Ψ z)) (jacB Ψ z) (jacS Ψ z) (pdB G (Ψ z)) 1 0 1 := by
    simp only [dpull, Fin.sum_univ_two, hGs, hDs]
    ring
  rw [christoffel, Fin.sum_univ_two, h3, h4, hd, hd, hd, h6]
  linear_combination -h5

end Transform

section Continuity

/-- `hessF` depends continuously on its arguments. -/
lemma continuousAt_hessF {Z : Type*} [TopologicalSpace Z] {ξ : Z → Cov} {q : ℝ} {G : Z → Bil}
    {D : Z → Fin 2 → Bil} {z : Z} (hξ : ContinuousAt ξ z) (hG : ContinuousAt G z)
    (hD : ContinuousAt D z) (hdet : det2 (G z) ≠ 0) :
    ContinuousAt (fun y => hessF (ξ y) q (G y) (D y)) z := by
  have h1 : ∀ i, ContinuousAt (fun y => ξ y i) z := fun i => continuousAt_pi.1 hξ i
  have h2 : ∀ i j, ContinuousAt (fun y => G y i j) z := fun i j =>
    continuousAt_pi.1 (continuousAt_pi.1 hG i) j
  have h3 : ∀ k i j, ContinuousAt (fun y => D y k i j) z := fun k i j =>
    continuousAt_pi.1 (continuousAt_pi.1 (continuousAt_pi.1 hD k) i) j
  have h4 : ∀ u, ContinuousAt (fun y => koszul ![-ξ y 1, ξ y 0] (D y) u) z := by
    intro u
    simp only [koszul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have := h1 0
    have := h1 1
    have := h3 0
    have := h3 1
    have := h3 u
    fun_prop
  unfold hessF
  refine ((continuousAt_const.mul (((h1 0).pow 2).add ((h1 1).pow 2))).sub
    (ContinuousAt.div ?_ ?_ hdet))
  · exact ((h4 0).mul (((h1 1).neg.mul (h2 0 1)).add ((h1 0).mul (h2 1 1)))).sub
      ((h4 1).mul (((h1 1).neg.mul (h2 0 0)).add ((h1 0).mul (h2 1 0))))
  · exact ((h2 0 0).mul (h2 1 1)).sub ((h2 0 1).mul (h2 1 0))

end Continuity

end SurfaceEmbedding.Decomposition
