-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Generic

@[expose] public section

/-!
# Exceptional centres and linear parts in the plane

The radius `t` of a circle is fixed. The centres for which the circle touches a given curve lie on two
parallel curves. The centres for which a function has a degenerate critical point on the circle are
critical values of the two maps `x ↦ x ∓ t G(x) / |G(x)|`, where `G` is the gradient. The vectors `a` for
which `a + w(s)` becomes parallel to `ξ(s)` to first order are critical values of `(s, τ) ↦ τ ξ(s) - w(s)`.
All these sets have measure zero.
-/

namespace SurfaceEmbedding.GenericPosition

open Set Topology Filter Metric MeasureTheory Decomposition
open scoped ContDiff

/-- The determinant of two vectors. -/
def cr (v w : E 2) : ℝ := v 0 * w 1 - v 1 * w 0

lemma inner_eq (v w : E 2) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

lemma norm_sq_eq (v : E 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma sq_add_sq_pos {v : E 2} (hv : v ≠ 0) : 0 < v 0 ^ 2 + v 1 ^ 2 := by
  rw [← norm_sq_eq]
  exact pow_pos (norm_pos_iff.2 hv) 2

lemma ext_two {v w : E 2} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma hasFDerivAt_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : X → E 2}
    {G' : X →L[ℝ] E 2} {x : X} (h : HasFDerivAt G G' x) (i : Fin 2) :
    HasFDerivAt (fun y => G y i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp G') x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x h

lemma hasDerivAt_apply {γ : ℝ → E 2} {γ' : E 2} {s : ℝ} (h : HasDerivAt γ γ' s) (i : Fin 2) :
    HasDerivAt (fun y => γ y i) (γ' i) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s h

/-- A function with nondegenerate zeros on a compact set has finitely many zeros there. -/
lemma finite_zeros {K : Set ℝ} (hK : IsCompact K) {h h' : ℝ → ℝ}
    (hd : ∀ s ∈ K, HasDerivAt h (h' s) s) (h0 : ∀ s ∈ K, h s = 0 → h' s ≠ 0) :
    {s ∈ K | h s = 0}.Finite := by
  have hcl : IsClosed (K ∩ h ⁻¹' {0}) :=
    ContinuousOn.preimage_isClosed_of_isClosed
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) hK.isClosed isClosed_singleton
  refine finite_of_isolated (hK.of_isClosed_subset hcl inter_subset_left) ?_
  rintro s ⟨hs, hs0⟩
  filter_upwards [(hd s hs).eventually_ne (c := 0) (h0 s hs hs0)] with y hy hyZ using hy hyZ.2

/-- A differentiable curve in the plane has measure zero. -/
lemma volume_curve {ψ : ℝ → E 2} {S : Set ℝ} (h : ∀ s ∈ S, DifferentiableAt ℝ ψ s) :
    volume (ψ '' S) = 0 := by
  have h1 : ψ '' S = (fun y : E 2 => ψ (y 0)) '' {y | y 0 ∈ S} := by
    ext c
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨!₂[s, 0], by simpa using hs, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y 0, hy, rfl⟩
  rw [h1]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun y => (fderiv ℝ ψ (y 0)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))
    (fun y hy => ((h _ hy).hasFDerivAt.comp y
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).hasFDerivWithinAt) fun y _ => ?_
  refine det_eq_zero_of_apply (v := e 1) ?_ ?_
  · intro h0
    simpa [e] using congrArg (fun v : E 2 => v 1) h0
  · simp [e]

/-- The centres for which the circle of radius `t` touches a given curve. -/
lemma volume_touch {γ γ' : ℝ → E 2} {S : Set ℝ} (h1 : ∀ s ∈ S, DifferentiableAt ℝ γ s)
    (h2 : ∀ s ∈ S, DifferentiableAt ℝ γ' s) (h3 : ∀ s ∈ S, γ' s ≠ 0) (t : ℝ) :
    volume {c : E 2 | ∃ s ∈ S, ‖γ s - c‖ = t ∧ inner ℝ (γ s - c) (γ' s) = 0} = 0 := by
  let ψ : ℝ → ℝ → E 2 := fun σ s => γ s - (σ * t * ‖γ' s‖⁻¹) • !₂[-(γ' s 1), γ' s 0]
  have hψ : ∀ σ, volume (ψ σ '' S) = 0 := fun σ => volume_curve fun s hs => by
    have k : DifferentiableAt ℝ (fun s => (!₂[-(γ' s 1), γ' s 0] : E 2)) s := by
      refine differentiableAt_euclidean.2 fun i => ?_
      fin_cases i
      · simpa using (hasDerivAt_apply (h2 s hs).hasDerivAt 1).differentiableAt.neg
      · simpa using (hasDerivAt_apply (h2 s hs).hasDerivAt 0).differentiableAt
    exact (h1 s hs).sub ((((h2 s hs).norm ℝ (h3 s hs)).inv
      (norm_ne_zero_iff.2 (h3 s hs))).const_mul _ |>.smul k)
  refine measure_mono_null (t := ψ 1 '' S ∪ ψ (-1) '' S) ?_ (measure_union_null (hψ 1) (hψ (-1)))
  rintro c ⟨s, hs, hn, hi⟩
  have hp := sq_add_sq_pos (h3 s hs)
  have hN := norm_sq_eq (γ' s)
  have hN0 : 0 < ‖γ' s‖ := norm_pos_iff.2 (h3 s hs)
  have hw := norm_sq_eq (γ s - c)
  rw [inner_eq] at hi
  rw [hn] at hw
  set w := γ s - c with hwdef
  set u := γ' s
  set κ : ℝ := (u 0 * w 1 - u 1 * w 0) * ‖u‖⁻¹ with hκ
  have e0 : w 0 = -(κ * ‖u‖⁻¹ * u 1) := by
    rw [hκ]
    field_simp
    rw [hN]
    linear_combination u 0 * hi
  have e1 : w 1 = κ * ‖u‖⁻¹ * u 0 := by
    rw [hκ]
    field_simp
    rw [hN]
    linear_combination u 1 * hi
  have hκ2 : κ ^ 2 = t ^ 2 := by
    rw [hw, hκ, mul_pow, inv_pow, hN]
    field_simp
    linear_combination -(u 0 * w 0 + u 1 * w 1) * hi
  have hc : c = γ s - (κ * ‖u‖⁻¹) • !₂[-(u 1), u 0] := by
    have h5 : w = (κ * ‖u‖⁻¹) • !₂[-(u 1), u 0] := by
      refine ext_two ?_ ?_
      · simpa using e0
      · simpa using e1
    rw [← h5, hwdef]
    abel
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hκ2 with h | h
  · refine Or.inl ⟨s, hs, ?_⟩
    rw [hc, h]
    simp only [ψ, one_mul]
    rfl
  · refine Or.inr ⟨s, hs, ?_⟩
    rw [hc, h]
    simp only [ψ, neg_mul, one_mul]
    rfl

/-- The centres for which a vector field is orthogonal to the circle of radius `t` to first order at some
point. For a gradient these are the degenerate critical points on the circle. -/
lemma volume_degenerate {G : E 2 → E 2} {Ω : Set (E 2)} (hG : ∀ x ∈ Ω, DifferentiableAt ℝ G x)
    (h0 : ∀ x ∈ Ω, G x ≠ 0) {t : ℝ} (ht : 0 < t) :
    volume {c : E 2 | ∃ s, cpt c t s ∈ Ω ∧ inner ℝ (G (cpt c t s)) (cvel t s) = 0 ∧
      inner ℝ (fderiv ℝ G (cpt c t s) (cvel t s)) (cvel t s) -
        inner ℝ (G (cpt c t s)) (cpt c t s - c) = 0} = 0 := by
  let n : ℝ → E 2 → E 2 := fun σ x => (σ * t * ‖G x‖⁻¹) • G x
  have hn : ∀ σ, ∀ x ∈ Ω, DifferentiableAt ℝ (n σ) x := fun σ x hx =>
    (((hG x hx).norm ℝ (h0 x hx)).inv (norm_ne_zero_iff.2 (h0 x hx))).const_mul _ |>.smul (hG x hx)
  let Z : ℝ → Set (E 2) := fun σ =>
    {x ∈ Ω | (ContinuousLinearMap.id ℝ (E 2) - fderiv ℝ (n σ) x).det = 0}
  have hZ : ∀ σ, volume ((fun x => x - n σ x) '' Z σ) = 0 := fun σ =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => ((hasFDerivAt_id x).sub (hn σ x hx.1).hasFDerivAt).hasFDerivWithinAt)
      fun x hx => hx.2
  refine measure_mono_null (t := (fun x => x - n 1 x) '' Z 1 ∪ (fun x => x - n (-1) x) '' Z (-1)) ?_
    (measure_union_null (hZ 1) (hZ (-1)))
  rintro c ⟨s, hx, h1, h2⟩
  set x := cpt c t s with hxdef
  set v := cvel t s with hvdef
  set w := x - c with hwdef
  have hw : ‖w‖ = t := by
    have := cpt_mem (c := c) (s := s) ht.le
    rwa [mem_sphere, dist_eq_norm] at this
  have hw2 := norm_sq_eq w
  rw [hw] at hw2
  have hv0 : v 0 = -(w 1) := by simp [hvdef, hwdef, hxdef, cvel, cpt]
  have hv1 : v 1 = w 0 := by simp [hvdef, hwdef, hxdef, cvel, cpt]
  rw [inner_eq, hv0, hv1] at h1
  rw [inner_eq, inner_eq, hv0, hv1] at h2
  have ht2 : 0 < t ^ 2 := pow_pos ht 2
  set lam : ℝ := (G x 0 * w 0 + G x 1 * w 1) / t ^ 2 with hlam
  have g0 : G x 0 = lam * w 0 := by
    rw [hlam]
    field_simp
    rw [hw2]
    linear_combination -(w 1) * h1
  have g1 : G x 1 = lam * w 1 := by
    rw [hlam]
    field_simp
    rw [hw2]
    linear_combination w 0 * h1
  have hGw : G x = lam • w := ext_two g0 g1
  have hlam0 : lam ≠ 0 := by
    intro h
    exact h0 x hx (by rw [hGw, h, zero_smul])
  have hnormG : ‖G x‖ = |lam| * t := by rw [hGw, norm_smul, hw, Real.norm_eq_abs]
  -- the choice of the sign
  obtain ⟨σ, hσ, hσ2, hnx⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ ^ 2 = 1 ∧ n σ x = w := by
    rcases lt_or_gt_of_ne hlam0 with h | h
    · refine ⟨-1, Or.inr rfl, by norm_num, ?_⟩
      simp only [n]
      rw [hnormG, abs_of_neg h, hGw, smul_smul]
      have : -1 * t * (-lam * t)⁻¹ * lam = 1 := by field_simp
      rw [this, one_smul]
    · refine ⟨1, Or.inl rfl, by norm_num, ?_⟩
      simp only [n]
      rw [hnormG, abs_of_pos h, hGw, smul_smul]
      have : 1 * t * (lam * t)⁻¹ * lam = 1 := by field_simp
      rw [this, one_smul]
  have hdet : x ∈ Z σ := by
    refine ⟨hx, det_eq_zero_of_apply (v := v) (cvel_ne_zero ht) ?_⟩
    have a := fun i => hasFDerivAt_apply (hG x hx).hasFDerivAt i
    have b := fun i => hasFDerivAt_apply (hn σ x hx).hasFDerivAt i
    have hne : ∀ᶠ y in 𝓝 x, G y ≠ 0 := (hG x hx).continuousAt.eventually_ne (h0 x hx)
    have k1 : (fun y => n σ y 0 * n σ y 0 + n σ y 1 * n σ y 1) =ᶠ[𝓝 x] fun _ => t ^ 2 := by
      filter_upwards [hne] with y hy
      have hy' := norm_pos_iff.2 hy
      have := norm_sq_eq (G y)
      simp only [n, PiLp.smul_apply, smul_eq_mul]
      field_simp
      linear_combination (G y 0 ^ 2 + G y 1 ^ 2) * hσ2 - this
    have k2 : (fun y => G y 0 * n σ y 1 - G y 1 * n σ y 0) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Eventually.of_forall fun y => by
        simp only [n, PiLp.smul_apply, smul_eq_mul]
        ring
    have m1 := congrArg (fun A : E 2 →L[ℝ] ℝ => A v)
      ((((b 0).mul (b 0)).add ((b 1).mul (b 1))).unique
        ((hasFDerivAt_const (t ^ 2) x).congr_of_eventuallyEq k1))
    have m2 := congrArg (fun A : E 2 →L[ℝ] ℝ => A v)
      ((((a 0).mul (b 1)).sub ((a 1).mul (b 0))).unique
        ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq k2))
    obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ G x v := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N, N = fderiv ℝ (n σ) x v := ⟨_, rfl⟩
    have m1' : w 0 * N 0 + w 1 * N 1 = 0 := by
      simp [hnx, ← hN] at m1
      linarith
    have m2' : G x 0 * N 1 + w 1 * D 0 - (G x 1 * N 0 + w 0 * D 1) = 0 := by
      simp [hnx, ← hN, ← hD] at m2
      linarith
    rw [← hD] at h2
    rw [g0, g1] at m2' h2
    have m3 : w 0 * N 1 - w 1 * N 0 = t ^ 2 := by
      apply mul_left_cancel₀ hlam0
      linear_combination m2' + h2 - lam * hw2
    have e0 : N 0 = v 0 := by
      apply mul_left_cancel₀ ht2.ne'
      rw [hv0]
      linear_combination N 0 * hw2 + w 0 * m1' - w 1 * m3
    have e1 : N 1 = v 1 := by
      apply mul_left_cancel₀ ht2.ne'
      rw [hv1]
      linear_combination N 1 * hw2 + w 1 * m1' + w 0 * m3
    have : N = v := ext_two e0 e1
    rw [sub_apply, ← hN, this]
    simp
  have hval : x - n σ x = c := by
    rw [hnx, hwdef]
    abel
  rcases hσ with rfl | rfl
  · exact Or.inl ⟨x, hdet, hval⟩
  · exact Or.inr ⟨x, hdet, hval⟩

/-- The vectors `a` for which `a + w` is parallel to `ξ` to first order at some parameter. -/
lemma volume_parallel_degenerate {ξ ξ' w w' : ℝ → E 2} {S : Set ℝ}
    (h1 : ∀ s ∈ S, HasDerivAt ξ (ξ' s) s) (h2 : ∀ s ∈ S, HasDerivAt w (w' s) s)
    (h0 : ∀ s ∈ S, ξ s ≠ 0) :
    volume {a : E 2 | ∃ s ∈ S, cr (ξ s) (a + w s) = 0 ∧
      cr (ξ' s) (a + w s) + cr (ξ s) (w' s) = 0} = 0 := by
  let Ψ : E 2 → E 2 := fun y => y 1 • ξ (y 0) - w (y 0)
  let Ψ' : E 2 → E 2 →L[ℝ] E 2 := fun y =>
    (y 1 • (ContinuousLinearMap.toSpanSingleton ℝ (ξ' (y 0))).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ξ (y 0))) -
    (ContinuousLinearMap.toSpanSingleton ℝ (w' (y 0))).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  have hΨ : ∀ y : E 2, y 0 ∈ S → HasFDerivAt Ψ (Ψ' y) y := by
    intro y hy
    have p0 : HasFDerivAt (fun y : E 2 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have p1 : HasFDerivAt (fun y : E 2 => y 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have a1 := (h1 _ hy).hasFDerivAt.comp y p0
    have a2 := (h2 _ hy).hasFDerivAt.comp y p0
    exact (p1.smul a1).sub a2
  refine measure_mono_null (t := Ψ '' {y | y 0 ∈ S ∧ (Ψ' y).det = 0}) ?_
    (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun y hy => (hΨ y hy.1).hasFDerivWithinAt) fun y hy => hy.2)
  rintro a ⟨s, hs, hz, hz'⟩
  have hp := sq_add_sq_pos (h0 s hs)
  set b := a + w s with hb
  set x := ξ s with hx
  -- a vector with zero determinant is a multiple
  have hpar : ∀ b : E 2, cr x b = 0 → ∃ τ : ℝ, b = τ • x := by
    intro b hb
    rw [cr] at hb
    refine ⟨(x 0 * b 0 + x 1 * b 1) / (x 0 ^ 2 + x 1 ^ 2), ext_two ?_ ?_⟩
    · rw [PiLp.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -(x 1) * hb
    · rw [PiLp.smul_apply, smul_eq_mul]
      field_simp
      linear_combination x 0 * hb
  obtain ⟨τ, hτ⟩ := hpar b hz
  obtain ⟨μ, hμ⟩ := hpar (τ • ξ' s - w' s) (by
    rw [hτ] at hz'
    simp only [cr, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hz' ⊢
    linear_combination -hz')
  refine ⟨!₂[s, τ], ⟨by simpa using hs, det_eq_zero_of_apply (v := !₂[1, -μ]) ?_ ?_⟩, ?_⟩
  · intro h
    simpa using congrArg (fun v : E 2 => v 0) h
  · have : Ψ' !₂[s, τ] !₂[1, -μ] = (τ • ξ' s - w' s) - μ • ξ s := by
      simp [Ψ']
      abel
    rw [this, hμ, sub_self]
  · have : Ψ !₂[s, τ] = τ • x - w s := by simp [Ψ, hx]
    rw [this, ← hτ, hb, add_sub_cancel_right]

/-- The vectors `a` for which `a + b` is parallel to a given vector form a line. -/
lemma volume_parallel_point {ξ : E 2} (hξ : ξ ≠ 0) (b : E 2) :
    volume {a : E 2 | cr ξ (a + b) = 0} = 0 := by
  have hw : (!₂[-(ξ 1), ξ 0] : E 2) ≠ 0 := by
    intro h
    refine hξ (ext_two ?_ ?_)
    · simpa using congrArg (fun v : E 2 => v 1) h
    · simpa using congrArg (fun v : E 2 => v 0) h
  convert volume_line hw (cr ξ b) using 2
  ext a
  simp only [mem_ofPred_eq, inner_eq, cr, PiLp.add_apply]
  constructor <;> intro h <;> simp at h ⊢ <;> linear_combination h

end SurfaceEmbedding.GenericPosition
