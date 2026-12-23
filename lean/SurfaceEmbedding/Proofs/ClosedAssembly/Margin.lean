-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Tensors

@[expose] public section

/-!
# Strict inequalities for 1-jets of matrices on compact sets

The Christoffel symbol `Γ⁰₁₁` is a continuous function of the values and the first derivatives of the
matrix, where the matrix is invertible. A strict inequality for a continuous function of the point and
the 1-jet holds on a compact set for all jets that are close enough.
-/

namespace SurfaceEmbedding.ClosedAssembly

open Set Topology Filter
open scoped ContDiff

/-- The values and the first derivatives of a function with values in the `2 × 2` matrices. -/
abbrev Jet1 := (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → Fin 2 → ℝ)

/-- The 1-jet of a matrix function at a point. -/
noncomputable def jet1 (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (x : E 2) : Jet1 :=
  (fun i j => G x i j, fun k i j => pd k (fun y => G y i j) x)

/-- The symbol `Γ⁰₁₁` as a function of the 1-jet. -/
noncomputable def chr (ξ : Jet1) : ℝ :=
  (1 / 2) * ∑ l, (Matrix.of ξ.1)⁻¹ 0 l * (ξ.2 1 1 l + ξ.2 1 1 l - ξ.2 l 1 1)

lemma christoffel_eq_chr (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (x : E 2) :
    christoffel G 0 1 1 x = chr (jet1 G x) := rfl

lemma inv_apply_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    A⁻¹ i j = A.det⁻¹ * A.adjugate i j := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]

lemma det_ne_zero_of_chr {ξ : Jet1} (h : chr ξ ≠ 0) : (Matrix.of ξ.1).det ≠ 0 := by
  intro h0
  apply h
  simp only [chr, inv_apply_eq, h0, inv_zero, zero_mul, Finset.sum_const_zero, mul_zero]

lemma continuousAt_chr {ξ : Jet1} (h : (Matrix.of ξ.1).det ≠ 0) : ContinuousAt chr ξ := by
  have hm : Continuous fun ξ : Jet1 => (Matrix.of ξ.1 : Matrix (Fin 2) (Fin 2) ℝ) := continuous_fst
  have hi : ∀ l, ContinuousAt (fun ξ : Jet1 => (Matrix.of ξ.1)⁻¹ 0 l) ξ := fun l => by
    simp only [inv_apply_eq]
    exact (hm.matrix_det.continuousAt.inv₀ h).mul (hm.matrix_adjugate.matrix_elem 0 l).continuousAt
  have h2 : ∀ k i j, Continuous fun ξ : Jet1 => ξ.2 k i j := fun k i j => by fun_prop
  refine continuousAt_const.mul (tendsto_finsetSum _ fun l _ => (hi l).mul ?_)
  exact (((h2 1 1 l).add (h2 1 1 l)).sub (h2 l 1 1)).continuousAt

/-- A strict inequality on the graph of a function over a compact set holds near the graph. -/
lemma exists_margin {X : Type*} [PseudoMetricSpace X] {K : Set (E 2)} (hK : IsCompact K)
    {J : E 2 → X} (hJ : ContinuousOn J K) {Φ : E 2 × X → ℝ}
    (hΦ : ∀ x ∈ K, ContinuousWithinAt Φ (K ×ˢ univ) (x, J x)) (hpos : ∀ x ∈ K, 0 < Φ (x, J x)) :
    ∃ δ > 0, ∀ x ∈ K, ∀ ξ, dist ξ (J x) < δ → 0 < Φ (x, ξ) := by
  suffices h : ∃ δ > 0, ∀ x ∈ K, x ∈ K → ∀ ξ, dist ξ (J x) < δ → 0 < Φ (x, ξ) by
    obtain ⟨δ, hδ, h1⟩ := h
    exact ⟨δ, hδ, fun x hx => h1 x hx hx⟩
  refine hK.induction_on
    (p := fun S => ∃ δ > 0, ∀ x ∈ S, x ∈ K → ∀ ξ, dist ξ (J x) < δ → 0 < Φ (x, ξ)) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
  · rintro s t hst ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩
    refine ⟨min δ δ', lt_min hδ hδ', fun x hx hxK ξ hξ => ?_⟩
    rcases hx with hx | hx
    · exact h x hx hxK ξ (hξ.trans_le (min_le_left _ _))
    · exact h' x hx hxK ξ (hξ.trans_le (min_le_right _ _))
  · intro x hx
    have h1 : ∀ᶠ q in 𝓝[K ×ˢ univ] (x, J x), 0 < Φ q := (hΦ x hx).eventually (lt_mem_nhds (hpos x hx))
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have h3 : ∀ᶠ y in 𝓝[K] x, dist (J y) (J x) < δ / 2 :=
      Metric.tendsto_nhds.1 (hJ x hx) _ (half_pos hδ)
    have h4 : ∀ᶠ y in 𝓝[K] x, dist y x < δ :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)
    refine ⟨_, h3.and h4, δ / 2, half_pos hδ, ?_⟩
    rintro y ⟨hy, hy'⟩ hyK ξ hξ
    refine h2 ⟨?_, hyK, mem_univ _⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hy', (dist_triangle ξ (J y) (J x)).trans_lt ?_⟩
    linarith

/-- The 1-jet of `G + ∑ c (G₀ - G)` at `x`, as a function of the 1-jet `ξ` of `G`. -/
noncomputable def mix (G₀ : E 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (c : Fin 2 → Fin 2 → Fin 2 → Fin 2 → E 2 → ℝ) (x : E 2) (ξ : Jet1) : Jet1 :=
  (fun a b => ξ.1 a b + ∑ k, ∑ l, c a b k l x * (G₀ x k l - ξ.1 k l),
    fun m a b => ξ.2 m a b + ∑ k, ∑ l, (c a b k l x * (pd m (fun y => G₀ y k l) x - ξ.2 m k l) +
      (G₀ x k l - ξ.1 k l) * pd m (c a b k l) x))

variable {G₀ G T : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {c : Fin 2 → Fin 2 → Fin 2 → Fin 2 → E 2 → ℝ}
  {U : Set (E 2)}

lemma jet1_eq_mix (hU : IsOpen U) (hG₀ : ∀ i j, ContDiffOn ℝ ∞ (fun x => G₀ x i j) U)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hc : ∀ a b k l, ContDiffOn ℝ ∞ (c a b k l) U)
    (hT : ∀ x ∈ U, ∀ a b, T x a b = G x a b + ∑ k, ∑ l, c a b k l x * (G₀ x k l - G x k l))
    {x : E 2} (hx : x ∈ U) : jet1 T x = mix G₀ c x (jet1 G x) := by
  have hd : ∀ {f : E 2 → ℝ}, ContDiffOn ℝ ∞ f U → HasFDerivAt f (fderiv ℝ f x) x := fun hf =>
    ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  refine Prod.ext (funext fun a => funext fun b => hT x hx a b)
    (funext fun m => funext fun a => funext fun b => ?_)
  have h1 : (fun y => T y a b) =ᶠ[𝓝 x]
      fun y => G y a b + ∑ k, ∑ l, c a b k l y * (G₀ y k l - G y k l) := by
    filter_upwards [hU.mem_nhds hx] with y hy using hT y hy a b
  have h2 := (hd (hG a b)).add (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun l _ =>
      (hd (hc a b k l)).fun_mul ((hd (hG₀ k l)).fun_sub (hd (hG k l))))
  have h3 := congrArg (fun L => L (e m)) (h1.fderiv_eq.trans h2.fderiv)
  refine h3.trans ?_
  simp only [add_apply, sum_apply, smul_apply, sub_apply, smul_eq_mul]
  rfl

lemma continuousOn_pd (hU : IsOpen U) {f : E 2 → ℝ} (hf : ContDiffOn ℝ ∞ f U) (m : Fin 2) :
    ContinuousOn (pd m f) U :=
  ((hf.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const).continuousOn

lemma continuousOn_jet1 (hU : IsOpen U) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) :
    ContinuousOn (jet1 G) U := by
  refine ContinuousOn.prodMk ?_ ?_
  · exact continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (hG i j).continuousOn
  · exact continuousOn_pi.2 fun m => continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      continuousOn_pd hU (hG i j) m

lemma continuousOn_mix (hU : IsOpen U) (hG₀ : ∀ i j, ContDiffOn ℝ ∞ (fun x => G₀ x i j) U)
    (hc : ∀ a b k l, ContDiffOn ℝ ∞ (c a b k l) U) :
    ContinuousOn (fun q : E 2 × Jet1 => mix G₀ c q.1 q.2) (U ×ˢ univ) := by
  have hl : ∀ {f : E 2 → ℝ}, ContinuousOn f U →
      ContinuousOn (fun q : E 2 × Jet1 => f q.1) (U ×ˢ univ) := fun hf =>
    hf.comp continuousOn_fst fun q hq => hq.1
  have h1 : ∀ i j, Continuous fun q : E 2 × Jet1 => q.2.1 i j := fun i j => by fun_prop
  have h2 : ∀ m i j, Continuous fun q : E 2 × Jet1 => q.2.2 m i j := fun m i j => by fun_prop
  refine ContinuousOn.prodMk ?_ ?_
  · refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
    refine (h1 a b).continuousOn.add (continuousOn_finsetSum _ fun k _ =>
      continuousOn_finsetSum _ fun l _ => ?_)
    exact (hl (hc a b k l).continuousOn).mul ((hl (hG₀ k l).continuousOn).sub (h1 k l).continuousOn)
  · refine continuousOn_pi.2 fun m => continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
    refine (h2 m a b).continuousOn.add (continuousOn_finsetSum _ fun k _ =>
      continuousOn_finsetSum _ fun l _ => ?_)
    exact ((hl (hc a b k l).continuousOn).mul
      ((hl (continuousOn_pd hU (hG₀ k l) m)).sub (h2 m k l).continuousOn)).add
      (((hl (hG₀ k l).continuousOn).sub (h1 k l).continuousOn).mul
        (hl (continuousOn_pd hU (hc a b k l) m)))

/-- Closeness of the values and of the derivatives gives closeness of the 1-jets. -/
lemma dist_jet1_lt {x : E 2} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i j, |G x i j - G₀ x i j| < δ ∧
      ‖fderiv ℝ (fun y => G y i j) x - fderiv ℝ (fun y => G₀ y i j) x‖ < δ) :
    dist (jet1 G x) (jet1 G₀ x) < δ := by
  rw [Prod.dist_eq, max_lt_iff]
  constructor
  · exact (dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => (h i j).1
  · refine (dist_pi_lt_iff hδ).2 fun m => (dist_pi_lt_iff hδ).2 fun i =>
      (dist_pi_lt_iff hδ).2 fun j => ?_
    refine lt_of_le_of_lt ?_ (h i j).2
    have h1 := (fderiv ℝ (fun y => G y i j) x - fderiv ℝ (fun y => G₀ y i j) x).le_opNorm (e m)
    have h2 : ‖e m‖ = 1 := by simp [e]
    rw [h2, mul_one] at h1
    exact h1

end SurfaceEmbedding.ClosedAssembly
