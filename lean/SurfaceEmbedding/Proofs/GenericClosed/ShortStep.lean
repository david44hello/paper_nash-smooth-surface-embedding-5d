-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.TensorBasics

@[expose] public section

/-!
# Small changes of a strictly short map of a closed surface
-/

namespace SurfaceEmbedding.GenericClosed

open Set Topology Manifold Filter
open scoped Manifold ContDiff

/-- The square of `a + s c` for a short vector `c`. -/
theorem inner_add_smul_lt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a c : V}
    {s G C₁ C₂ : ℝ} (hG : 0 < G) (ha : inner ℝ a a ≤ C₁ * G) (hs : s ^ 2 ≤ C₂ * G)
    (hc : ‖c‖ ≤ 1) (hc' : ‖c‖ * (C₁ + 2 * C₂) < 1) :
    inner ℝ (a + s • c) (a + s • c) < inner ℝ a a + G := by
  have h1 : inner ℝ (a + s • c) (a + s • c) =
      inner ℝ a a + (2 * (s * inner ℝ a c) + s ^ 2 * ‖c‖ ^ 2) := by
    rw [real_inner_add_add_self, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq c]
    simp only [conj_trivial]
    ring
  have h2 : s * inner ℝ a c ≤ |s| * (‖a‖ * ‖c‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a c) (abs_nonneg s)
  have h3 : 2 * (|s| * (‖a‖ * ‖c‖)) ≤ ‖c‖ * (s ^ 2 + inner ℝ a a) := by
    rw [real_inner_self_eq_norm_sq, ← sq_abs s]
    nlinarith [mul_nonneg (norm_nonneg c) (sq_nonneg (|s| - ‖a‖))]
  have h4 : s ^ 2 * ‖c‖ ^ 2 ≤ ‖c‖ * s ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg s) (norm_nonneg c)) (sub_nonneg.mpr hc)]
  have h5 : ‖c‖ * (s ^ 2 + inner ℝ a a) + ‖c‖ * s ^ 2 ≤ ‖c‖ * (C₁ + 2 * C₂) * G := by
    nlinarith [mul_le_mul_of_nonneg_left ha (norm_nonneg c),
      mul_le_mul_of_nonneg_left hs (norm_nonneg c)]
  have h6 : ‖c‖ * (C₁ + 2 * C₂) * G < 1 * G := mul_lt_mul_of_pos_right hc' hG
  rw [h1]
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {m n : ℕ}

/-- The linear map `y ↦ yᵢ c`. -/
noncomputable def coordSmul (i : Fin n) (c : E m) : E n →L[ℝ] E m :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight c

theorem coordSmul_apply (i : Fin n) (c : E m) (y : E n) : coordSmul i c y = y i • c := rfl

theorem smooth_add_smul {f : M → E m} {h : M → E n} (hf : Smooth f) (hh : Smooth h) (i : Fin n)
    (c : E m) : Smooth fun p => f p + h p i • c :=
  ContMDiff.add hf ((coordSmul i c).contDiff.contMDiff.comp hh)

theorem sq_coord_le (y : E n) (i : Fin n) : y i ^ 2 ≤ inner ℝ y y := by
  have h1 := PiLp.norm_apply_le y i
  rw [real_inner_self_eq_norm_sq, ← sq_abs, ← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

theorem gam_self (f : M → E m) (p : M) (v : TangentSpace (𝓡 2) p) :
    gam f p v v = inner ℝ (dmap f p v) (dmap f p v) := rfl

theorem dmap_add_smul {f : M → E m} {h : M → E n} (hf : Smooth f) (hh : Smooth h) (i : Fin n)
    (c : E m) (p : M) (v : TangentSpace (𝓡 2) p) :
    dmap (fun p => f p + h p i • c) p v = dmap f p v + dmap h p v i • c := by
  have h1 : Smooth fun p => coordSmul i c (h p) := (coordSmul i c).contDiff.contMDiff.comp hh
  have h2 : (fun p => f p + h p i • c) = f + fun p => coordSmul i c (h p) := rfl
  have h3 : HasMFDerivAt (𝓡 2) (𝓡 m) (fun p => coordSmul i c (h p)) p
      (dmap (fun p => coordSmul i c (h p)) p) := (h1.mdifferentiableAt p).hasMFDerivAt
  have h4 : HasMFDerivAt (𝓡 2) (𝓡 m) f p (dmap f p) := (hf.mdifferentiableAt p).hasMFDerivAt
  have h5 : dmap (fun p => coordSmul i c (h p)) p v = dmap h p v i • c := by
    have h6 : MDifferentiableAt (𝓡 n) (𝓡 m) (coordSmul i c) (h p) :=
      (coordSmul i c).differentiableAt.mdifferentiableAt
    have h7 := mfderiv_comp p h6 (hh.mdifferentiableAt p)
    rw [mfderiv_eq_fderiv, (coordSmul i c).fderiv] at h7
    exact congrArg (fun L => L v) h7
  rw [h2, ← h5]
  exact congrArg (fun L => L v) (h4.add h3).mfderiv

variable [IsManifold (𝓡 2) ∞ M] [CompactSpace M]

/-- On a closed surface `f + hᵢ c` is strictly short and close to `f` for all small `c`. -/
theorem exists_short_add (g : Met M) {f : M → E m} {h : M → E n} (hf : Short g f) (hh : Smooth h)
    (i : Fin n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ c : E m, ‖c‖ < δ → Short g (fun p => f p + h p i • c) ∧
      ∀ p, dist (f p + h p i • c) (f p) < ε := by
  obtain ⟨g', hg'⟩ := exists_met ((isSmoothSym_met g).sub (isSmoothSym_gam hf.1))
    fun p v hv => sub_pos.mpr (hf.2 p v hv)
  have hg : ∀ p (v : TangentSpace (𝓡 2) p),
      g'.inner p v v = g.inner p v v - inner ℝ (dmap f p v) (dmap f p v) := fun p v => by
    rw [hg' p]; rfl
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_bound_of_compact g' (isSmoothSym_gam hf.1)
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_bound_of_compact g' (isSmoothSym_gam hh)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (ContMDiff.continuous hh).continuousOn
  have hB0 : 0 < |B| + 1 := by positivity
  refine ⟨min 1 (min (1 / (C₁ + 2 * C₂)) (ε / (|B| + 1))), by positivity, fun c hc => ?_⟩
  obtain ⟨c1, hc⟩ := lt_min_iff.mp hc
  obtain ⟨c2, c3⟩ := lt_min_iff.mp hc
  rw [lt_div_iff₀ (by positivity)] at c2 c3
  refine ⟨⟨smooth_add_smul hf.1 hh i c, fun p v hv => ?_⟩, fun p => ?_⟩
  · have h1 := (le_abs_self _).trans (hb₁ p v)
    have h2 := (le_abs_self _).trans (hb₂ p v)
    rw [gam_self] at h1 h2
    have h3 := inner_add_smul_lt (g'.pos p v hv) h1 ((sq_coord_le _ i).trans h2) c1.le c2
    rw [dmap_add_smul hf.1 hh]
    rw [hg p v] at h3
    linarith
  · have h1 : ‖h p i‖ ≤ |B| :=
      (PiLp.norm_apply_le (h p) i).trans ((hB p (mem_univ p)).trans (le_abs_self B))
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg c, mul_le_mul_of_nonneg_right h1 (norm_nonneg c)]

end SurfaceEmbedding.GenericClosed
