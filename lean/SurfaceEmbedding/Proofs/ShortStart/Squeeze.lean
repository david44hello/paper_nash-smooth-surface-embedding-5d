-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All
public import SurfaceEmbedding.Proofs.TensorBasics
public import SurfaceEmbedding.Proofs.ShortStart.Profile

@[expose] public section

/-!
# The map `(t, x) ↦ (β(t), b(t) x)` of `ℝ × ℝ³` and its composition with an embedding

If the first coordinate `h` of an embedding `f` of a surface has compact sublevel sets, then `b` can be
chosen so small that the composition is a strictly short injective immersion, for every `β` with
`|d(β ∘ h)| ≤ 1/2`.
-/

namespace SurfaceEmbedding.ShortStart

open Set Topology Manifold Filter
open scoped Manifold ContDiff

section Linear

/-- The first basis vector of `ℝ⁴`. -/
noncomputable def axis : E 4 := EuclideanSpace.single 0 1

/-- The linear map that replaces the first coordinate by zero. -/
noncomputable def drop : E 4 →L[ℝ] E 4 :=
  ContinuousLinearMap.id ℝ (E 4) - (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight axis

theorem drop_apply (y : E 4) : drop y = y - y 0 • axis := rfl

theorem axis_zero : axis 0 = 1 := by simp [axis]

theorem axis_ne {i : Fin 4} (hi : i ≠ 0) : axis i = 0 := by simp [axis, hi]

theorem norm_axis : ‖axis‖ = 1 := by simp [axis]

theorem drop_zero (y : E 4) : drop y 0 = 0 := by
  rw [drop_apply, PiLp.sub_apply, PiLp.smul_apply, axis_zero]
  simp

theorem drop_ne (y : E 4) {i : Fin 4} (hi : i ≠ 0) : drop y i = y i := by
  rw [drop_apply, PiLp.sub_apply, PiLp.smul_apply, axis_ne hi]
  simp

theorem norm_drop_le (y : E 4) : ‖drop y‖ ≤ ‖y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i = 0
  · subst hi
    rw [drop_zero, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _
  · rw [drop_ne y hi]

theorem abs_coord_le (y : E 4) (i : Fin 4) : |y i| ≤ ‖y‖ := PiLp.norm_apply_le y i

/-- A vector is determined by its first coordinate and the rest. -/
theorem eq_of_drop {y z : E 4} (h0 : y 0 = z 0) (h1 : drop y = drop z) : y = z := by
  rw [drop_apply, drop_apply, h0] at h1
  exact sub_left_injective h1

end Linear

/-- The map `(t, x) ↦ (β(t), b(t) x)`. -/
noncomputable def squeeze (β b : ℝ → ℝ) (y : E 4) : E 4 := β (y 0) • axis + b (y 0) • drop y

section Squeeze

variable {β b : ℝ → ℝ}

theorem squeeze_coord_zero (y : E 4) : squeeze β b y 0 = β (y 0) := by
  rw [squeeze, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, axis_zero, drop_zero]
  simp

theorem drop_squeeze (y : E 4) : drop (squeeze β b y) = b (y 0) • drop y := by
  rw [drop_apply, squeeze_coord_zero, squeeze, add_sub_cancel_left]

theorem contDiff_squeeze (hβ : ContDiff ℝ ∞ β) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (squeeze β b) := by
  have h0 : ContDiff ℝ ∞ fun y : E 4 => y 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  exact ((hβ.comp h0).smul contDiff_const).add ((hb.comp h0).smul drop.contDiff)

theorem injective_squeeze (hβ : Function.Injective β) (hb : ∀ t, 0 < b t) :
    Function.Injective (squeeze β b) := by
  intro y z h
  have h0 : y 0 = z 0 := hβ (by rw [← squeeze_coord_zero (β := β) (b := b), h, squeeze_coord_zero])
  have h1 : b (y 0) • drop y = b (z 0) • drop z := by rw [← drop_squeeze (β := β), h, drop_squeeze]
  rw [h0] at h1
  exact eq_of_drop h0 (smul_right_injective _ (hb (z 0)).ne' h1)

theorem fderiv_squeeze (hβ : ContDiff ℝ ∞ β) (hb : ContDiff ℝ ∞ b) (y w : E 4) :
    fderiv ℝ (squeeze β b) y w = (deriv β (y 0) * w 0) • axis +
      (b (y 0) • drop w + (deriv b (y 0) * w 0) • drop y) := by
  have h0 : HasFDerivAt (fun y : E 4 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
  have h1 := ((hβ.differentiable (by simp)) (y 0)).hasDerivAt.comp_hasFDerivAt y h0
  have h2 := ((hb.differentiable (by simp)) (y 0)).hasDerivAt.comp_hasFDerivAt y h0
  have h3 := (h1.smul_const axis).add (h2.smul drop.hasFDerivAt)
  exact congrArg (fun L => L w) h3.fderiv

theorem fderiv_squeeze_zero (hβ : ContDiff ℝ ∞ β) (hb : ContDiff ℝ ∞ b) (y w : E 4) :
    fderiv ℝ (squeeze β b) y w 0 = deriv β (y 0) * w 0 := by
  rw [fderiv_squeeze hβ hb]
  simp only [PiLp.add_apply, PiLp.smul_apply, axis_zero, drop_zero, smul_eq_mul]
  ring

theorem eq_zero_of_fderiv_squeeze (hβ : ContDiff ℝ ∞ β) (hb : ContDiff ℝ ∞ b)
    (hβ' : ∀ t, deriv β t ≠ 0) (hb0 : ∀ t, 0 < b t) {y w : E 4}
    (h : fderiv ℝ (squeeze β b) y w = 0) : w = 0 := by
  have h1 := fderiv_squeeze_zero hβ hb y w
  rw [h] at h1
  have h2 : w 0 = 0 := (mul_eq_zero.mp h1.symm).resolve_left (hβ' _)
  rw [fderiv_squeeze hβ hb, h2] at h
  simp only [mul_zero, zero_smul, zero_add, add_zero] at h
  have h3 : drop w = 0 := (smul_eq_zero.mp h).resolve_left (hb0 _).ne'
  exact eq_of_drop h2 (h3.trans (map_zero drop).symm)

end Squeeze

section Derivatives

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {m n : ℕ}

theorem smooth_comp {Φ : E m → E n} (hΦ : ContDiff ℝ ∞ Φ) {f : M → E m} (hf : Smooth f) :
    Smooth fun p => Φ (f p) := hΦ.contMDiff.comp hf

theorem dmap_comp {Φ : E m → E n} (hΦ : ContDiff ℝ ∞ Φ) {f : M → E m} (hf : Smooth f) (p : M)
    (v : TangentSpace (𝓡 2) p) : dmap (fun p => Φ (f p)) p v = fderiv ℝ Φ (f p) (dmap f p v) := by
  have h1 : MDifferentiableAt (𝓡 m) (𝓡 n) Φ (f p) :=
    ((hΦ.differentiable (by simp)) (f p)).mdifferentiableAt
  have h3 := mfderiv_comp p h1 (hf.mdifferentiableAt p)
  rw [mfderiv_eq_fderiv] at h3
  exact congrArg (fun L => L v) h3

theorem dfun_coord {f : M → E m} (hf : Smooth f) (i : Fin m) (p : M) (v : TangentSpace (𝓡 2) p) :
    dfun (fun p => f p i) p v = dmap f p v i := by
  have h1 : MDifferentiableAt (𝓡 m) 𝓘(ℝ, ℝ) (EuclideanSpace.proj (𝕜 := ℝ) i) (f p) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.mdifferentiableAt
  have h3 := mfderiv_comp p h1 (hf.mdifferentiableAt p)
  rw [mfderiv_eq_fderiv, (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv] at h3
  exact congrArg (fun L => L v) h3

end Derivatives

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

/-- Bounds of a smooth map and of its derivative on a compact set. -/
theorem exists_growth_on (g : Met M) {f : M → E 4} (hf : Smooth f) {K : Set M} (hK : IsCompact K) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ p ∈ K, 1 + ‖f p‖ ≤ c ∧
      ∀ v : TangentSpace (𝓡 2) p, ‖dmap f p v‖ ≤ c * √(g.inner p v v) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (ContMDiff.continuous hf).continuousOn
  obtain ⟨C, hC, hb⟩ := exists_bound_on_compact (isSmoothSym_met g) g.pos (isSmoothSym_gam hf) hK
  have h0 := Real.sqrt_nonneg C
  refine ⟨1 + |B| + √C, by linarith [abs_nonneg B], fun p hp => ⟨?_, fun v => ?_⟩⟩
  · linarith [hB p hp, le_abs_self B]
  · have h1 : ‖dmap f p v‖ ^ 2 ≤ C * g.inner p v v := by
      rw [← real_inner_self_eq_norm_sq]
      exact (le_abs_self _).trans (hb p hp v)
    calc ‖dmap f p v‖ ≤ √(C * g.inner p v v) := Real.le_sqrt_of_sq_le h1
      _ = √C * √(g.inner p v v) := Real.sqrt_mul hC.le _
      _ ≤ (1 + |B| + √C) * √(g.inner p v v) :=
        mul_le_mul_of_nonneg_right (by linarith [abs_nonneg B]) (Real.sqrt_nonneg _)

/-- Bounds on all sublevel sets of the first coordinate, nondecreasing in the level. -/
theorem exists_growth (g : Met M) {f : M → E 4} (hf : Smooth f)
    (hK : ∀ n : ℕ, IsCompact {p | f p 0 ≤ n}) :
    ∃ D : ℕ → ℝ, Monotone D ∧ (∀ n, 1 ≤ D n) ∧ ∀ (n : ℕ) (p : M), f p 0 ≤ n → 1 + ‖f p‖ ≤ D n ∧
      ∀ v : TangentSpace (𝓡 2) p, ‖dmap f p v‖ ≤ D n * √(g.inner p v v) := by
  choose c hc1 hc using fun n => exists_growth_on g hf (hK n)
  have h0 : ∀ n, 0 ≤ c n := fun n => zero_le_one.trans (hc1 n)
  have h1 : ∀ n, c n ≤ ∑ k ∈ Finset.range (n + 1), c k := fun n =>
    Finset.single_le_sum (fun k _ => h0 k) (Finset.self_mem_range_succ n)
  refine ⟨fun n => ∑ k ∈ Finset.range (n + 1), c k, fun a b hab => ?_,
    fun n => (hc1 n).trans (h1 n), fun n p hp => ⟨((hc n p hp).1).trans (h1 n), fun v => ?_⟩⟩
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (Nat.succ_le_succ hab)) fun k _ _ => h0 k
  · exact ((hc n p hp).2 v).trans (mul_le_mul_of_nonneg_right (h1 n) (Real.sqrt_nonneg _))

/-- The size of the part of the derivative of `squeeze` that comes from `b`. -/
theorem norm_part_le {b₀ b₁ c D S : ℝ} {y w : E 4} (hb₀ : 0 ≤ b₀) (h₀ : b₀ ≤ c) (h₁ : |b₁| ≤ c)
    (hD : 1 ≤ D) (hy : 1 + ‖y‖ ≤ D) (hw : ‖w‖ ≤ D * S) (hc : c * (8 * D ^ 2) = 1) :
    ‖b₀ • drop w + (b₁ * w 0) • drop y‖ ≤ S / 8 ∧ |b₁ * w 0| ≤ S / 8 := by
  have hc0 : 0 ≤ c := hb₀.trans h₀
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hw0 := norm_nonneg w
  have hy0 := norm_nonneg y
  have h1 : |b₁ * w 0| ≤ c * ‖w‖ := by
    rw [abs_mul]
    exact mul_le_mul h₁ (abs_coord_le w 0) (abs_nonneg _) hc0
  have h2 : c * ‖w‖ * D ≤ S / 8 := by
    have h3 : c * ‖w‖ * D ≤ c * (D * S) * D := by gcongr
    have h4 : c * (D * S) * D = c * (8 * D ^ 2) * (S / 8) := by ring
    rwa [h4, hc, one_mul] at h3
  have h5 : 0 ≤ c * ‖w‖ := mul_nonneg hc0 hw0
  refine ⟨?_, h1.trans ((le_mul_of_one_le_right h5 hD).trans h2)⟩
  calc ‖b₀ • drop w + (b₁ * w 0) • drop y‖ ≤ b₀ * ‖drop w‖ + |b₁ * w 0| * ‖drop y‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hb₀, Real.norm_eq_abs]
    _ ≤ c * ‖w‖ + c * ‖w‖ * ‖y‖ := by
        have h6 := norm_drop_le w
        have h7 := norm_drop_le y
        gcongr
    _ = c * ‖w‖ * (1 + ‖y‖) := by ring
    _ ≤ c * ‖w‖ * D := by gcongr
    _ ≤ S / 8 := h2

/-- The function `b` for an injective immersion whose first coordinate is nonnegative and has compact
sublevel sets. -/
theorem exists_squeeze (g : Met M) {f : M → E 4} (hf : Imm f) (hinj : Function.Injective f)
    (h0 : ∀ p, 0 ≤ f p 0) (hK : ∀ n : ℕ, IsCompact {p | f p 0 ≤ n}) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ t, 0 < b t) ∧ (∀ t, deriv b t < 0) ∧
      (∀ p, b (f p 0) * (1 + ‖f p‖) ≤ Real.exp (-f p 0)) ∧
      (∀ (p : M) (v : TangentSpace (𝓡 2) p),
        |deriv b (f p 0) * dmap f p v 0| ≤ √(g.inner p v v) / 2) ∧
      ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → Function.Injective β → (∀ t, deriv β t ≠ 0) →
        (∀ (p : M) (v : TangentSpace (𝓡 2) p),
          |deriv β (f p 0) * dmap f p v 0| ≤ √(g.inner p v v) / 2) →
        Imm (fun p => squeeze β b (f p)) ∧ Function.Injective (fun p => squeeze β b (f p)) ∧
          Short g (fun p => squeeze β b (f p)) := by
  obtain ⟨D, hD, hD1, hDb⟩ := exists_growth g hf.1 hK
  have hD0 : ∀ n, 0 < D n := fun n => zero_lt_one.trans_le (hD1 n)
  obtain ⟨b, hb, hb0, hb1, hbc⟩ := exists_profile (c := fun t => (8 * D ⌈t⌉₊ ^ 2)⁻¹)
    (fun s t hst => by
      have h1 := hD (Nat.ceil_mono hst)
      have h2 := hD0 ⌈s⌉₊
      dsimp only
      gcongr)
    (fun t => by
      have h2 := hD0 ⌈t⌉₊
      positivity)
  have hc0 : ∀ t : ℝ, 0 < (8 * D ⌈t⌉₊ ^ 2)⁻¹ := fun t => by
    have h2 := hD0 ⌈t⌉₊
    positivity
  have hexp : ∀ p, Real.exp (-f p 0) ≤ 1 := fun p =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h0 p))
  have hle : ∀ p, (8 * D ⌈f p 0⌉₊ ^ 2)⁻¹ * Real.exp (-f p 0) ≤ (8 * D ⌈f p 0⌉₊ ^ 2)⁻¹ := fun p =>
    mul_le_of_le_one_right (hc0 _).le (hexp p)
  have hpart := fun (p : M) (v : TangentSpace (𝓡 2) p) =>
    norm_part_le (b₀ := b (f p 0)) (b₁ := deriv b (f p 0)) (c := (8 * D ⌈f p 0⌉₊ ^ 2)⁻¹)
      (D := D ⌈f p 0⌉₊) (S := √(g.inner p v v)) (y := f p) (w := dmap f p v) (hb0 _).le
      ((hbc _).1.trans (hle p)) ((hbc _).2.trans (hle p)) (hD1 _) (hDb _ p (Nat.le_ceil _)).1
      ((hDb _ p (Nat.le_ceil _)).2 v)
      (inv_mul_cancel₀ (by have h2 := hD0 ⌈f p 0⌉₊; positivity))
  refine ⟨b, hb, hb0, hb1, fun p => ?_, fun p v => ?_, fun β hβ hβi hβ1 hβb => ⟨⟨?_, fun p => ?_⟩,
    (injective_squeeze hβi hb0).comp hinj, ?_, fun p v hv => ?_⟩⟩
  · have h1 := (hDb _ p (Nat.le_ceil _)).1
    have h2 := hD1 ⌈f p 0⌉₊
    have h3 := Real.exp_pos (-f p 0)
    have h4 : 1 + ‖f p‖ ≤ 8 * D ⌈f p 0⌉₊ ^ 2 := by nlinarith
    calc b (f p 0) * (1 + ‖f p‖)
        ≤ (8 * D ⌈f p 0⌉₊ ^ 2)⁻¹ * Real.exp (-f p 0) * (8 * D ⌈f p 0⌉₊ ^ 2) := by
          have h5 := (hbc (f p 0)).1
          have h6 := hc0 (f p 0)
          have h7 := norm_nonneg (f p)
          gcongr
      _ = Real.exp (-f p 0) := by
          have h8 := hD0 ⌈f p 0⌉₊
          field_simp
  · have h1 := (hpart p v).2
    have h2 := Real.sqrt_nonneg (g.inner p v v)
    linarith
  · exact smooth_comp (contDiff_squeeze hβ hb) hf.1
  · refine (injective_iff_map_eq_zero (dmap (fun p => squeeze β b (f p)) p)).mpr fun v hv => ?_
    rw [dmap_comp (contDiff_squeeze hβ hb) hf.1] at hv
    exact hf.2 p ((eq_zero_of_fderiv_squeeze hβ hb hβ1 hb0 hv).trans (map_zero (dmap f p)).symm)
  · exact smooth_comp (contDiff_squeeze hβ hb) hf.1
  · have h1 : 0 < √(g.inner p v v) := Real.sqrt_pos.mpr (g.pos p v hv)
    rw [dmap_comp (contDiff_squeeze hβ hb) hf.1, fderiv_squeeze hβ hb, real_inner_self_eq_norm_sq]
    refine (Real.lt_sqrt (norm_nonneg _)).mp ?_
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_axis, mul_one, Real.norm_eq_abs]
    linarith [(hpart p v).1, hβb p v]

end SurfaceEmbedding.ShortStart
