-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.TensorBasics
public import SurfaceEmbedding.Proofs.Join
public import SurfaceEmbedding.Proofs.GaussFormula

@[expose] public section

/-!
# The bump

The function `t N⁻² (2 - cos (N y₀) - cos (N y₁))` is `C¹`-small for large `N`. At the origin its
first derivatives vanish and its Hessian is `t` times the identity.
-/

namespace SurfaceEmbedding.ClosedStarting

open Set Topology Manifold Filter
open scoped Manifold ContDiff

/-- The bump on the plane. -/
noncomputable def wave (t N : ℝ) (y : E 2) : ℝ :=
  t / N ^ 2 * (2 - Real.cos (N * y 0) - Real.cos (N * y 1))

/-- The derivative of the bump. -/
noncomputable def waveD (t N : ℝ) (y : E 2) : E 2 →L[ℝ] ℝ :=
  (t / N * Real.sin (N * y 0)) • EuclideanSpace.proj 0 +
    (t / N * Real.sin (N * y 1)) • EuclideanSpace.proj 1

variable {t N : ℝ}

theorem contDiff_wave : ContDiff ℝ ∞ (wave t N) := by
  unfold wave
  fun_prop

theorem hasFDerivAt_wave (hN : N ≠ 0) (y : E 2) : HasFDerivAt (wave t N) (waveD t N y) y := by
  have h1 : ∀ i : Fin 2, HasFDerivAt (fun y : E 2 => Real.cos (N * y i))
      (-Real.sin (N * y i) • N • (EuclideanSpace.proj i : E 2 →L[ℝ] ℝ)) y := fun i =>
    (((EuclideanSpace.proj i : E 2 →L[ℝ] ℝ).hasFDerivAt (x := y)).const_mul N).cos
  have h2 := (((h1 0).const_sub 2).sub (h1 1)).const_mul (t / N ^ 2)
  refine h2.congr_fderiv ?_
  ext v
  simp [waveD]
  field_simp

theorem abs_wave_le (ht : 0 ≤ t) (y : E 2) : |wave t N y| ≤ 4 * t / N ^ 2 := by
  have h1 := Real.abs_cos_le_one (N * y 0)
  have h2 := Real.abs_cos_le_one (N * y 1)
  rw [abs_le] at h1 h2
  have h3 : 0 ≤ t / N ^ 2 := by positivity
  rw [wave, abs_of_nonneg (mul_nonneg h3 (by linarith))]
  calc t / N ^ 2 * (2 - Real.cos (N * y 0) - Real.cos (N * y 1)) ≤ t / N ^ 2 * 4 :=
        mul_le_mul_of_nonneg_left (by linarith) h3
    _ = 4 * t / N ^ 2 := by ring

theorem abs_waveD_le (ht : 0 ≤ t) (hN : 0 < N) (y v : E 2) : |waveD t N y v| ≤ 2 * t / N * ‖v‖ := by
  have h1 : ∀ i : Fin 2, |t / N * Real.sin (N * y i) * v i| ≤ t / N * ‖v‖ := by
    intro i
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ t / N by positivity)]
    have h2 : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
    calc t / N * |Real.sin (N * y i)| * |v i| ≤ t / N * 1 * ‖v‖ := by
          gcongr
          exact Real.abs_sin_le_one _
      _ = t / N * ‖v‖ := by ring
  have h3 : waveD t N y v =
      t / N * Real.sin (N * y 0) * v 0 + t / N * Real.sin (N * y 1) * v 1 := by
    simp [waveD]
  rw [h3]
  calc _ ≤ t / N * ‖v‖ + t / N * ‖v‖ := (abs_add_le _ _).trans (add_le_add (h1 0) (h1 1))
    _ = 2 * t / N * ‖v‖ := by ring

theorem waveD_e (y : E 2) (i : Fin 2) : waveD t N y (e i) = t / N * Real.sin (N * y i) := by
  fin_cases i <;> simp [waveD, e]

section Jet

variable {k : ℕ} {u u' : E 2 → E k} {x₀ : E 2} {a : E k}

theorem hasFDerivAt_wave_smul (hN : N ≠ 0) (a : E k) (x₀ x : E 2) :
    HasFDerivAt (fun x => wave t N (x - x₀) • a) ((waveD t N (x - x₀)).smulRight a) x := by
  have h1 : HasFDerivAt (fun x => x - x₀) (ContinuousLinearMap.id ℝ (E 2)) x :=
    (hasFDerivAt_id x).sub_const x₀
  exact ((hasFDerivAt_wave hN (x - x₀)).comp x h1).smul_const a

theorem pdv_add_wave (hN : N ≠ 0) {x : E 2} (hu : DifferentiableAt ℝ u x) (i : Fin 2) :
    pdv i (fun x => u x + wave t N (x - x₀) • a) x =
      pdv i u x + (t / N * Real.sin (N * (x i - x₀ i))) • a := by
  rw [pdv, (hu.hasFDerivAt.fun_add (hasFDerivAt_wave_smul hN a x₀ x)).fderiv, add_apply,
    ContinuousLinearMap.smulRight_apply, waveD_e]
  rfl

theorem pdv_sin (hN : N ≠ 0) (i j : Fin 2) :
    pdv i (fun x => (t / N * Real.sin (N * (x j - x₀ j))) • a) x₀ =
      (if i = j then t else 0) • a := by
  have h1 : HasFDerivAt (fun x : E 2 => x j - x₀ j) (EuclideanSpace.proj j : E 2 →L[ℝ] ℝ) x₀ :=
    ((EuclideanSpace.proj j : E 2 →L[ℝ] ℝ).hasFDerivAt (x := x₀)).sub_const (x₀ j)
  have h2 := (((h1.const_mul N).sin).const_mul (t / N)).smul_const a
  rw [pdv, h2.fderiv]
  by_cases hij : i = j
  · subst hij
    simp [e, hN]
  · simp [e, hij, Ne.symm hij]

/-- The jet of order two of a map with the bump added near `x₀`. -/
theorem jet_add_wave (hN : N ≠ 0) (hu : ContDiffAt ℝ ∞ u x₀)
    (h : u' =ᶠ[𝓝 x₀] fun x => u x + wave t N (x - x₀) • a) :
    (∀ i, pdv i u' x₀ = pdv i u x₀) ∧
      ∀ i j, pdv i (pdv j u') x₀ = pdv i (pdv j u) x₀ + (if i = j then t else 0) • a := by
  have h1 : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ u x := by
    filter_upwards [(hu.of_le (m := 1) (by simp)).eventually (by simp)] with x hx
    exact hx.differentiableAt (by simp)
  have h2 : ∀ i, pdv i u' =ᶠ[𝓝 x₀] fun x =>
      pdv i u x + (t / N * Real.sin (N * (x i - x₀ i))) • a := by
    intro i
    filter_upwards [h.eventuallyEq_nhds, h1] with x hx hx'
    rw [pdv_congr hx, pdv_add_wave hN hx']
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rw [(h2 i).eq_of_nhds]
    simp
  · rw [pdv_congr (h2 j), ← pdv_sin (x₀ := x₀) (a := a) hN i j]
    have h3 : DifferentiableAt ℝ (fun x : E 2 => (t / N * Real.sin (N * (x j - x₀ j))) • a) x₀ := by
      fun_prop
    rw [pdv, fderiv_fun_add (differentiableAt_pdv hu j) h3]
    rfl

end Jet

section Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {k : ℕ} {w : M → E k} {ψ : M → E 2}

theorem smooth_add_wave (hw : Smooth w) (hψ : Smooth ψ) (a : E k) :
    Smooth fun q => w q + wave t N (ψ q) • a :=
  ContMDiff.add hw ((contDiff_wave.smul contDiff_const).contMDiff.comp hψ)

theorem dmap_add_wave (hN : N ≠ 0) (hw : Smooth w) (hψ : Smooth ψ) (a : E k) (q : M)
    (v : TangentSpace (𝓡 2) q) : dmap (fun q => w q + wave t N (ψ q) • a) q v =
      dmap w q v + waveD t N (ψ q) (dmap ψ q v) • a := by
  have h1 : HasMFDerivAt (𝓡 2) (𝓡 k) (fun y => wave t N y • a) (ψ q)
      ((waveD t N (ψ q)).smulRight a) :=
    ((hasFDerivAt_wave hN (ψ q)).smul_const a).hasMFDerivAt
  have h2 := h1.comp q (hψ.mdifferentiableAt q).hasMFDerivAt
  have h3 := (hw.mdifferentiableAt q).hasMFDerivAt.add h2
  have h4 : mfderiv (𝓡 2) (𝓡 k) (fun q => w q + wave t N (ψ q) • a) q = _ := h3.mfderiv
  rw [dmap, h4]
  rfl

theorem norm_dmap_wave_le (ht : 0 ≤ t) (hN : 0 < N) (hw : Smooth w) (hψ : Smooth ψ) {a : E k}
    (ha : ‖a‖ = 1) (q : M) (v : TangentSpace (𝓡 2) q) :
    ‖dmap (fun q => w q + wave t N (ψ q) • a) q v - dmap w q v‖ ^ 2 ≤
      (2 * t / N) ^ 2 * ‖dmap ψ q v‖ ^ 2 := by
  rw [dmap_add_wave hN.ne' hw hψ, add_sub_cancel_left, norm_smul, ha, mul_one, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (abs_waveD_le ht hN _ _) 2

omit [TopologicalSpace M] [ChartedSpace (E 2) M] in
theorem dist_wave_le (ht : 0 ≤ t) {a : E k} (ha : ‖a‖ = 1) (q : M) :
    dist (w q + wave t N (ψ q) • a) (w q) ≤ 4 * t / N ^ 2 := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, ha, mul_one]
  exact abs_wave_le ht _

end Surface

/-- The bump is `C¹`-small for large `N`. -/
theorem exists_large (t C : ℝ) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h2 : 0 < δ₂) :
    ∃ N : ℝ, 0 < N ∧ 4 * t / N ^ 2 < δ₁ ∧ (2 * t / N) ^ 2 * C < δ₂ := by
  have h3 : Tendsto (fun N : ℝ => 4 * t / N ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h4 : Tendsto (fun N : ℝ => (2 * t / N) ^ 2 * C) atTop (𝓝 0) := by
    have h5 : Tendsto (fun N : ℝ => 2 * t / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (h5.pow 2).mul_const C
  obtain ⟨N, h6, h7, h8⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((h3.eventually_lt_const h1).and (h4.eventually_lt_const h2))).exists
  exact ⟨N, h6, h7, h8⟩

end SurfaceEmbedding.ClosedStarting
