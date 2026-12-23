-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.RealizationCq.SlowFamily
public import SurfaceEmbedding.Proofs.RealizationCq.SecondLower

@[expose] public section

/-!
# Terms with the fast phase

A function `g(x, θ)` with the phase `θ = x₀ / z` has the derivative
`∂ᵢ g + (δᵢ₀ / z) ∂_θ g`. Terms with a factor `z` in front are small, and the leading terms converge
uniformly in the position and the phase.
-/

namespace SurfaceEmbedding.RealizationCq

open Set Topology Filter
open scoped ContDiff

section Derivatives

variable {n : ℕ}

/-- The derivative of `g(x, θ)` in the direction `i` of the position. -/
noncomputable def Dx (i : Fin 2) (g : E 2 × ℝ → E n) (w : E 2 × ℝ) : E n := fderiv ℝ g w (e i, 0)

/-- The derivative of `g(x, θ)` in the phase. -/
noncomputable def Dt (g : E 2 × ℝ → E n) (w : E 2 × ℝ) : E n := fderiv ℝ g w (0, 1)

/-- The derivative of `g(x, x₀ / z)` in the direction `i`, as a function of `(x, θ)`. -/
noncomputable def DD (i : Fin 2) (z : ℝ) (g : E 2 × ℝ → E n) (w : E 2 × ℝ) : E n :=
  fderiv ℝ g w (e i, e i 0 / z)

theorem DD_one (z : ℝ) (g : E 2 × ℝ → E n) : DD 1 z g = Dx 1 g := by
  funext w
  simp [DD, Dx, e]

theorem DD_zero (z : ℝ) (g : E 2 × ℝ → E n) (w : E 2 × ℝ) : DD 0 z g w = Dx 0 g w + z⁻¹ • Dt g w := by
  rw [DD, Dx, Dt, ← map_smul, ← map_add]
  congr 1
  simp [e]

/-- The map `x ↦ (x, x₀ / z)`. -/
noncomputable def withPhase (z : ℝ) : E 2 →L[ℝ] E 2 × ℝ :=
  (ContinuousLinearMap.id ℝ (E 2)).prod (z⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))

theorem withPhase_apply (z : ℝ) (x : E 2) : withPhase z x = (x, x 0 / z) := by
  simp [withPhase, div_eq_inv_mul]

theorem hasFDerivAt_phase {g : E 2 × ℝ → E n} {x : E 2} {z : ℝ}
    (h : DifferentiableAt ℝ g (x, x 0 / z)) :
    HasFDerivAt (fun y : E 2 => g (y, y 0 / z)) ((fderiv ℝ g (x, x 0 / z)).comp (withPhase z)) x := by
  have h1 : HasFDerivAt (withPhase z) (withPhase z) x := (withPhase z).hasFDerivAt
  have h2 : HasFDerivAt g (fderiv ℝ g (x, x 0 / z)) (withPhase z x) := by
    rw [withPhase_apply]
    exact h.hasFDerivAt
  have h3 := h2.comp x h1
  refine h3.congr_of_eventuallyEq (.of_forall fun y => ?_)
  rw [Function.comp_apply, withPhase_apply]

/-- The derivative of a finite sum of terms with the fast phase. -/
theorem pdv_fast {W : Set (E 2)} (hW : IsOpen W) {H G : E 2 → E n} {S : Finset ℕ} {c : ℕ → ℝ}
    {g : ℕ → E 2 × ℝ → E n} {z : ℝ} (hH : ∀ x ∈ W, H x = G x + ∑ j ∈ S, c j • g j (x, x 0 / z))
    (hG : ∀ x ∈ W, DifferentiableAt ℝ G x)
    (hg : ∀ j ∈ S, ∀ x ∈ W, DifferentiableAt ℝ (g j) (x, x 0 / z)) (i : Fin 2) :
    ∀ x ∈ W, pdv i H x = pdv i G x + ∑ j ∈ S, c j • DD i z (g j) (x, x 0 / z) := by
  intro x hx
  have h1 : H =ᶠ[𝓝 x] fun y => G y + ∑ j ∈ S, c j • g j (y, y 0 / z) := by
    filter_upwards [hW.mem_nhds hx] with y hy using hH y hy
  have h2 := (hG x hx).hasFDerivAt.add (HasFDerivAt.fun_sum (u := S) fun j hj =>
    (hasFDerivAt_phase (hg j hj x hx)).const_smul (c j))
  rw [pdv, h1.fderiv_eq]
  have h3 : fderiv ℝ (fun y => G y + ∑ j ∈ S, c j • g j (y, y 0 / z)) x = _ := h2.fderiv
  rw [h3]
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply, withPhase_apply]
  rfl

theorem hasDerivAt_phase {g : E 2 × ℝ → E n} {x : E 2} {θ : ℝ} (h : DifferentiableAt ℝ g (x, θ)) :
    HasDerivAt (fun t => g (x, t)) (Dt g (x, θ)) θ :=
  h.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_const θ x).prodMk (hasDerivAt_id θ))

theorem pdv_slice {g : E 2 × ℝ → E n} {x : E 2} {θ : ℝ} (h : DifferentiableAt ℝ g (x, θ)) (i : Fin 2) :
    pdv i (fun y => g (y, θ)) x = Dx i g (x, θ) := by
  have h1 : HasFDerivAt (fun y : E 2 => (y, θ)) (ContinuousLinearMap.inl ℝ (E 2) ℝ) x :=
    hasFDerivAt_prodMk_left x θ
  have h2 : HasFDerivAt (fun y => g (y, θ)) ((fderiv ℝ g (x, θ)).comp
      (ContinuousLinearMap.inl ℝ (E 2) ℝ)) x := h.hasFDerivAt.comp x h1
  rw [pdv, h2.fderiv]
  rfl

/-- The derivatives in the position and the phase commute. -/
theorem Dt_Dx {g : E 2 × ℝ → E n} {w : E 2 × ℝ} (h : ContDiffAt ℝ ∞ g w) (i : Fin 2) :
    Dt (Dx i g) w = Dx i (Dt g) w := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ g) w :=
    (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have key : ∀ u v : E 2 × ℝ, fderiv ℝ (fun w => fderiv ℝ g w u) w v = fderiv ℝ (fderiv ℝ g) w v u := by
    intro u v
    have h2 := fderiv_clm_apply h1 (differentiableAt_const u)
    rw [h2]
    simp
  change fderiv ℝ (fun w => fderiv ℝ g w (e i, 0)) w (0, 1) =
    fderiv ℝ (fun w => fderiv ℝ g w (0, 1)) w (e i, 0)
  rw [key, key]
  exact h.isSymmSndFDerivAt (by simp) _ _

theorem contDiffAt_Dx {g : E 2 × ℝ → E n} {w : E 2 × ℝ} (h : ContDiffAt ℝ ∞ g w) (i : Fin 2) :
    ContDiffAt ℝ ∞ (Dx i g) w := (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem contDiffAt_Dt {g : E 2 × ℝ → E n} {w : E 2 × ℝ} (h : ContDiffAt ℝ ∞ g w) :
    ContDiffAt ℝ ∞ (Dt g) w := (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- The second derivative in the fast direction. -/
theorem DD_zero_zero {g : E 2 × ℝ → E n} {w : E 2 × ℝ} (h : ContDiffAt ℝ ∞ g w) (z : ℝ) :
    DD 0 z (DD 0 z g) w =
      Dx 0 (Dx 0 g) w + z⁻¹ • (Dx 0 (Dt g) w + Dt (Dx 0 g) w) + (z⁻¹ * z⁻¹) • Dt (Dt g) w := by
  have h0 : DD 0 z g = fun w => Dx 0 g w + z⁻¹ • Dt g w := funext (DD_zero z g)
  have h1 := (contDiffAt_Dx h 0).differentiableAt (by simp)
  have h2 := (contDiffAt_Dt h).differentiableAt (by simp)
  have h3 : fderiv ℝ (DD 0 z g) w = fderiv ℝ (Dx 0 g) w + z⁻¹ • fderiv ℝ (Dt g) w := by
    rw [h0]
    exact (h1.hasFDerivAt.add (h2.hasFDerivAt.const_smul z⁻¹)).fderiv
  rw [DD_zero]
  simp only [Dx, Dt] at h3 ⊢
  rw [h3]
  simp only [add_apply, smul_apply]
  module

variable {s : ℝ → ℝ} {k : ℕ} {S : Set (E 2 × ℝ)} {g : ℝ → E 2 × ℝ → E n}

theorem fam_Dx (h : Fam ⊤ (sw s k) S g) (i : Fin 2) : Fam ⊤ (sw s (k + 1)) S fun z => Dx i (g z) :=
  h.sw_fderiv.clm (ContinuousLinearMap.apply ℝ (E n) ((e i, 0) : E 2 × ℝ))

theorem fam_Dt (h : Fam ⊤ (sw s k) S g) : Fam ⊤ (sw s (k + 1)) S fun z => Dt (g z) :=
  h.sw_fderiv.clm (ContinuousLinearMap.apply ℝ (E n) ((0, 1) : E 2 × ℝ))

/-- A term with a factor `O(z)` is small, if the scale is a small power of `z`. -/
theorem small_term {σ : ℝ} {K : Set (E 2)} (h : Fam ⊤ (sw (pw σ) k) (K ×ˢ (univ : Set ℝ)) g)
    (hk : σ * k < 1) {c : ℝ → ℝ} (hc : ∀ᶠ z in 𝓝[>] (0 : ℝ), |c z| ≤ z) :
    TendstoUniformlyOn (fun z x => c z • g z (x, x 0 / z)) 0 (𝓝[>] 0) K := by
  obtain ⟨C, hC⟩ := h.bound 0 le_top
  refine unif_of_le (g := fun z => |C| * pw (1 - σ * k) z) ?_
    (by simpa using (tendsto_pw (a := 1 - σ * k) (by linarith)).const_mul |C|)
  filter_upwards [hC, hc, eventually_unit] with z h1 h2 hz x hx
  have h3 := h1 (x, x 0 / z) ⟨hx, mem_univ _⟩
  have h4 : sw (pw σ) k 0 z = (pw (σ * k) z)⁻¹ := by rw [sw, zero_add, pw_pow _ _ hz.1]
  rw [norm_iteratedFDeriv_zero, h4] at h3
  have h5 := inv_pos.2 (pw_pos (σ * k) hz.1)
  rw [norm_smul, Real.norm_eq_abs]
  calc |c z| * ‖g z (x, x 0 / z)‖ ≤ z * (|C| * (pw (σ * k) z)⁻¹) :=
        mul_le_mul h2 (h3.trans (mul_le_mul_of_nonneg_right (le_abs_self C) h5.le)) (norm_nonneg _)
          hz.1.le
    _ = |C| * pw (1 - σ * k) z := by
        rw [pw_sub _ _ hz.1, pw_one, id]
        ring

end Derivatives

section Uniform

variable {α X : Type*} [NormedAddCommGroup X] {K : Set α} {f f' : ℝ → α → X}

theorem unif_add (h : TendstoUniformlyOn f 0 (𝓝[>] 0) K) (h' : TendstoUniformlyOn f' 0 (𝓝[>] 0) K) :
    TendstoUniformlyOn (fun z x => f z x + f' z x) 0 (𝓝[>] 0) K := by
  have h1 := h.add h'
  rwa [add_zero] at h1

theorem unif_sum {ι : Type*} {S : Finset ι} {w : ι → ℝ → α → X}
    (h : ∀ j ∈ S, TendstoUniformlyOn (w j) 0 (𝓝[>] 0) K) :
    TendstoUniformlyOn (fun z x => ∑ j ∈ S, w j z x) 0 (𝓝[>] 0) K := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => .of_forall fun z x _ => by simpa using hε
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact unif_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

/-- Uniform convergence to zero can be tested along ultrafilters. -/
theorem unif_of_ultrafilter (h : ∀ 𝒰 : Ultrafilter (ℝ × α), (𝒰 : Filter (ℝ × α)) ≤ 𝓝[>] (0 : ℝ) ×ˢ 𝓟 K →
    Tendsto (fun s : ℝ × α => f s.1 s.2) 𝒰 (𝓝 0)) : TendstoUniformlyOn f 0 (𝓝[>] 0) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ) ×ˢ 𝓟 K, dist 0 (f s.1 s.2) < ε := by
    refine mem_iff_ultrafilter.2 fun 𝒰 hle => ?_
    filter_upwards [(Metric.tendsto_nhds.1 (h 𝒰 hle)) ε hε] with s hs
    rwa [dist_comm]
  exact eventually_prod_principal_iff.1 h1

/-- The leading terms: a function that is continuous and periodic in the phase, along maps that converge
uniformly. -/
theorem main_conv {Y : Type*} [NormedAddCommGroup Y] {Φ : Y → ℝ → X} {O : Set Y}
    (hper : ∀ y ∈ O, Function.Periodic (Φ y) (2 * Real.pi))
    (hcont : ∀ y ∈ O, ∀ θ, ContinuousAt (fun w : Y × ℝ => Φ w.1 w.2) (y, θ)) {K : Set (E 2)}
    (hK : IsCompact K) {u : E 2 → Y} (hu : ContinuousOn u K) (huO : ∀ x ∈ K, u x ∈ O)
    {v : ℝ → E 2 → Y} (hvO : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ K, v z x ∈ O)
    (hv : TendstoUniformlyOn (fun z x => v z x - u x) 0 (𝓝[>] 0) K) :
    TendstoUniformlyOn (fun z x => Φ (v z x) (x 0 / z) - Φ (u x) (x 0 / z)) 0 (𝓝[>] 0) K := by
  refine unif_of_ultrafilter fun 𝒰 hle => ?_
  have hz : Tendsto Prod.fst (𝒰 : Filter (ℝ × E 2)) (𝓝[>] 0) := tendsto_fst.mono_left hle
  have hxK : ∀ᶠ s in (𝒰 : Filter (ℝ × E 2)), s.2 ∈ K :=
    (tendsto_snd.mono_left hle) (mem_principal_self K)
  obtain ⟨x₀, hx₀, hx⟩ := hK.ultrafilter_le_nhds (𝒰.map Prod.snd)
    (le_principal_iff.2 (mem_map.2 hxK))
  set ϑ : ℝ × E 2 → ℝ := fun s => toIcoMod Real.two_pi_pos 0 (s.2 0 / s.1) with hϑ
  obtain ⟨θ₀, -, hθ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).ultrafilter_le_nhds
    (𝒰.map ϑ) (by
      have h2 : ∀ᶠ s in (𝒰 : Filter (ℝ × E 2)), ϑ s ∈ Icc (0 : ℝ) (2 * Real.pi) :=
        .of_forall fun s => by
          have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 (s.2 0 / s.1)
          exact ⟨h1.1, by simpa using h1.2.le⟩
      exact le_principal_iff.2 (mem_map.2 h2))
  have hθ' : Tendsto ϑ 𝒰 (𝓝 θ₀) := hθ
  have hx' : Tendsto Prod.snd (𝒰 : Filter (ℝ × E 2)) (𝓝[K] x₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hx, hxK⟩
  have h1 : Tendsto (fun s : ℝ × E 2 => u s.2) 𝒰 (𝓝 (u x₀)) := (hu x₀ hx₀).tendsto.comp hx'
  have h2 : Tendsto (fun s : ℝ × E 2 => v s.1 s.2) 𝒰 (𝓝 (u x₀)) := by
    simpa using (tendsto_of_unif hv hz (x := id) hxK).add h1
  have h3 := (hcont (u x₀) (huO x₀ hx₀) θ₀).tendsto
  have h4 := (h3.comp (h2.prodMk_nhds hθ')).sub (h3.comp (h1.prodMk_nhds hθ'))
  rw [sub_self] at h4
  refine h4.congr' ?_
  filter_upwards [hz.eventually hvO, hxK] with s h5 h6
  exact congrArg₂ (· - ·) ((hper _ (h5 _ h6)).sub_zsmul_eq _) ((hper _ (huO _ h6)).sub_zsmul_eq _)

end Uniform

end SurfaceEmbedding.RealizationCq
