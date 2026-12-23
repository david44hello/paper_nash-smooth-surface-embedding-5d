-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.HeightLift.Parts

@[expose] public section

/-!
# Star-shaped circles

If a plane projection of a map on a level, divided by its norm, is injective and an immersion, then the
map is joined to a standard map. This is used on the two sides of a critical level.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

/-- The unit vector in the direction of `v`. -/
noncomputable def nrm (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1 / √(v.1 ^ 2 + v.2 ^ 2), v.2 / √(v.1 ^ 2 + v.2 ^ 2))

theorem sq_add_sq_pos {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  by_contra h
  have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  exact hv (Prod.ext h1 h2)

theorem nrm_smul {k : ℝ} (hk : 0 < k) (v : ℝ × ℝ) : nrm (k * v.1, k * v.2) = nrm v := by
  have h1 : √((k * v.1) ^ 2 + (k * v.2) ^ 2) = k * √(v.1 ^ 2 + v.2 ^ 2) := by
    rw [show (k * v.1) ^ 2 + (k * v.2) ^ 2 = k ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  simp only [nrm, h1]
  rw [mul_div_mul_left _ _ hk.ne', mul_div_mul_left _ _ hk.ne']

theorem nrm_sq {v : ℝ × ℝ} (hv : v ≠ 0) : (nrm v).1 ^ 2 + (nrm v).2 ^ 2 = 1 := by
  have h := sq_add_sq_pos hv
  simp only [nrm, div_pow, Real.sq_sqrt h.le]
  rw [← add_div, div_self h.ne']

theorem abs_nrm_fst_le (v : ℝ × ℝ) : |(nrm v).1| ≤ 1 := by
  simp only [nrm, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_one_of_le₀ (Real.abs_le_sqrt ?_) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg v.2]

theorem contDiffAt_nrm {v : ℝ × ℝ} (hv : v ≠ 0) : ContDiffAt ℝ ∞ nrm v := by
  have h := sq_add_sq_pos hv
  have h1 : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ => √(v.1 ^ 2 + v.2 ^ 2)) v :=
    ContDiffAt.sqrt (by fun_prop) h.ne'
  have h2 : √(v.1 ^ 2 + v.2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  exact (contDiffAt_fst.div h1 h2).prodMk (contDiffAt_snd.div h1 h2)

theorem eventually_contDiffAt_nrm {v : ℝ × ℝ} (hv : v ≠ 0) : ∀ᶠ w in 𝓝 v, ContDiffAt ℝ ∞ nrm w := by
  filter_upwards [isOpen_ne.mem_nhds hv] with w hw using contDiffAt_nrm hw

/-- Equal directions. -/
theorem exists_pos_of_nrm_eq {v w : ℝ × ℝ} (hv : v ≠ 0) (hw : w ≠ 0) (h : nrm v = nrm w) :
    ∃ k > 0, w.1 = k * v.1 ∧ w.2 = k * v.2 := by
  have a := Real.sqrt_pos.mpr (sq_add_sq_pos hv)
  have b := Real.sqrt_pos.mpr (sq_add_sq_pos hw)
  have h1 : v.1 / √(v.1 ^ 2 + v.2 ^ 2) = w.1 / √(w.1 ^ 2 + w.2 ^ 2) := congrArg Prod.fst h
  have h2 : v.2 / √(v.1 ^ 2 + v.2 ^ 2) = w.2 / √(w.1 ^ 2 + w.2 ^ 2) := congrArg Prod.snd h
  refine ⟨√(w.1 ^ 2 + w.2 ^ 2) / √(v.1 ^ 2 + v.2 ^ 2), div_pos b a, ?_, ?_⟩
  · field_simp at h1 ⊢
    linarith
  · field_simp at h2 ⊢
    linarith

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

section Paths

variable [IsManifold (𝓡 2) ∞ M] {h : M → ℝ} (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A family from which a nice map can be recovered is nice and injective. -/
theorem isoIn_of_recover {K : Set M} {S : Set (ℝ × ℝ × ℝ)} {X Y : M → ℝ × ℝ × ℝ} {e : M → W}
    (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    (he : ∀ p ∈ K, Nice h (fun _ => e) 0 p) (hi : InjOn e K) {F : ℝ → M → ℝ × ℝ × ℝ}
    (hF : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, SmF F τ p) {R : ℝ × ℝ × ℝ → W}
    (hR : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ᶠ v in 𝓝 (F τ p), ContDiffAt ℝ ∞ R v)
    (hRe : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ᶠ z : ℝ × M in 𝓝 (τ, p), R (F z.1 z.2) = e z.2)
    (h0 : ∀ q, F 0 q = X q) (h1 : ∀ q, F 1 q = Y q)
    (hS : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, F τ p ∈ S) : IsoIn h K S X Y := by
  refine ⟨F, fun τ hτ p hp => ?_, fun τ hτ p hp q hq hpq => hi hp hq ?_,
    fun p _ => Eventually.of_forall h0, fun p _ => Eventually.of_forall h1, hS⟩
  · refine Nice.recover (e := fun _ => e) ((he p hp).const_any hh τ) (hF τ hτ p hp)
      (R := fun y => R y.2.2) ?_ ?_
    · have h2 : Tendsto (fun y : ℝ × ℝ × (ℝ × ℝ × ℝ) => y.2.2) (𝓝 (τ, h p, F τ p)) (𝓝 (F τ p)) :=
        (continuous_snd.comp continuous_snd).continuousAt
      filter_upwards [h2.eventually (hR τ hτ p hp)] with y hy
      exact hy.comp y contDiffAt_snd.snd
    · exact hRe τ hτ p hp
  · have a := (hRe τ hτ p hp).self_of_nhds
    have b := (hRe τ hτ q hq).self_of_nhds
    simp only at a b
    rw [← a, ← b, hpq]

/-- The projection used for one circle. -/
def projA (μ : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ := (v.1, v.2.2 + μ * v.2.1)

theorem contDiff_projA (μ : ℝ) : ContDiff ℝ ∞ (projA μ) := by unfold projA; fun_prop

theorem combo_lt {τ a b : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (ha : a < 4) (hb : b ≤ 1) :
    (1 - τ) * a + τ * b < 4 := by
  have h0 := hτ.1
  have h2 := mul_le_mul_of_nonneg_left hb h0
  rcases hτ.2.eq_or_lt with h5 | h5
  · rw [h5]; linarith
  · have := mul_lt_mul_of_pos_left ha (sub_pos.mpr h5)
    linarith

theorem one_sub_add_pos {τ k : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hk : 0 < k) : 0 < (1 - τ) + τ * k := by
  rcases hτ.1.eq_or_lt with h | h
  · rw [← h]; norm_num
  · have := mul_pos h hk
    linarith [hτ.2]

theorem norm_eventually_pos {v : ℝ × ℝ} {τ : ℝ} (hv : v ≠ 0) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (τ, v), z.2 ≠ 0 ∧ 0 < (1 - z.1) + z.1 * (√(z.2.1 ^ 2 + z.2.2 ^ 2))⁻¹ := by
  have hpos := Real.sqrt_pos.mpr (sq_add_sq_pos hv)
  have h1 : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => (1 - z.1) + z.1 * (√(z.2.1 ^ 2 + z.2.2 ^ 2))⁻¹)
      (τ, v) := by
    refine (continuousAt_const.sub continuousAt_fst).add (continuousAt_fst.mul (ContinuousAt.inv₀ ?_ ?_))
    · fun_prop
    · exact hpos.ne'
  have h2 := h1.eventually_mem (Ioi_mem_nhds (one_sub_add_pos hτ (inv_pos.mpr hpos)))
  have h3 : ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (τ, v), z.2 ≠ 0 :=
    (continuousAt_snd (p := (τ, v))).eventually_ne hv
  filter_upwards [h2, h3] with z a b using ⟨b, a⟩

/-- A map with a star-shaped projection to a plane is joined to one circle. -/
theorem isoIn_star {K : Set M} {X : M → ℝ × ℝ × ℝ} (μ : ℝ)
    (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) (hX : ∀ p ∈ K, SmF (fun _ => X) 0 p)
    (hw : ∀ p ∈ K, projA μ (X p) ≠ 0) (hX4 : ∀ p ∈ K, (X p).1 < 4)
    (he : ∀ p ∈ K, Nice h (fun _ q => nrm (projA μ (X q))) 0 p)
    (hi : InjOn (fun q => nrm (projA μ (X q))) K) :
    ∃ Y, IsoIn h K {v | v.1 < 4} X Y ∧ ∀ p ∈ K, ∀ᶠ q in 𝓝 p, OnCirc (Y q) := by
  have hc : ∀ p ∈ K, ContinuousAt X p := fun p hp => (hX p hp).of_const.self_of_nhds.continuousAt
  have hw' : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, projA μ (X q) ≠ 0 := fun p hp =>
    ((contDiff_projA μ).continuous.continuousAt.comp (hc p hp)).eventually_ne (hw p hp)
  -- first flatten to the plane
  set G₁ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun y =>
    (y.2.1, (1 - y.1) * y.2.2.1, y.2.2.2 + μ * y.2.2.1 - μ * ((1 - y.1) * y.2.2.1)) with hG₁
  have hG₁s : ContDiff ℝ ∞ G₁ := by fun_prop
  set r : ℝ × ℝ × ℝ → ℝ := fun v => √((projA μ v).1 ^ 2 + (projA μ v).2 ^ 2) with hr
  set G₂ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun y =>
    ((1 - y.1) * (((1 - y.1) + y.1 * (r y.2)⁻¹) * (projA μ y.2).1),
      y.1 * (((1 - y.1) + y.1 * (r y.2)⁻¹) * (projA μ y.2).1),
      ((1 - y.1) + y.1 * (r y.2)⁻¹) * (projA μ y.2).2) with hG₂
  have hsm : ∀ {G : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ} {τ : ℝ} {p : M}, p ∈ K →
      (∀ᶠ y in 𝓝 (τ, X p), ContDiffAt ℝ ∞ G y) → SmF (fun τ q => G (τ, X q)) τ p := by
    intro G τ p hp hG
    have h1 : Tendsto (fun z : ℝ × M => (z.1, X z.2)) (𝓝 (τ, p)) (𝓝 (τ, X p)) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := X) (hc p hp) continuousAt_snd)
    have h2 : SmF (fun _ => X) τ p := smF_const (hX p hp).of_const
    filter_upwards [h1.eventually hG, h2] with z a b
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × (ℝ × ℝ × ℝ))) z (g := G) a.contMDiffAt
      (contMDiffAt_fst.prodMk_space b)
  have s1 : IsoIn h K {v | v.1 < 4} X fun q => G₁ (1, X q) := by
    refine isoIn_of_recover hh he hi (F := fun τ q => G₁ (τ, X q))
      (fun τ _ p hp => hsm hp (Eventually.of_forall fun y => hG₁s.contDiffAt))
      (R := fun v => nrm (projA μ v)) ?_ ?_ ?_ (fun _ => rfl) ?_
    · intro τ _ p hp
      have h1 : projA μ (G₁ (τ, X p)) = projA μ (X p) := by simp only [projA, hG₁]; ext <;> simp
      have h2 : ∀ᶠ v in 𝓝 (G₁ (τ, X p)), projA μ v ≠ 0 :=
        (contDiff_projA μ).continuous.continuousAt.eventually_ne (by rw [h1]; exact hw p hp)
      filter_upwards [h2] with v hv
      exact (contDiffAt_nrm hv).comp v (contDiff_projA μ).contDiffAt
    · intro τ _ p _
      refine Eventually.of_forall fun z => ?_
      have h1 : projA μ (G₁ (z.1, X z.2)) = projA μ (X z.2) := by
        simp only [projA, hG₁]; ext <;> simp
      simp only [h1]
    · intro q
      simp only [hG₁]
      ext <;> simp
    · intro τ _ p hp
      exact hX4 p hp
  have s2 : IsoIn h K {v | v.1 < 4} (fun q => G₁ (1, X q)) fun q => G₂ (1, X q) := by
    refine isoIn_of_recover hh he hi (F := fun τ q => G₂ (τ, X q)) ?_
      (R := fun v => nrm (v.1 + v.2.1, v.2.2)) ?_ ?_ ?_ (fun _ => rfl) ?_
    · intro τ hτ p hp
      refine hsm hp ?_
      have h1 : ∀ᶠ y : ℝ × (ℝ × ℝ × ℝ) in 𝓝 (τ, X p), projA μ y.2 ≠ 0 :=
        ((contDiff_projA μ).continuous.comp continuous_snd).continuousAt.eventually_ne (hw p hp)
      filter_upwards [h1] with y hy
      have h2 := sq_add_sq_pos hy
      have h3 : ContDiffAt ℝ ∞ (fun y : ℝ × (ℝ × ℝ × ℝ) => (r y.2)⁻¹) y := by
        refine ContDiffAt.inv (ContDiffAt.sqrt ?_ h2.ne') (Real.sqrt_pos.mpr h2).ne'
        simp only [projA]
        fun_prop
      simp only [hG₂, projA]
      fun_prop
    · intro τ hτ p hp
      have h0 := one_sub_add_pos hτ (inv_pos.mpr (Real.sqrt_pos.mpr (sq_add_sq_pos (hw p hp))))
      have h2 : (fun v : ℝ × ℝ × ℝ => ((v.1 + v.2.1, v.2.2) : ℝ × ℝ)) (G₂ (τ, X p)) ≠ 0 := by
        intro h3
        have e1 := congrArg Prod.fst h3
        have e2 := congrArg Prod.snd h3
        simp only [hG₂, Prod.fst_zero, Prod.snd_zero, hr] at e1 e2
        refine hw p hp (Prod.ext ?_ ?_)
        · refine (mul_eq_zero.mp (?_ : _ * (projA μ (X p)).1 = 0)).resolve_left h0.ne'
          linarith
        · exact (mul_eq_zero.mp e2).resolve_left h0.ne'
      have h3 : Continuous fun v : ℝ × ℝ × ℝ => ((v.1 + v.2.1, v.2.2) : ℝ × ℝ) := by fun_prop
      filter_upwards [h3.continuousAt.eventually_ne h2] with v hv
      exact (contDiffAt_nrm hv).comp v (f := fun v : ℝ × ℝ × ℝ => ((v.1 + v.2.1, v.2.2) : ℝ × ℝ))
        (by fun_prop)
    · intro τ hτ p hp
      have h1 : Tendsto (fun z : ℝ × M => (z.1, projA μ (X z.2))) (𝓝 (τ, p))
          (𝓝 (τ, projA μ (X p))) :=
        continuousAt_fst.prodMk (ContinuousAt.comp (g := fun q => projA μ (X q))
          ((contDiff_projA μ).continuous.continuousAt.comp (hc p hp)) continuousAt_snd)
      filter_upwards [h1.eventually (norm_eventually_pos (hw p hp) hτ)] with z hz
      rw [← nrm_smul hz.2 (projA μ (X z.2))]
      congr 1
      simp only [hG₂, hr]
      ext <;> simp
      ring
    · intro q
      simp only [hG₂, hG₁, projA]
      ext <;> simp
    · intro τ hτ p hp
      have h1 := hX4 p hp
      have h2 : (projA μ (X p)).1 * (r (X p))⁻¹ ≤ 1 := by
        have := (abs_le.mp (abs_nrm_fst_le (projA μ (X p)))).2
        simpa [nrm, hr, div_eq_mul_inv] using this
      have h3 : (projA μ (X p)).1 = (X p).1 := rfl
      change (1 - τ) * (((1 - τ) + τ * (r (X p))⁻¹) * (projA μ (X p)).1) < 4
      rw [show (1 - τ) * (((1 - τ) + τ * (r (X p))⁻¹) * (projA μ (X p)).1) =
        (1 - τ) * ((1 - τ) * (X p).1 + τ * ((projA μ (X p)).1 * (r (X p))⁻¹)) by rw [h3]; ring]
      have h4 := combo_lt hτ (combo_lt hτ h1 h2) (zero_le_one (α := ℝ))
      rwa [mul_zero, add_zero] at h4
  refine ⟨_, s1.trans hh s2, fun p hp => ?_⟩
  filter_upwards [hw' p hp] with q hq
  have h1 := nrm_sq hq
  refine ⟨⟨0, by simp [hG₂]⟩, ?_⟩
  simp only [hG₂, hr, sub_self, zero_add, one_mul]
  simpa [nrm, div_eq_mul_inv, mul_comm] using h1

/-- The invariant used for two circles on the two sides of a plane. -/
noncomputable def invB (v : ℝ × ℝ × ℝ) : ℝ × (ℝ × ℝ) := (v.1 / |v.1|, nrm v.2)

theorem contDiffAt_invB {v : ℝ × ℝ × ℝ} (h1 : v.1 ≠ 0) (h2 : v.2 ≠ 0) : ContDiffAt ℝ ∞ invB v := by
  refine ContDiffAt.prodMk ?_ ((contDiffAt_nrm h2).comp v contDiffAt_snd)
  exact contDiffAt_fst.div ((contDiffAt_abs h1).comp v contDiffAt_fst) (abs_ne_zero.mpr h1)

/-- A map whose projection along the axis is star-shaped on both sides of a plane is joined to two
circles. -/
theorem isoIn_two {K : Set M} {X : M → ℝ × ℝ × ℝ}
    (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) (hX : ∀ p ∈ K, SmF (fun _ => X) 0 p)
    (h1 : ∀ p ∈ K, (X p).1 ≠ 0) (hw : ∀ p ∈ K, (X p).2 ≠ 0) (hX4 : ∀ p ∈ K, (X p).1 < 4)
    (he : ∀ p ∈ K, Nice h (fun _ q => invB (X q)) 0 p) (hi : InjOn (fun q => invB (X q)) K) :
    ∃ Y, IsoIn h K {v | v.1 < 4} X Y ∧ ∀ p ∈ K, ∀ᶠ q in 𝓝 p, OnCirc (Y q) := by
  have hc : ∀ p ∈ K, ContinuousAt X p := fun p hp => (hX p hp).of_const.self_of_nhds.continuousAt
  set r : ℝ × ℝ × ℝ → ℝ := fun v => √(v.2.1 ^ 2 + v.2.2 ^ 2) with hr
  set G : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun y =>
    (((1 - y.1) + y.1 * |y.2.1|⁻¹) * y.2.1, ((1 - y.1) + y.1 * (r y.2)⁻¹) * y.2.2.1,
      ((1 - y.1) + y.1 * (r y.2)⁻¹) * y.2.2.2) with hG
  have hGc : ∀ {τ : ℝ} {p : M}, p ∈ K → Tendsto (fun z : ℝ × M => (z.1, X z.2)) (𝓝 (τ, p))
      (𝓝 (τ, X p)) := fun hp =>
    continuousAt_fst.prodMk (ContinuousAt.comp (g := X) (hc _ hp) continuousAt_snd)
  have hGs : ∀ {τ : ℝ} {p : M}, p ∈ K → ∀ᶠ y in 𝓝 (τ, X p), ContDiffAt ℝ ∞ G y := by
    intro τ p hp
    have a1 : ∀ᶠ y : ℝ × (ℝ × ℝ × ℝ) in 𝓝 (τ, X p), y.2.1 ≠ 0 :=
      (by fun_prop : ContinuousAt (fun y : ℝ × (ℝ × ℝ × ℝ) => y.2.1) (τ, X p)).eventually_ne (h1 p hp)
    have a2 : ∀ᶠ y : ℝ × (ℝ × ℝ × ℝ) in 𝓝 (τ, X p), y.2.2 ≠ 0 :=
      (by fun_prop : ContinuousAt (fun y : ℝ × (ℝ × ℝ × ℝ) => y.2.2) (τ, X p)).eventually_ne (hw p hp)
    filter_upwards [a1, a2] with y b1 b2
    have h2 := sq_add_sq_pos b2
    have h3 : ContDiffAt ℝ ∞ (fun y : ℝ × (ℝ × ℝ × ℝ) => (r y.2)⁻¹) y :=
      ContDiffAt.inv (ContDiffAt.sqrt (by fun_prop) h2.ne') (Real.sqrt_pos.mpr h2).ne'
    have h4 : ContDiffAt ℝ ∞ (fun y : ℝ × (ℝ × ℝ × ℝ) => |y.2.1|⁻¹) y :=
      ContDiffAt.inv (ContDiffAt.comp y (g := fun x : ℝ => |x|) (f := fun y : ℝ × (ℝ × ℝ × ℝ) => y.2.1)
        (contDiffAt_abs b1) (by fun_prop)) (abs_ne_zero.mpr b1)
    simp only [hG]
    fun_prop
  have hpos1 : ∀ {τ : ℝ} {p : M}, p ∈ K → τ ∈ Icc (0 : ℝ) 1 → ∀ᶠ z : ℝ × M in 𝓝 (τ, p),
      (X z.2).1 ≠ 0 ∧ 0 < (1 - z.1) + z.1 * |(X z.2).1|⁻¹ := by
    intro τ p hp hτ
    have a0 := abs_pos.mpr (h1 p hp)
    have a1 : ContinuousAt (fun y : ℝ × (ℝ × ℝ × ℝ) => (1 - y.1) + y.1 * |y.2.1|⁻¹) (τ, X p) := by
      refine (by fun_prop : ContinuousAt (fun y : ℝ × (ℝ × ℝ × ℝ) => 1 - y.1) (τ, X p)).add
        (continuousAt_fst.mul (ContinuousAt.inv₀ (by fun_prop) a0.ne'))
    have a2 := a1.eventually_mem (Ioi_mem_nhds (one_sub_add_pos hτ (inv_pos.mpr a0)))
    have a3 : ∀ᶠ y : ℝ × (ℝ × ℝ × ℝ) in 𝓝 (τ, X p), y.2.1 ≠ 0 :=
      (by fun_prop : ContinuousAt (fun y : ℝ × (ℝ × ℝ × ℝ) => y.2.1) (τ, X p)).eventually_ne (h1 p hp)
    filter_upwards [(hGc hp).eventually a2, (hGc hp).eventually a3] with z b1 b2 using ⟨b2, b1⟩
  have hpos2 : ∀ {τ : ℝ} {p : M}, p ∈ K → τ ∈ Icc (0 : ℝ) 1 → ∀ᶠ z : ℝ × M in 𝓝 (τ, p),
      (X z.2).2 ≠ 0 ∧ 0 < (1 - z.1) + z.1 * (r (X z.2))⁻¹ := by
    intro τ p hp hτ
    have a1 : Tendsto (fun z : ℝ × M => (z.1, (X z.2).2)) (𝓝 (τ, p)) (𝓝 (τ, (X p).2)) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := fun q => (X q).2) (hc p hp).snd continuousAt_snd)
    exact a1.eventually (norm_eventually_pos (hw p hp) hτ)
  have hinv : ∀ {k l : ℝ} {v : ℝ × ℝ × ℝ}, 0 < k → 0 < l →
      invB (k * v.1, l * v.2.1, l * v.2.2) = invB v := by
    intro k l v hk hl
    refine Prod.ext ?_ (nrm_smul hl v.2)
    simp only [invB, abs_mul, abs_of_pos hk]
    rw [mul_div_mul_left _ _ hk.ne']
  refine ⟨fun q => G (1, X q), isoIn_of_recover hh he hi (F := fun τ q => G (τ, X q)) ?_ (R := invB)
    ?_ ?_ ?_ (fun _ => rfl) ?_, fun p hp => ?_⟩
  · intro τ hτ p hp
    have h2 : SmF (fun _ => X) τ p := smF_const (hX p hp).of_const
    filter_upwards [(hGc hp).eventually (hGs hp), h2] with z a b
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × (ℝ × ℝ × ℝ))) z (g := G) a.contMDiffAt
      (contMDiffAt_fst.prodMk_space b)
  · intro τ hτ p hp
    have b1 := (hpos1 hp hτ).self_of_nhds
    have b2 := (hpos2 hp hτ).self_of_nhds
    have c1 : (G (τ, X p)).1 ≠ 0 := mul_ne_zero b1.2.ne' b1.1
    have c2 : (G (τ, X p)).2 ≠ 0 := by
      intro h0
      refine b2.1 (Prod.ext ?_ ?_)
      · exact (mul_eq_zero.mp (congrArg Prod.fst h0)).resolve_left b2.2.ne'
      · exact (mul_eq_zero.mp (congrArg Prod.snd h0)).resolve_left b2.2.ne'
    filter_upwards [continuousAt_fst.eventually_ne c1, continuousAt_snd.eventually_ne c2] with v d1 d2
    exact contDiffAt_invB d1 d2
  · intro τ hτ p hp
    filter_upwards [hpos1 hp hτ, hpos2 hp hτ] with z b1 b2
    exact hinv b1.2 b2.2
  · intro q
    simp only [hG]
    ext <;> simp
  · intro τ hτ p hp
    have a0 := abs_pos.mpr (h1 p hp)
    have a1 := hX4 p hp
    have a2 : |(X p).1|⁻¹ * (X p).1 ≤ 1 := by
      rw [inv_mul_le_iff₀ a0, mul_one]
      exact le_abs_self _
    change ((1 - τ) + τ * |(X p).1|⁻¹) * (X p).1 < 4
    rw [show ((1 - τ) + τ * |(X p).1|⁻¹) * (X p).1 = (1 - τ) * (X p).1 + τ * (|(X p).1|⁻¹ * (X p).1)
      by ring]
    exact combo_lt hτ a1 a2
  · filter_upwards [(hc p hp).fst.eventually_ne (h1 p hp), (hc p hp).snd.eventually_ne (hw p hp)]
      with q b1 b2
    refine ⟨?_, ?_⟩
    · rcases lt_or_gt_of_ne b1 with b3 | b3
      · refine ⟨-1, ?_⟩
        simp only [hG, abs_of_neg b3]
        push_cast
        field_simp
        ring
      · refine ⟨1, ?_⟩
        simp only [hG, abs_of_pos b3]
        push_cast
        field_simp
        ring
    · have := nrm_sq b2
      simp only [hG, hr, sub_self, zero_add, one_mul]
      simpa [nrm, div_eq_mul_inv, mul_comm] using this

end Paths

end SurfaceEmbedding.HeightLift
