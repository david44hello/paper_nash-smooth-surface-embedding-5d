-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# A maximum principle for periodic functions

A finite family of periodic functions stays below a barrier, if at each first contact point the time
derivative of the function is smaller than the derivative of the barrier.
-/

namespace SurfaceEmbedding.CodazziSystem

open Set Topology Filter
open scoped ContDiff

/-- Every point is equivalent to a point of a fixed compact ball. -/
theorem exists_mem_closedBall (x : E 2) : ∃ z ∈ Metric.closedBall (0 : E 2) 2,
    ∀ {X : Type*} (f : E 2 → X), UnitPeriodic f → f z = f x := by
  refine ⟨x + (-⌊x 0⌋) • EuclideanSpace.single 0 1 + (-⌊x 1⌋) • EuclideanSpace.single 1 1, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 := Int.fract_nonneg (x 0)
    have h1 := Int.fract_nonneg (x 1)
    have h2 := (Int.fract_lt_one (x 0)).le
    have h3 := (Int.fract_lt_one (x 1)).le
    have e0 : (x + (-⌊x 0⌋) • EuclideanSpace.single 0 1 + (-⌊x 1⌋) • EuclideanSpace.single 1 1 : E 2) 0 =
        Int.fract (x 0) := by
      simp [Int.fract, sub_eq_add_neg]
    have e1 : (x + (-⌊x 0⌋) • EuclideanSpace.single 0 1 + (-⌊x 1⌋) • EuclideanSpace.single 1 1 : E 2) 1 =
        Int.fract (x 1) := by
      simp [Int.fract, sub_eq_add_neg]
    rw [e0, e1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    apply Real.sqrt_le_iff.2
    constructor
    · norm_num
    · nlinarith
  · intro X f hf
    have h (i : Fin 2) (k : ℤ) (y : E 2) : f (y + k • EuclideanSpace.single i 1) = f y := by
      have hp : Function.Periodic f (EuclideanSpace.single i (1 : ℝ)) := fun y => hf y i
      exact hp.zsmul k y
    rw [h, h]

/-- If `g ≥ g t₀` just before `t₀`, then the derivative at `t₀` is not positive. -/
theorem deriv_nonpos_of_left {g : ℝ → ℝ} {g' t₀ : ℝ} (hg : HasDerivAt g g' t₀)
    (h : ∀ᶠ t in 𝓝[<] t₀, g t₀ ≤ g t) : g' ≤ 0 := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio t₀) (by simp)).1 hg.hasDerivWithinAt
  refine le_of_tendsto h1 ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht'
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht) (sub_nonpos.2 (le_of_lt ht'))

section Barrier

variable {ι : Type*} [Finite ι] {b : ℝ} {w : ι → ℝ × E 2 → ℝ} {y y' : ℝ → ℝ}

/-- The barrier lemma, forward in time. -/
theorem barrier_forward (hw : ∀ i, ∀ t ∈ Ico 0 b, ∀ x, DifferentiableAt ℝ (w i) (t, x))
    (hper : ∀ i, ∀ t ∈ Ico 0 b, UnitPeriodic fun x => w i (t, x))
    (hy : ∀ t, HasDerivAt y (y' t) t) (h0 : ∀ i x, |w i (0, x)| < y 0)
    (hstep : ∀ t ∈ Ioo 0 b, ∀ i x, (∀ j z, |w j (t, z)| ≤ y t) →
      (∀ d : E 2, fderiv ℝ (w i) (t, x) (0, d) = 0) → |fderiv ℝ (w i) (t, x) (1, 0)| < y' t) :
    ∀ t ∈ Ico 0 b, ∀ i x, |w i (t, x)| < y t := by
  by_contra! hcon
  obtain ⟨t₁, ht₁, i₁, x₁, h₁⟩ := hcon
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  set Q : Set (ℝ × E 2) := Icc 0 t₁ ×ˢ Metric.closedBall 0 2 with hQ
  have hQc : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hcont (i : ι) : ContinuousOn (fun q : ℝ × E 2 => |w i q| - y q.1) Q := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    exact ((hw i t ⟨ht.1, ht.2.trans_lt ht₁.2⟩ x).continuousAt.abs.sub
      (hyc.comp continuous_fst).continuousAt).continuousWithinAt
  set Z : Set (ℝ × E 2) := ⋃ i, Q ∩ (fun q : ℝ × E 2 => |w i q| - y q.1) ⁻¹' Ici 0 with hZ
  have hZc : IsCompact Z := isCompact_iUnion fun i =>
    hQc.of_isClosed_subset ((hcont i).preimage_isClosed_of_isClosed hQc.isClosed isClosed_Ici)
      inter_subset_left
  have hZn : Z.Nonempty := by
    obtain ⟨z, hz, hz'⟩ := exists_mem_closedBall x₁
    refine ⟨(t₁, z), mem_iUnion.2 ⟨i₁, ⟨⟨ht₁.1, le_rfl⟩, hz⟩, ?_⟩⟩
    have := hz' (fun x => w i₁ (t₁, x)) (hper i₁ t₁ ht₁)
    simp only [mem_preimage, mem_Ici, sub_nonneg] at this ⊢
    rwa [this]
  obtain ⟨⟨t₀, x₀⟩, hq, hmin⟩ := hZc.exists_isMinOn hZn continuous_fst.continuousOn
  obtain ⟨i₀, ⟨⟨ht₀, hx₀⟩, hi₀⟩⟩ := mem_iUnion.1 hq
  simp only [mem_preimage, mem_Ici, sub_nonneg] at hi₀
  dsimp only at ht₀ hx₀
  have ht₀b : t₀ < b := ht₀.2.trans_lt ht₁.2
  have hpos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀.1 fun h => ?_
    subst h
    exact absurd (h0 i₀ x₀) (not_lt.2 hi₀)
  have hbefore : ∀ t ∈ Ico 0 t₀, ∀ i x, |w i (t, x)| < y t := by
    intro t ht i x
    by_contra! h
    obtain ⟨z, hz, hz'⟩ := exists_mem_closedBall x
    have h2 := hz' (fun x => w i (t, x)) (hper i t ⟨ht.1, ht.2.trans ht₀b⟩)
    have h3 : (t, z) ∈ Z := mem_iUnion.2 ⟨i, ⟨⟨ht.1, ht.2.le.trans ht₀.2⟩, hz⟩, by
      simp only [mem_preimage, mem_Ici, sub_nonneg]; rwa [h2]⟩
    exact absurd (hmin h3) (not_le.2 ht.2)
  have hev : ∀ᶠ t in 𝓝[<] t₀, t ∈ Ico 0 t₀ := Ico_mem_nhdsLT hpos
  have hline (i : ι) (x : E 2) : ContinuousAt (fun t => w i (t, x)) t₀ :=
    ContinuousAt.comp (f := fun t : ℝ => (t, x)) (g := w i) (hw i t₀ ⟨ht₀.1, ht₀b⟩ x).continuousAt
      (by fun_prop)
  have hall : ∀ j z, |w j (t₀, z)| ≤ y t₀ := fun j z =>
    le_of_tendsto_of_tendsto ((hline j z).abs.tendsto.mono_left nhdsWithin_le_nhds)
      (hyc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hev.mono fun t ht => (hbefore t ht j z).le)
  have heq : |w i₀ (t₀, x₀)| = y t₀ := le_antisymm (hall _ _) hi₀
  have hd := hw i₀ t₀ ⟨ht₀.1, ht₀b⟩ x₀
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * w i₀ (t₀, x₀) = |w i₀ (t₀, x₀)| := by
    rcases le_total 0 (w i₀ (t₀, x₀)) with h | h
    · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h, neg_one_mul]⟩
  have hle (q : ℝ × E 2) : σ * w i₀ q ≤ |w i₀ q| := by
    calc σ * w i₀ q ≤ |σ * w i₀ q| := le_abs_self _
      _ = |w i₀ q| := by rw [abs_mul, hσ, one_mul]
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    simp at hσ
  have hspace (d : E 2) : fderiv ℝ (w i₀) (t₀, x₀) (0, d) = 0 := by
    have h1 : HasFDerivAt (fun x : E 2 => σ * w i₀ (t₀, x))
        (σ • (fderiv ℝ (w i₀) (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (E 2))) x₀ :=
      (hd.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right t₀ x₀)).const_mul σ
    have h2 : IsLocalMax (fun x : E 2 => σ * w i₀ (t₀, x)) x₀ :=
      Eventually.of_forall fun x => by
        dsimp only
        rw [hσ', heq]
        exact (hle _).trans (hall _ _)
    have h3 := congrArg (fun L => L d) (h2.hasFDerivAt_eq_zero h1)
    simpa [hσ0] using h3
  have htime : HasDerivAt (fun t => y t - σ * w i₀ (t, x₀))
      (y' t₀ - σ * fderiv ℝ (w i₀) (t₀, x₀) (1, 0)) t₀ := by
    have h1 : HasDerivAt (fun t : ℝ => (t, x₀)) ((1 : ℝ), (0 : E 2)) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
    exact (hy t₀).sub ((hd.hasFDerivAt.comp_hasDerivAt t₀ h1).const_mul σ)
  have h4 := deriv_nonpos_of_left htime (hev.mono fun t ht => by
    rw [hσ', heq, sub_self, sub_nonneg]
    exact (hle _).trans (hbefore t ht _ _).le)
  have h5 := hstep t₀ ⟨hpos, ht₀b⟩ i₀ x₀ hall hspace
  have h6 : σ * fderiv ℝ (w i₀) (t₀, x₀) (1, 0) ≤ |fderiv ℝ (w i₀) (t₀, x₀) (1, 0)| := by
    calc _ ≤ |σ * fderiv ℝ (w i₀) (t₀, x₀) (1, 0)| := le_abs_self _
      _ = _ := by rw [abs_mul, hσ, one_mul]
  linarith

/-- The barrier lemma in both time directions. -/
theorem barrier (hw : ∀ i, ∀ t ∈ Ioo (-b) b, ∀ x, DifferentiableAt ℝ (w i) (t, x))
    (hper : ∀ i, ∀ t ∈ Ioo (-b) b, UnitPeriodic fun x => w i (t, x))
    (hy : ∀ t, HasDerivAt y (y' t) t) (h0 : ∀ i x, |w i (0, x)| < y 0)
    (hstep : ∀ t ∈ Ioo (-b) b, ∀ i x, (∀ j z, |w j (t, z)| ≤ y |t|) →
      (∀ d : E 2, fderiv ℝ (w i) (t, x) (0, d) = 0) → |fderiv ℝ (w i) (t, x) (1, 0)| < y' |t|) :
    ∀ t ∈ Ioo (-b) b, ∀ i x, |w i (t, x)| < y |t| := by
  have hsub {t : ℝ} (ht : t ∈ Ico 0 b) : t ∈ Ioo (-b) b := ⟨by linarith [ht.1, ht.2], ht.2⟩
  have hsub' {t : ℝ} (ht : t ∈ Ico 0 b) : -t ∈ Ioo (-b) b := ⟨by linarith [ht.2], by linarith [ht.1, ht.2]⟩
  intro t ht i x
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
    refine barrier_forward (w := w) (b := b) (fun i t ht x => hw i t (hsub ht) x)
      (fun i t ht => hper i t (hsub ht)) hy h0 (fun s hs j z h1 h2 => ?_) t ⟨h, ht.2⟩ i x
    have hs' : s ∈ Ico 0 b := ⟨hs.1.le, hs.2⟩
    have := hstep s (hsub hs') j z
    rw [abs_of_pos hs.1] at this
    exact this h1 h2
  · set ρ : ℝ × E 2 →L[ℝ] ℝ × E 2 :=
      (-ContinuousLinearMap.fst ℝ ℝ (E 2)).prod (ContinuousLinearMap.snd ℝ ℝ (E 2)) with hρ
    have hρa (s : ℝ) (z : E 2) : ρ (s, z) = (-s, z) := rfl
    have hfd (j : ι) (s : ℝ) (hs : s ∈ Ico 0 b) (z : E 2) :
        HasFDerivAt (w j ∘ ρ) ((fderiv ℝ (w j) (-s, z)).comp ρ) (s, z) :=
      HasFDerivAt.comp (s, z) (g := w j) (f := ρ) (hw j (-s) (hsub' hs) z).hasFDerivAt ρ.hasFDerivAt
    have key := barrier_forward (w := fun j => w j ∘ ρ) (b := b) (y := y) (y' := y')
      (fun j s hs z => (hfd j s hs z).differentiableAt)
      (fun j s hs => hper j (-s) (hsub' hs)) hy
      (fun j z => by simpa [hρa] using h0 j z)
      (fun s hs j z h1 h2 => by
        have hs' : s ∈ Ico 0 b := ⟨hs.1.le, hs.2⟩
        have h3 := hstep (-s) (hsub' hs') j z
        rw [abs_neg, abs_of_pos hs.1] at h3
        rw [(hfd j s hs' z).fderiv] at h2 ⊢
        have h4 := h3 h1 (fun d => by simpa [hρa] using h2 d)
        have h5 : ((fderiv ℝ (w j) (-s, z)).comp ρ) (1, 0) = -fderiv ℝ (w j) (-s, z) (1, 0) := by
          rw [ContinuousLinearMap.comp_apply, hρa, ← map_neg]
          congr 1
          simp
        rwa [h5, abs_neg])
      (-t) ⟨by linarith, by linarith [ht.1]⟩ i x
    rw [abs_of_nonpos h]
    simpa [hρa] using key

end Barrier

/-- A continuous function of time and space that is periodic in space is bounded on compact time
intervals. -/
theorem exists_bound_of_periodic {X : Type*} [NormedAddCommGroup X] {f : ℝ → E 2 → X}
    (hf : Continuous fun q : ℝ × E 2 => f q.1 q.2) (hper : ∀ t, UnitPeriodic (f t)) (a b : ℝ) :
    ∃ C > 0, ∀ t ∈ Icc a b, ∀ x, ‖f t x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_closedBall (0 : E 2) 2)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 1, by positivity, fun t ht x => ?_⟩
  obtain ⟨z, hz, hz'⟩ := exists_mem_closedBall x
  rw [← hz' (f t) (hper t)]
  exact (hC (t, z) ⟨ht, hz⟩).trans (le_max_left _ _)

end SurfaceEmbedding.CodazziSystem
