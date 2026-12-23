-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# Regular zeros for almost every parameter

Let `f y + L y a` depend affinely on a parameter `a`, with `L y` onto for all `y`, and let `y` have as
many coordinates as the values. Then for almost every `a` the derivative in `y` is injective at every
zero. This needs only Sard's theorem in equal dimensions.
-/

namespace SurfaceEmbedding.EulerEven

open Set Topology Filter MeasureTheory Module
open scoped ContDiff

section Sard

variable {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure]

/-- Sard's theorem in equal dimensions. -/
theorem measure_image_eq_zero (hdim : finrank ℝ X = finrank ℝ A) {Φ : X → A} {S : Set X}
    (hd : ∀ z ∈ S, DifferentiableAt ℝ Φ z)
    (h : ∀ z ∈ S, ¬ Function.Injective (fderiv ℝ Φ z)) : μ (Φ '' S) = 0 := by
  let L : A ≃L[ℝ] X := ContinuousLinearEquiv.ofFinrankEq hdim.symm
  have h1 : Φ '' S = (fun x => Φ (L x)) '' (L ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨L.symm z, by simpa using hz, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨L x, hx, rfl⟩
  rw [h1]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (f' := fun x => (fderiv ℝ Φ (L x)).comp (L : A →L[ℝ] X)) ?_ ?_
  · intro x hx
    exact ((hd (L x) hx).hasFDerivAt.comp x L.hasFDerivAt).hasFDerivWithinAt
  · intro x hx
    by_contra h2
    refine h (L x) hx ?_
    have h3 : Function.Injective ((fderiv ℝ Φ (L x)).comp (L : A →L[ℝ] X)) :=
      (LinearMap.equivOfDetNeZero _ h2).injective
    intro v w hvw
    have h4 := @h3 (L.symm v) (L.symm w) (by simpa using hvw)
    exact L.symm.injective h4

end Sard

variable {Y Z A : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure]
  {Ω : Set Y} {f : Y → Z} {L : Y → A →L[ℝ] Z}

/-- The parameters with a degenerate zero in the set `V`. -/
def badParam (f : Y → Z) (L : Y → A →L[ℝ] Z) (V : Set Y) : Set A :=
  {a | ∃ y ∈ V, f y + L y a = 0 ∧ ¬ Function.Injective (fderiv ℝ (fun z => f z + L z a) y)}

/-- Near each point the degenerate zeros belong to a null set of parameters. -/
theorem badParam_local (hdim : finrank ℝ Y = finrank ℝ Z) (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hL : ContDiffOn ℝ ∞ L Ω)
    (hs : ∀ y ∈ Ω, Function.Surjective (L y)) {y₀ : Y} (h0 : y₀ ∈ Ω) :
    ∃ V ∈ 𝓝 y₀, μ (badParam f L V) = 0 := by
  obtain ⟨R, hR⟩ := (L y₀).exists_rightInverse_of_surjective
    ((L y₀).range_eq_top_of_surjective (hs y₀ h0))
  have hR' : ∀ z, L y₀ (R z) = z := fun z => congrArg (fun T => T z) hR
  let T : Y → Z →L[ℝ] Z := fun y => (L y).comp R
  have hT : ContDiffOn ℝ ∞ T Ω := hL.clm_comp contDiffOn_const
  have hunit : ∀ᶠ y in 𝓝 y₀, IsUnit (T y) := by
    have h1 : ContinuousAt T y₀ := (hT.continuousOn).continuousAt (hΩ.mem_nhds h0)
    refine h1.eventually_mem (Units.isOpen.mem_nhds ?_)
    have h2 : T y₀ = 1 := hR
    rw [h2]
    exact isUnit_one
  let V : Set Y := {y | y ∈ Ω ∧ IsUnit (T y)}
  let K : Submodule ℝ A := (L y₀).ker
  let u : Y × K → Z := fun z => Ring.inverse (T z.1) (f z.1 + L z.1 z.2)
  let Θ : Y × K → A := fun z => z.2 - R (u z)
  have hΘ : ∀ z : Y × K, z.1 ∈ V → DifferentiableAt ℝ Θ z := by
    intro z hz
    have h1 := hΩ.mem_nhds hz.1
    have hfz := (hf.contDiffAt h1).differentiableAt (by simp)
    have hLz := (hL.contDiffAt h1).differentiableAt (by simp)
    have hTz := (hT.contDiffAt h1).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (Ring.inverse : (Z →L[ℝ] Z) → Z →L[ℝ] Z) (T z.1) := by
      obtain ⟨U, hU⟩ := hz.2
      rw [← hU]
      exact (contDiffAt_ringInverse ℝ (n := 1) U).differentiableAt (by simp)
    have h3 : DifferentiableAt ℝ (fun z : Y × K => Ring.inverse (T z.1)) z :=
      (h2.comp z.1 hTz).comp z differentiableAt_fst
    have h4 : DifferentiableAt ℝ (fun z : Y × K => (z.2 : A)) z :=
      K.subtypeL.differentiableAt.comp z differentiableAt_snd
    exact h4.sub (R.differentiableAt.comp z
      (h3.clm_apply ((hfz.comp z differentiableAt_fst).add
        ((hLz.comp z differentiableAt_fst).clm_apply h4))))
  have hinv : ∀ y ∈ V, ∀ z, T y (Ring.inverse (T y) z) = z := fun y hy z =>
    congrArg (fun S => S z) (Ring.mul_inverse_cancel _ hy.2)
  have hinv' : ∀ y ∈ V, ∀ z, Ring.inverse (T y) (T y z) = z := fun y hy z =>
    congrArg (fun S => S z) (Ring.inverse_mul_cancel _ hy.2)
  have hzero : ∀ y ∈ V, ∀ k : K, f y + L y (Θ (y, k)) = 0 := by
    intro y hy k
    have h1 : L y (R (u (y, k))) = f y + L y k := hinv y hy _
    change f y + L y (k - R (u (y, k))) = 0
    rw [map_sub, h1]
    abel
  refine ⟨V, Filter.inter_mem (hΩ.mem_nhds h0) hunit, ?_⟩
  have hKdim : finrank ℝ (Y × K) = finrank ℝ A := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (L y₀).toLinearMap
    have h2 : (L y₀).toLinearMap.range = ⊤ := (L y₀).range_eq_top_of_surjective (hs y₀ h0)
    rw [h2, finrank_top] at h1
    rw [finrank_prod, hdim, ← h1]
  refine measure_mono_null ?_ (measure_image_eq_zero μ hKdim (Φ := Θ)
    (S := {z | z.1 ∈ V ∧ ¬ Function.Injective (fderiv ℝ Θ z)}) (fun z hz => hΘ z hz.1)
    fun z hz => hz.2)
  rintro a ⟨y, hy, h1, h2⟩
  have hk : a - R (L y₀ a) ∈ K := by
    change L y₀ (a - R (L y₀ a)) = 0
    rw [map_sub, hR', sub_self]
  let k : K := ⟨a - R (L y₀ a), hk⟩
  have hΘa : Θ (y, k) = a := by
    have h3 : f y + L y k = -T y (L y₀ a) := by
      change f y + L y (a - R (L y₀ a)) = -L y (R (L y₀ a))
      rw [map_sub, ← add_sub_assoc, h1, zero_sub]
    change (a - R (L y₀ a)) - R (Ring.inverse (T y) (f y + L y k)) = a
    rw [h3, map_neg, hinv' y hy, map_neg]
    abel
  refine ⟨(y, k), ⟨hy, fun hinj => h2 ?_⟩, hΘa⟩
  rw [injective_iff_map_eq_zero]
  intro dy hdy
  have hyΩ := hΩ.mem_nhds hy.1
  have hfy := (hf.contDiffAt hyΩ).differentiableAt (by simp)
  have hLy := (hL.contDiffAt hyΩ).differentiableAt (by simp)
  let α : A := fderiv ℝ Θ (y, k) (dy, 0)
  have hθ : HasFDerivAt (fun z => Θ (z, k)) ((fderiv ℝ Θ (y, k)).comp (ContinuousLinearMap.inl ℝ Y K))
      y :=
    HasFDerivAt.comp (g := Θ) (f := fun z => (z, k)) y (hΘ (y, k) hy).hasFDerivAt
      (hasFDerivAt_prodMk_left y k)
  have hV : V ∈ 𝓝 y := by
    refine Filter.inter_mem hyΩ ?_
    exact ((hT.continuousOn).continuousAt hyΩ).eventually_mem (Units.isOpen.mem_nhds hy.2)
  have h3 : L y α = 0 := by
    have h4 := hfy.hasFDerivAt.add (hLy.hasFDerivAt.clm_apply hθ)
    have h5 : (fun z => f z + L z (Θ (z, k))) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hV] with z hz using hzero z hz k
    have h6 := h4.unique ((hasFDerivAt_const (0 : Z) y).congr_of_eventuallyEq h5)
    have h7 := congrArg (fun S => S dy) h6
    have h8 := (hfy.hasFDerivAt.add (hLy.hasFDerivAt.clm_apply (hasFDerivAt_const a y))).fderiv
    have h9 : fderiv ℝ (fun z => f z + L z a) y dy = _ := congrArg (fun S => S dy) h8
    rw [hdy] at h9
    simp only [hΘa] at h7
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, _root_.zero_apply,
      ContinuousLinearMap.flip_apply, map_zero, zero_add,
      ContinuousLinearMap.inl_apply] at h7 h9
    have h10 : L y α = (fderiv ℝ f y dy + (L y (fderiv ℝ Θ (y, k) (dy, 0)) + fderiv ℝ L y dy a)) -
        (fderiv ℝ f y dy + fderiv ℝ L y dy a) := by
      simp only [α]
      abel
    rw [h10, h7, ← h9, sub_zero]
  have h4 : R (L y₀ α) = α := by
    have h5 : (fun z => R (L y₀ (Θ (z, k)))) = fun z => Θ (z, k) - k := by
      ext1 z
      have h6 : L y₀ (k : A) = 0 := k.2
      change R (L y₀ ((k : A) - R (u (z, k)))) = (k : A) - R (u (z, k)) - k
      rw [map_sub, h6, hR']
      simp
    have h6 := (R.hasFDerivAt.comp y ((L y₀).hasFDerivAt.comp y hθ))
    have h7 : HasFDerivAt (fun z => R (L y₀ (Θ (z, k)))) _ y := h6
    rw [h5] at h7
    have h8 := congrArg (fun S => S dy) (h7.unique (hθ.sub_const (k : A)))
    simpa [α] using h8
  have h5 : L y₀ α = 0 := by
    rw [← hinv' y hy (L y₀ α)]
    have h6 : T y (L y₀ α) = L y (R (L y₀ α)) := rfl
    rw [h6, h4, h3, map_zero]
  have h6 : α = 0 := by rw [← h4, h5, map_zero]
  have h7 := hinj (h6.trans (map_zero (fderiv ℝ Θ (y, k))).symm)
  exact congrArg Prod.fst h7

/-- For almost every parameter all zeros are nondegenerate. -/
theorem measure_badParam (hdim : finrank ℝ Y = finrank ℝ Z) (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hL : ContDiffOn ℝ ∞ L Ω)
    (hs : ∀ y ∈ Ω, Function.Surjective (L y)) : μ (badParam f L Ω) = 0 := by
  choose! V hV h0 using fun y (hy : y ∈ Ω) => badParam_local μ hdim hΩ hf hL hs hy
  obtain ⟨t, htΩ, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := V)
    fun y hy => mem_nhdsWithin_of_mem_nhds (hV y hy)
  refine measure_mono_null ?_ ((measure_biUnion_null_iff htc).2 fun y hy => h0 y (htΩ hy))
  rintro a ⟨y, hy, h1⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
  exact mem_iUnion₂.2 ⟨x, hx, y, hyx, h1⟩

end SurfaceEmbedding.EulerEven
