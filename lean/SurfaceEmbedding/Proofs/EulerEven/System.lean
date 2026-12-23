-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.EulerEven.Param
public import SurfaceEmbedding.Proofs.EulerEven.Diagonal

@[expose] public section

/-!
# Folds and tangent vectors for almost every parameter

A map `D` is changed to `D + 𝒦 a` with a parameter `a`. If the values and the derivatives of `𝒦` are
rich enough, then for almost every parameter every singular solution of `D x = t w` is a fold, and `w`
is a regular value of the tangent map.
-/

namespace SurfaceEmbedding.EulerEven

open Set Topology Filter Module MeasureTheory
open scoped ContDiff

variable {X Z B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {O : Set X} {D : X → Z} {𝒦 : X → B →L[ℝ] Z} {w : Z}

/-- The changed map. -/
def chg (D : X → Z) (𝒦 : X → B →L[ℝ] Z) (a : B) (x : X) : Z := D x + 𝒦 x a

section Smooth

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ B]

theorem contDiffOn_chg (hD : ContDiffOn ℝ ∞ D O) (hK : ContDiffOn ℝ ∞ 𝒦 O) (a : B) :
    ContDiffOn ℝ ∞ (chg D 𝒦 a) O := hD.add (hK.clm_apply contDiffOn_const)

theorem fderiv_chg (hO : IsOpen O) (hD : ContDiffOn ℝ ∞ D O) (hK : ContDiffOn ℝ ∞ 𝒦 O) (a : B) {x : X}
    (hx : x ∈ O) (v : X) : fderiv ℝ (chg D 𝒦 a) x v = fderiv ℝ D x v + fderiv ℝ 𝒦 x v a := by
  have h1 := ((hD.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((hK.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (chg D 𝒦 a) _ x := h1.add (h2.clm_apply (hasFDerivAt_const a x))
  rw [h3.fderiv]
  simp

theorem contDiffOn_fderiv_fst (hO : IsOpen O) {W T : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {g : X → W} (hg : ContDiffOn ℝ ∞ g O) {π : T → X}
    {σ : T → X} {Ω : Set T} (hπ : ContDiff ℝ ∞ π) (hσ : ContDiff ℝ ∞ σ) (hΩ : MapsTo π Ω O) :
    ContDiffOn ℝ ∞ (fun y => fderiv ℝ g (π y) (σ y)) Ω :=
  ((hg.fderiv_of_isOpen hO (by simp)).comp hπ.contDiffOn hΩ).clm_apply hσ.contDiffOn

end Smooth

section Fold

variable {N : X → ℝ}

/-- For almost every parameter all singular solutions are folds. -/
theorem measure_fold [MeasurableSpace B] [BorelSpace B] (μ : Measure (B × ℝ))
    [μ.IsAddHaarMeasure] (hdim : finrank ℝ X = finrank ℝ Z) (hO : IsOpen O)
    (hD : ContDiffOn ℝ ∞ D O) (hK : ContDiffOn ℝ ∞ 𝒦 O) (hN : ContDiff ℝ ∞ N)
    (hs : ∀ x ∈ O, ∀ v ≠ 0, ∀ z₁ z₂, ∃ a, 𝒦 x a = z₁ ∧ fderiv ℝ 𝒦 x v a = z₂) (w : Z) :
    μ {b : B × ℝ | ∃ x ∈ O, ∃ (t : ℝ) (v : X), v ≠ 0 ∧ chg D 𝒦 b.1 x = t • w ∧
      fderiv ℝ (chg D 𝒦 b.1) x v = 0 ∧ N v = b.2 ∧
        ¬ FoldAt (chg D 𝒦 b.1) w x v (fderiv ℝ N v)} = 0 := by
  let Ω : Set ((X × ℝ) × X) := {y | y.1.1 ∈ O ∧ y.2 ≠ 0}
  have hΩ : IsOpen Ω := (hO.preimage (continuous_fst.comp continuous_fst)).inter
    (isOpen_ne.preimage continuous_snd)
  let f : (X × ℝ) × X → (Z × Z) × ℝ := fun y =>
    ((D y.1.1 - y.1.2 • w, fderiv ℝ D y.1.1 y.2), N y.2)
  let L : (X × ℝ) × X → (B × ℝ) →L[ℝ] (Z × Z) × ℝ := fun y =>
    (((𝒦 y.1.1).prod (fderiv ℝ 𝒦 y.1.1 y.2)).comp (ContinuousLinearMap.fst ℝ B ℝ)).prod
      (-ContinuousLinearMap.snd ℝ B ℝ)
  have hπ : ContDiff ℝ ∞ (fun y : (X × ℝ) × X => y.1.1) := contDiff_fst.fst
  have hm : MapsTo (fun y : (X × ℝ) × X => y.1.1) Ω O := fun y hy => hy.1
  have hf : ContDiffOn ℝ ∞ f Ω := by
    refine (((hD.comp hπ.contDiffOn hm).sub ?_).prodMk
      (contDiffOn_fderiv_fst hO hD hπ contDiff_snd hm)).prodMk (hN.comp contDiff_snd).contDiffOn
    exact (contDiff_fst.snd.smul contDiff_const).contDiffOn
  have hL : ContDiffOn ℝ ∞ L Ω := by
    refine contDiffOn_clm_apply.2 fun b => ?_
    exact (((hK.comp hπ.contDiffOn hm).clm_apply contDiffOn_const).prodMk
      ((contDiffOn_fderiv_fst hO hK hπ contDiff_snd hm).clm_apply contDiffOn_const)).prodMk
      contDiffOn_const
  have hsurj : ∀ y ∈ Ω, Function.Surjective (L y) := by
    rintro y hy ⟨⟨z₁, z₂⟩, c⟩
    obtain ⟨a, h1, h2⟩ := hs y.1.1 hy.1 y.2 hy.2 z₁ z₂
    exact ⟨(a, -c), Prod.ext (Prod.ext h1 h2) (neg_neg c)⟩
  refine measure_mono_null ?_ (measure_badParam μ (by simp [finrank_prod, hdim]; omega) hΩ hf hL hsurj)
  rintro ⟨a, c⟩ ⟨x, hx, t, v, hv, h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  have hDa := contDiffOn_chg hD hK a
  have hval : ∀ y ∈ Ω, f y + L y (a, c) =
      ((chg D 𝒦 a y.1.1 - y.1.2 • w, fderiv ℝ (chg D 𝒦 a) y.1.1 y.2), N y.2 - c) := by
    intro y hy
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change D y.1.1 - y.1.2 • w + 𝒦 y.1.1 a = D y.1.1 + 𝒦 y.1.1 a - y.1.2 • w
      abel
    · exact (fderiv_chg hO hD hK a hy.1 y.2).symm
    · exact (sub_eq_add_neg _ _).symm
  have hy : ((x, t), v) ∈ Ω := ⟨hx, hv⟩
  refine ⟨((x, t), v), hy, ?_, fun hinj => h4 ?_⟩
  · rw [hval _ hy]
    dsimp only
    rw [h1, h2, h3, sub_self, sub_self]
    rfl
  -- the derivative of the system
  have hDx := hDa.contDiffAt (hO.mem_nhds hx)
  have g1 : HasFDerivAt (chg D 𝒦 a) (fderiv ℝ (chg D 𝒦 a) x) ((x, t), v).1.1 :=
    (hDx.differentiableAt (by simp)).hasFDerivAt
  have g2 : HasFDerivAt (fderiv ℝ (chg D 𝒦 a)) (fderiv ℝ (fderiv ℝ (chg D 𝒦 a)) x)
      ((x, t), v).1.1 :=
    ((hDx.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have g3 : HasFDerivAt N (fderiv ℝ N v) ((x, t), v).2 :=
    (hN.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have p1 : HasFDerivAt (fun y : (X × ℝ) × X => y.1.1)
      ((ContinuousLinearMap.fst ℝ X ℝ).comp (ContinuousLinearMap.fst ℝ (X × ℝ) X)) ((x, t), v) :=
    hasFDerivAt_fst.comp _ hasFDerivAt_fst
  have p2 : HasFDerivAt (fun y : (X × ℝ) × X => y.1.2)
      ((ContinuousLinearMap.snd ℝ X ℝ).comp (ContinuousLinearMap.fst ℝ (X × ℝ) X)) ((x, t), v) :=
    hasFDerivAt_snd.comp _ hasFDerivAt_fst
  have p3 : HasFDerivAt (fun y : (X × ℝ) × X => y.2)
      (ContinuousLinearMap.snd ℝ (X × ℝ) X) ((x, t), v) := hasFDerivAt_snd
  have hE := (((HasFDerivAt.comp (f := fun y : (X × ℝ) × X => y.1.1) _ g1 p1).sub
    (p2.smul_const w)).prodMk ((HasFDerivAt.comp (f := fun y : (X × ℝ) × X => y.1.1) _ g2
      p1).clm_apply p3)).prodMk ((HasFDerivAt.comp (f := fun y : (X × ℝ) × X => y.2) _ g3
        p3).sub_const c)
  have hE' := hE.congr_of_eventuallyEq (f₁ := fun y => f y + L y (a, c)) (by
    filter_upwards [hΩ.mem_nhds hy] with y hy' using hval y hy')
  rw [hE'.fderiv] at hinj
  intro dx dt dv e1 e2 e3
  have h5 := @hinj ((dx, dt), dv) 0 (by
    rw [map_zero]
    refine Prod.ext (Prod.ext ?_ ?_) e3
    · exact sub_eq_zero.2 e1
    · exact (add_comm _ _).trans e2)
  exact ⟨congrArg (fun y => y.1.1) h5, congrArg (fun y => y.1.2) h5, congrArg (fun y => y.2) h5⟩

end Fold

/-- For almost every parameter `w` is a regular value of the tangent map. -/
theorem measure_tang [MeasurableSpace B] [BorelSpace B] (μ : Measure B) [μ.IsAddHaarMeasure]
    (hdim : finrank ℝ (X × X) = finrank ℝ Z) (hO : IsOpen O) (hD : ContDiffOn ℝ ∞ D O)
    (hK : ContDiffOn ℝ ∞ 𝒦 O) (hs : ∀ x ∈ O, ∀ v ≠ 0, ∀ z, ∃ a, fderiv ℝ 𝒦 x v a = z) (hw : w ≠ 0) :
    μ {a : B | ∃ x ∈ O, ∃ v : X, fderiv ℝ (chg D 𝒦 a) x v = w ∧
      ¬ Function.Injective (fderiv ℝ (tang (chg D 𝒦 a)) (x, v))} = 0 := by
  let Ω : Set (X × X) := {y | y.1 ∈ O ∧ y.2 ≠ 0}
  have hΩ : IsOpen Ω := (hO.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hm : MapsTo (fun y : X × X => y.1) Ω O := fun y hy => hy.1
  have hf : ContDiffOn ℝ ∞ (fun y : X × X => fderiv ℝ D y.1 y.2 - w) Ω :=
    (contDiffOn_fderiv_fst hO hD contDiff_fst contDiff_snd hm).sub contDiffOn_const
  have hL : ContDiffOn ℝ ∞ (fun y : X × X => fderiv ℝ 𝒦 y.1 y.2) Ω :=
    contDiffOn_fderiv_fst hO hK contDiff_fst contDiff_snd hm
  refine measure_mono_null ?_ (measure_badParam μ hdim hΩ hf hL
    fun y hy z => hs y.1 hy.1 y.2 hy.2 z)
  rintro a ⟨x, hx, v, h1, h2⟩
  have hv : v ≠ 0 := by
    rintro rfl
    exact hw (by rw [← h1, map_zero])
  have hval : ∀ y ∈ Ω, fderiv ℝ D y.1 y.2 - w + fderiv ℝ 𝒦 y.1 y.2 a = tang (chg D 𝒦 a) y - w := by
    intro y hy
    rw [tang, fderiv_chg hO hD hK a hy.1]
    abel
  have hy : (x, v) ∈ Ω := ⟨hx, hv⟩
  refine ⟨(x, v), hy, ?_, fun hinj => h2 ?_⟩
  · rw [hval _ hy]
    exact sub_eq_zero.2 h1
  · have h3 : (fun y : X × X => fderiv ℝ D y.1 y.2 - w + fderiv ℝ 𝒦 y.1 y.2 a) =ᶠ[𝓝 (x, v)]
        fun y => tang (chg D 𝒦 a) y - w := by
      filter_upwards [hΩ.mem_nhds hy] with y hy' using hval y hy'
    rwa [h3.fderiv_eq, fderiv_sub_const] at hinj

end SurfaceEmbedding.EulerEven
