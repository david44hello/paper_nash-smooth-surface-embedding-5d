-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.NormalFields.Frame

@[expose] public section

/-!
# The index of a normal field at an isolated singular point

A normal field `s` on a punctured neighbourhood of `p` has index `k` at `p` if `s = f • n` with a
normal field `n` without zeros near `p` and a complex function `f` of order `k`. The complex numbers
act on the normal planes by the orientation of a chart. The index is the same in all charts, since a
change of the orientation conjugates `f` and also reverses the sign of its order. At a nondegenerate
zero of a smooth field the index is `zeroIndex`.
-/

namespace SurfaceEmbedding.NormalFields

open Set Topology Filter Manifold
open scoped ContDiff Manifold ComplexConjugate

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]
  {F s s' n : M → E 4} {φ ψ : OpenPartialHomeomorph M (E 2)} {p : M} {k l : ℤ}

section Reg

theorem Reg.congr (h : Reg F s p) (hs : s' =ᶠ[𝓝 p] s) : Reg F s' p :=
  ⟨h.smooth.congr_of_eventuallyEq hs, fun v => by rw [hs.eq_of_nhds]; exact h.normal v, by
    rw [hs.eq_of_nhds]; exact h.ne_zero⟩

theorem contMDiffAt_comp_chart (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ φ.source)
    {f : E 2 → ℂ} (hf : ContDiffAt ℝ ∞ f (φ p)) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => f (φ x)) p :=
  ContDiffAt.comp_contMDiffAt hf (contMDiffAt_of_mem_maximalAtlas hφ hp)

/-- A regular field times a complex function without zeros is regular. -/
theorem Reg.act (h : Reg F s p) (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ φ.source) {f : E 2 → ℂ} (hf : ContDiffAt ℝ ∞ f (φ p)) (h0 : f (φ p) ≠ 0) :
    Reg F (fun x => actF F φ x (f (φ x)) (s x)) p := by
  have h1 := (normal_iff hF.1 hφ hp).1 h.normal
  refine ⟨contMDiffAt_actF hF hφ hp (contMDiffAt_comp_chart hφ hp hf) h.smooth, ?_, ?_⟩
  · exact (normal_iff hF.1 hφ hp).2 ⟨inner_left_act h1.1, inner_right_act h1.2⟩
  · exact act_ne_zero (gramDet_tv_pos hF hφ hp) h1.1 h1.2 h0 h.ne_zero

omit [ChartedSpace (E 2) M] in
theorem tendsto_chart (φ : OpenPartialHomeomorph M (E 2)) (hp : p ∈ φ.source) :
    Tendsto φ (𝓝[≠] p) (𝓝[≠] (φ p)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(φ.continuousAt hp).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (φ.open_source.mem_nhds hp), self_mem_nhdsWithin] with x hx hxp
  exact fun h => hxp (φ.injOn hx hp h)

end Reg

/-- The field `s` has index `k` at `p`, seen in the chart `φ`. -/
def HasIdxIn (F s : M → E 4) (φ : OpenPartialHomeomorph M (E 2)) (p : M) (k : ℤ) : Prop :=
  ∃ (n : M → E 4) (f : E 2 → ℂ), (∀ᶠ x in 𝓝 p, Reg F n x) ∧ HasOrd f (φ p) k ∧
    ∀ᶠ x in 𝓝[≠] p, s x = actF F φ x (f (φ x)) (n x)

/-- The field `s` has index `k` at `p`. -/
def HasIdx (F s : M → E 4) (p : M) (k : ℤ) : Prop :=
  ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, p ∈ φ.source → HasIdxIn F s φ p k

namespace HasIdxIn

theorem congr (h : HasIdxIn F s φ p k) (hs : ∀ᶠ x in 𝓝[≠] p, s' x = s x) :
    HasIdxIn F s' φ p k := by
  obtain ⟨n, f, hn, hf, h1⟩ := h
  refine ⟨n, f, hn, hf, ?_⟩
  filter_upwards [h1, hs] with x h2 h3 using h3.trans h2

/-- Near a point with an index, off the point, the field is regular. -/
theorem eventually_reg [T1Space M] (h : HasIdxIn F s φ p k) (hF : Imm F)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ φ.source) :
    ∀ᶠ x in 𝓝[≠] p, Reg F s x := by
  obtain ⟨n, f, hn, hf, h1⟩ := h
  filter_upwards [nhdsWithin_le_nhds hn, (tendsto_chart φ hp).eventually hf.eventually,
    eventually_nhdsNE_nhds h1, nhdsWithin_le_nhds (φ.open_source.mem_nhds hp)] with x h2 h3 h4 h5
  exact (h2.act hF hφ h5 h3.1 h3.2).congr h4.2

/-- The index does not depend on the chart. -/
theorem change (h : HasIdxIn F s φ p k) (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ φ.source) (hp' : p ∈ ψ.source) :
    HasIdxIn F s ψ p k := by
  obtain ⟨n, f, hn, hf, h1⟩ := h
  have hτ := eventually_contDiffAt_change hφ hψ hp hp'
  have h0 : (φ ∘ ψ.symm) (ψ p) = φ p := by simp [ψ.left_inv hp']
  have hc : ContinuousAt (fun x => cdet φ ψ (ψ x)) p :=
    ContinuousAt.comp (continuousAt_cdet hφ hψ hp hp') (ψ.continuousAt hp')
  rw [← h0] at hf
  rcases lt_or_gt_of_ne (cdet_ne_zero hF hφ hψ hp hp') with hd | hd
  · refine ⟨n, fun y => conj (f ((φ ∘ ψ.symm) y)), hn, ?_, ?_⟩
    · simpa using (hasOrd_comp_neg hf hτ hd).conjugate
    · filter_upwards [h1, nhdsWithin_le_nhds (φ.open_source.mem_nhds hp),
        nhdsWithin_le_nhds (ψ.open_source.mem_nhds hp'),
        nhdsWithin_le_nhds (hc.eventually_lt continuousAt_const hd)] with x h2 h3 h4 h5
      rw [actF_change hF hφ hψ h3 h4, ite_eq_right (not_lt.2 (le_of_lt h5)), Complex.conj_conj, h2]
      simp [ψ.left_inv h4]
  · refine ⟨n, fun y => f ((φ ∘ ψ.symm) y), hn, hasOrd_comp_pos hf hτ hd, ?_⟩
    filter_upwards [h1, nhdsWithin_le_nhds (φ.open_source.mem_nhds hp),
      nhdsWithin_le_nhds (ψ.open_source.mem_nhds hp'),
      nhdsWithin_le_nhds (continuousAt_const.eventually_lt hc hd)] with x h2 h3 h4 h5
    rw [actF_change hF hφ hψ h3 h4, ite_eq_left h5, h2]
    simp [ψ.left_inv h4]

theorem hasIdx (h : HasIdxIn F s φ p k) (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ φ.source) : HasIdx F s p k := fun _ hψ hp' => h.change hF hφ hψ hp hp'

/-- Multiplication by a function of order `l` adds `l` to the index. -/
theorem act (h : HasIdxIn F s φ p k) (hF : Imm F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ φ.source) {g : E 2 → ℂ} (hg : HasOrd g (φ p) l) :
    HasIdxIn F (fun x => actF F φ x (g (φ x)) (s x)) φ p (k + l) := by
  obtain ⟨n, f, hn, hf, h1⟩ := h
  have h2 := hg.mul hf
  rw [add_comm] at h2
  refine ⟨n, _, hn, h2, ?_⟩
  filter_upwards [h1, nhdsWithin_le_nhds hn, nhdsWithin_le_nhds (φ.open_source.mem_nhds hp)]
    with x h3 h4 h5
  have h6 := (normal_iff hF.1 hφ h5).1 h4.normal
  rw [h3]
  exact (act_mul (gramDet_tv_pos hF hφ h5) h6.1 h6.2).symm

end HasIdxIn

/-- A regular field has index zero. -/
theorem hasIdx_zero (h : ∀ᶠ x in 𝓝 p, Reg F s x) : HasIdx F s p 0 := by
  intro φ _ _
  refine ⟨s, fun _ => 1, h, hasOrd_zero (Eventually.of_forall fun _ => contDiffAt_const)
    one_ne_zero, Eventually.of_forall fun x => ?_⟩
  exact act_one.symm

section Zero

theorem coor_zero (a b n : E 4) : coor a b n 0 = 0 := by
  apply Complex.ext <;> simp [coor]

/-- The Jacobian determinant of the complex coordinate of a normal field at a zero. -/
theorem jdet_coor {a b n s : E 2 → E 4} {y₀ : E 2} (ha : ContDiffAt ℝ ∞ a y₀)
    (hb : ContDiffAt ℝ ∞ b y₀) (hn : ContDiffAt ℝ ∞ n y₀) (hs : ContDiffAt ℝ ∞ s y₀)
    (h : 0 < gramDet (a y₀) (b y₀)) (hn0 : n y₀ ≠ 0) (h0 : s y₀ = 0) :
    jdet (fun y => coor (a y) (b y) (n y) (s y)) y₀ =
      (inner ℝ (fderiv ℝ s y₀ (e 0)) (n y₀) *
          inner ℝ (fderiv ℝ s y₀ (e 1)) (rot (a y₀) (b y₀) (n y₀)) -
        inner ℝ (fderiv ℝ s y₀ (e 0)) (rot (a y₀) (b y₀) (n y₀)) *
          inner ℝ (fderiv ℝ s y₀ (e 1)) (n y₀)) * ((inner ℝ (n y₀) (n y₀))⁻¹) ^ 2 := by
  have hnn : inner ℝ (n y₀) (n y₀) ≠ 0 := fun h1 => hn0 (inner_self_eq_zero.1 h1)
  have hi : ContDiffAt ℝ ∞ (fun y => (inner ℝ (n y) (n y))⁻¹) y₀ := (hn.inner ℝ hn).inv hnn
  have hr := contDiffAt_rot ha hb hn h
  have hf := (contDiffAt_coor ha hb hn hs h hn0).differentiableAt (by simp)
  have hs' := hs.differentiableAt (by simp)
  have key : ∀ m : E 2 → E 4, ContDiffAt ℝ ∞ m y₀ → ∀ v,
      fderiv ℝ (fun y => inner ℝ (s y) (m y) / inner ℝ (n y) (n y)) y₀ v =
        inner ℝ (fderiv ℝ s y₀ v) (m y₀) * (inner ℝ (n y₀) (n y₀))⁻¹ := by
    intro m hm v
    have h1 : (fun y => inner ℝ (s y) (m y) / inner ℝ (n y) (n y)) =
        fun y => inner ℝ (s y) ((inner ℝ (n y) (n y))⁻¹ • m y) := by
      ext y
      rw [real_inner_smul_right, div_eq_inv_mul]
    have h2 : DifferentiableAt ℝ (fun y => (inner ℝ (n y) (n y))⁻¹ • m y) y₀ :=
      (hi.smul hm).differentiableAt (by simp)
    rw [h1, fderiv_inner_apply ℝ hs' h2, h0, inner_zero_left,
      zero_add, real_inner_smul_right, mul_comm]
  have hre : ∀ v, (fderiv ℝ (fun y => coor (a y) (b y) (n y) (s y)) y₀ v).re =
      inner ℝ (fderiv ℝ s y₀ v) (n y₀) * (inner ℝ (n y₀) (n y₀))⁻¹ := by
    intro v
    rw [← key n hn v]
    have h1 := (Complex.reCLM.hasFDerivAt.comp y₀ hf.hasFDerivAt).fderiv
    exact (congrArg (fun L => L v) h1).symm
  have him : ∀ v, (fderiv ℝ (fun y => coor (a y) (b y) (n y) (s y)) y₀ v).im =
      inner ℝ (fderiv ℝ s y₀ v) (rot (a y₀) (b y₀) (n y₀)) * (inner ℝ (n y₀) (n y₀))⁻¹ := by
    intro v
    rw [← key _ hr v]
    have h1 := (Complex.imCLM.hasFDerivAt.comp y₀ hf.hasFDerivAt).fderiv
    exact (congrArg (fun L => L v) h1).symm
  rw [jdet, hre, hre, him, him]
  ring

theorem contDiffAt_symm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {u : M → W}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ φ.source)
    (hu : ContMDiffAt (𝓡 2) 𝓘(ℝ, W) ∞ u p) : ContDiffAt ℝ ∞ (fun y => u (φ.symm y)) (φ p) := by
  refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (φ p) ?_
    (contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hp)))
  rwa [φ.left_inv hp]

/-- The derivative in the preferred chart at the point. -/
theorem dmap_eq_fderiv_at (hs : ContMDiffAt (𝓡 2) (𝓡 4) ∞ s p) (v : E 2) :
    dmap s p v = fderiv ℝ (fun y => s ((chartAt (E 2) p).symm y)) (chartAt (E 2) p p) v := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 4) s p := hs.mdifferentiableAt (by simp)
  have h2 : writtenInExtChartAt (𝓡 2) (𝓡 4) p s = fun y => s ((chartAt (E 2) p).symm y) := by
    ext x
    simp [writtenInExtChartAt, extChartAt]
  have h3 : dmap s p v = fderivWithin ℝ (writtenInExtChartAt (𝓡 2) (𝓡 4) p s) (range (𝓡 2))
      (extChartAt (𝓡 2) p p) v := by
    rw [dmap, mfderiv, ite_eq_left h1]
    rfl
  rw [h3, h2]
  simp [extChartAt]

/-- At a nondegenerate zero of a smooth normal field the index is `zeroIndex`. -/
theorem hasIdx_zeroIndex [IsManifold (𝓡 2) ∞ M] (hF : Imm F)
    (hs : ∀ᶠ x in 𝓝 p, ContMDiffAt (𝓡 2) (𝓡 4) ∞ s x ∧
      ∀ v : TangentSpace (𝓡 2) x, inner ℝ (dmap F x v) (s x) = 0)
    (h0 : s p = 0) (hz : zeroIndex F s p ≠ 0) : HasIdx F s p (zeroIndex F s p) := by
  have hφ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ (chartAt (E 2) p).source := mem_chart_source _ p
  have hds := dmap_eq_fderiv_at (s := s) hs.self_of_nhds.1
  have hdF := Oblique.dmap_eq_fderiv hF.1 p
  set φ := chartAt (E 2) p
  obtain ⟨n, hn⟩ := exists_local hF p
  let f : E 2 → ℂ := fun y => coor (tv F φ 0 (φ.symm y)) (tv F φ 1 (φ.symm y)) (n (φ.symm y))
    (s (φ.symm y))
  have hgood : ∀ᶠ x in 𝓝 p, x ∈ φ.source ∧ Reg F n x ∧ ContMDiffAt (𝓡 2) (𝓡 4) ∞ s x ∧
      ∀ v : TangentSpace (𝓡 2) x, inner ℝ (dmap F x v) (s x) = 0 := by
    filter_upwards [φ.open_source.mem_nhds hp, hn, hs] with x h1 h2 h3 using ⟨h1, h2, h3⟩
  have hf : ∀ᶠ y in 𝓝 (φ p), ContDiffAt ℝ ∞ f y := by
    have h1 : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
      have := φ.continuousAt_symm (φ.map_source hp)
      rwa [ContinuousAt, φ.left_inv hp] at this
    filter_upwards [h1.eventually hgood, φ.open_target.mem_nhds (φ.map_source hp)] with y h2 h3
    have h4 := contDiffAt_symm hφ h2.1
      (contMDiffAt_coor hF hφ h2.1 h2.2.1.smooth h2.2.1.ne_zero h2.2.2.1)
    rwa [φ.right_inv h3] at h4
  have hinv : φ.symm (φ p) = p := φ.left_inv hp
  have hf0 : f (φ p) = 0 := by
    simp only [f, hinv, h0]
    exact coor_zero _ _ _
  have hpos := gramDet_tv_pos hF hφ hp
  have hN := hn.self_of_nhds
  have hN' := (normal_iff hF.1 hφ hp).1 hN.normal
  set a := tv F φ 0 p with ha
  set b := tv F φ 1 p with hb
  set s₀ := fderiv ℝ (fun y => s (φ.symm y)) (φ p) (e 0) with hs₀
  set s₁ := fderiv ℝ (fun y => s (φ.symm y)) (φ p) (e 1) with hs₁
  have hnn : 0 < inner ℝ (n p) (n p) := real_inner_self_pos.2 hN.ne_zero
  have hj : jdet f (φ p) = (inner ℝ s₀ (n p) * inner ℝ s₁ (rot a b (n p)) -
      inner ℝ s₀ (rot a b (n p)) * inner ℝ s₁ (n p)) * ((inner ℝ (n p) (n p))⁻¹) ^ 2 := by
    have h1 := jdet_coor (contDiffAt_symm hφ hp (contMDiffAt_tv hF.1 hφ hp 0))
      (contDiffAt_symm hφ hp (contMDiffAt_tv hF.1 hφ hp 1)) (contDiffAt_symm hφ hp hN.smooth)
      (contDiffAt_symm hφ hp hs.self_of_nhds.1) (by rwa [hinv]) (by rw [hinv]; exact hN.ne_zero)
      (by rw [hinv, h0])
    rw [hinv] at h1
    exact h1
  have hD : zeroIndex F s p = SignType.sign (inner ℝ (cross a b s₀) s₁) := by
    rw [← det_rows, zeroIndex, hds, hds, hdF, hdF]
    rfl
  have hsign : inner ℝ (cross a b s₀) s₁ * (√(gramDet a b) * inner ℝ (n p) (n p)) =
      gramDet a b * (jdet f (φ p) * inner ℝ (n p) (n p) ^ 2) := by
    have h1 := det_mul_det a b (n := n p) (m := rot a b (n p)) (s₀ := s₀) (s₁ := s₁) hN'.1 hN'.2
      inner_left_rot inner_right_rot
    have h2 : cross a b (n p) = √(gramDet a b) • rot a b (n p) := by
      rw [rot, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne', one_smul]
    rw [h2, real_inner_smul_left, inner_rot_rot hpos hN'.1 hN'.2] at h1
    rw [h1, hj]
    field_simp
  have hq : 0 < √(gramDet a b) * inner ℝ (n p) (n p) := mul_pos (Real.sqrt_pos.2 hpos) hnn
  have hq' : 0 < gramDet a b * inner ℝ (n p) (n p) ^ 2 := mul_pos hpos (pow_pos hnn 2)
  have hord : HasOrd f (φ p) (zeroIndex F s p) := by
    rw [hD] at hz ⊢
    rcases lt_trichotomy (inner ℝ (cross a b s₀) s₁) 0 with h1 | h1 | h1
    · rw [sign_neg h1]
      refine hasOrd_of_jdet_neg hf hf0 ?_
      by_contra h2
      nlinarith [mul_neg_of_neg_of_pos h1 hq, mul_nonneg (not_lt.1 h2) hq'.le]
    · simp [h1] at hz
    · rw [sign_pos h1]
      refine hasOrd_of_jdet_pos hf hf0 ?_
      by_contra h2
      nlinarith [mul_pos h1 hq, mul_nonneg (neg_nonneg.2 (not_lt.1 h2)) hq'.le]
  refine HasIdxIn.hasIdx ⟨n, f, hn, hord, nhdsWithin_le_nhds ?_⟩ hF hφ hp
  filter_upwards [hgood] with x hx
  have h1 := (normal_iff hF.1 hφ hx.1).1 hx.2.1.normal
  have h2 := (normal_iff hF.1 hφ hx.1).1 hx.2.2.2
  simp only [f, φ.left_inv hx.1]
  exact (act_coor (gramDet_tv_pos hF hφ hx.1) h1.1 h1.2 hx.2.1.ne_zero h2.1 h2.2).symm

end Zero

end SurfaceEmbedding.NormalFields
