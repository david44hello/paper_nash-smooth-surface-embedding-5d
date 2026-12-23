-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.ClosedExtension.Coords
public import SurfaceEmbedding.Proofs.ClosedExtension.Atlas
public import SurfaceEmbedding.Proofs.ClosedExtension.Grad
public import SurfaceEmbedding.Proofs.TensorBasics

@[expose] public section

/-!
# The double of a piece of an immersed surface

Let `ρ` be a smooth function on `M` with the regular value `0`. The double is the set
`{(p, t) : t² = ρ(p)}` in `M × ℝ`. The map `(p, t) ↦ F(p) + (t - δ) n(p)` is an immersion of the double
if `dF + (t - δ) dn` is injective there. This file gives its charts and a unit normal field.
-/

namespace SurfaceEmbedding.ClosedExtension

open Set Topology Manifold Filter Module
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The double `{(p, t) : t² = ρ(p)}`. -/
abbrev Dbl (ρ : M → ℝ) := {z : M × ℝ // z.2 ^ 2 = ρ z.1}

/-- The map `(p, t) ↦ F(p) + (t - δ) n(p)`. -/
noncomputable def dblMap (F n : M → E 4) (ρ : M → ℝ) (δ : ℝ) (s : Dbl ρ) : E 4 :=
  F s.1.1 + (s.1.2 - δ) • n s.1.1

/-- The linear map `dF + a dn` at `p`. -/
noncomputable def tilt (F n : M → E 4) (p : M) (a : ℝ) : E 2 →L[ℝ] E 4 :=
  (dmap F p : E 2 →L[ℝ] E 4) + a • (dmap n p : E 2 →L[ℝ] E 4)

/-- The linear map `dF + a dn` in a chart. -/
noncomputable def tiltIn (F n : M → E 4) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) (a : ℝ) :
    E 2 →L[ℝ] E 4 :=
  fderiv ℝ (F ∘ φ.symm) x + a • fderiv ℝ (n ∘ φ.symm) x

/-- The differential of a real function, as a linear form on `ℝ²`. -/
noncomputable def dreal (ρ : M → ℝ) (p : M) : E 2 →L[ℝ] ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ p

/-- The derivative of the inverse of a chart, as a linear map of `ℝ²`. -/
noncomputable def dsymm (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) : E 2 →L[ℝ] E 2 :=
  mfderiv (𝓡 2) (𝓡 2) φ.symm x

/-- The data of the double. -/
structure DblData (F n : M → E 4) (ρ : M → ℝ) (δ : ℝ) : Prop where
  smooth_F : Smooth F
  smooth_n : Smooth n
  norm_n : ∀ p, ‖n p‖ = 1
  inner_n : ∀ p (v : TangentSpace (𝓡 2) p), inner ℝ (dmap F p v) (n p) = 0
  smooth_rho : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ
  regular : ∀ p, ρ p = 0 → ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, p ∈ φ.source →
    fderiv ℝ (fun x => ρ (φ.symm x)) (φ p) ≠ 0
  inj : ∀ s : Dbl ρ, Function.Injective (tilt F n s.1.1 (s.1.2 - δ))

section Read

variable {F n : M → E 4} {ρ : M → ℝ} {δ : ℝ} {φ : OpenPartialHomeomorph M (E 2)} {x : E 2}

theorem tiltIn_eq (hF : Smooth F) (hn : Smooth n) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hx : x ∈ φ.target) (a : ℝ) :
    tiltIn F n φ x a = (tilt F n (φ.symm x) a).comp (dsymm φ x) := by
  ext1 v
  have h1 := fderiv_read hF hφ hx v
  have h2 := fderiv_read hn hφ hx v
  change fderiv ℝ (F ∘ φ.symm) x v + a • fderiv ℝ (n ∘ φ.symm) x v = _
  rw [h1, h2]
  rfl

theorem bijective_symm (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hx : x ∈ φ.target) :
    Function.Bijective (dsymm φ x) := by
  have h1 : Function.Injective (dsymm φ x).toLinearMap :=
    (chart_mdifferentiable hφ).symm.mfderiv_injective hx
  exact ⟨h1, LinearMap.injective_iff_surjective.1 h1⟩

theorem injective_tiltIn_iff (hF : Smooth F) (hn : Smooth n)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hx : x ∈ φ.target) (a : ℝ) :
    Function.Injective (tiltIn F n φ x a) ↔ Function.Injective (tilt F n (φ.symm x) a) := by
  rw [tiltIn_eq hF hn hφ hx]
  exact Function.Injective.of_comp_iff' (tilt F n (φ.symm x) a) (bijective_symm hφ hx)

theorem fderiv_read_real (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hx : x ∈ φ.target) :
    fderiv ℝ (fun y => ρ (φ.symm y)) x =
      (dreal ρ (φ.symm x)).comp (dsymm φ x) := by
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) ρ (φ.symm x) := (hρ _).mdifferentiableAt (by simp)
  ext1 v
  have h2 := mfderiv_comp_apply x h1 ((chart_mdifferentiable hφ).mdifferentiableAt_symm hx) v
  rw [mfderiv_eq_fderiv] at h2
  exact h2

/-- The gradient of `ρ` read in a chart. -/
theorem gradVec_read (hF : Smooth F) (hn : Smooth n) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hx : x ∈ φ.target) {a : ℝ}
    (hi : Function.Injective (tilt F n (φ.symm x) a)) :
    gradVec (tilt F n (φ.symm x) a) (dreal ρ (φ.symm x)) =
      gradVec (tiltIn F n φ x a) (fderiv ℝ (fun y => ρ (φ.symm y)) x) := by
  rw [tiltIn_eq hF hn hφ hx, fderiv_read_real hρ hφ hx, gradVec_comp hi _ (bijective_symm hφ hx)]

theorem contDiffAt_tiltIn (hF : Smooth F) (hn : Smooth n)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {z : E 2 × ℝ} (hz : z.1 ∈ φ.target) :
    ContDiffAt ℝ ∞ (fun z : E 2 × ℝ => tiltIn F n φ z.1 (z.2 - δ)) z := by
  have hd : ∀ {f : M → E 4}, Smooth f → ContDiffAt ℝ ∞ (fun z : E 2 × ℝ => fderiv ℝ (f ∘ φ.symm) z.1) z :=
    fun {f} hf => ContDiffAt.comp z (g := fderiv ℝ (f ∘ φ.symm)) (f := Prod.fst)
      (((contDiffOn_read hf hφ).fderiv_of_isOpen (m := ∞) φ.open_target (by simp)).contDiffAt
        (φ.open_target.mem_nhds hz)) contDiffAt_fst
  exact (hd hF).add ((contDiffAt_snd.sub contDiffAt_const).smul (hd hn))

/-- `dF + a dn` stays injective for small `a` over a compact set. -/
theorem exists_tilt_injective (hF : Imm F) (hn : Smooth n) [IsManifold (𝓡 2) ∞ M] {K : Set M}
    (hK : IsCompact K) :
    ∃ r > 0, ∀ a : ℝ, |a| ≤ r → ∀ p ∈ K, Function.Injective (tilt F n p a) := by
  have h1 : ∀ p ∈ K, ∀ᶠ z : ℝ × M in 𝓝 (0, p), Function.Injective (tilt F n z.2 z.1) := by
    intro p _
    set φ := chartAt (E 2) p
    have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
    have hp : p ∈ φ.source := mem_chart_source _ p
    have h2 := (contDiffAt_tiltIn (δ := 0) hF.1 hn hφ (z := (φ p, 0)) (φ.map_source hp)).continuousAt
    have h3 : ContinuousAt (fun z : ℝ × M => (φ z.2, z.1)) (0, p) :=
      ((φ.continuousAt hp).comp continuousAt_snd).prodMk continuousAt_fst
    have h4 := ContinuousAt.comp (f := fun z : ℝ × M => (φ z.2, z.1)) (x := ((0 : ℝ), p)) h2 h3
    have h5 : Function.Injective (tiltIn F n φ (φ p) (0 - 0)) := by
      rw [injective_tiltIn_iff hF.1 hn hφ (φ.map_source hp), φ.left_inv hp]
      have h6 : ∀ v : E 2, tilt F n p (0 - 0) v = dmap F p v := fun v => by
        change (dmap F p v : E 4) + (0 - 0 : ℝ) • (dmap n p v : E 4) = _
        rw [sub_zero, zero_smul, add_zero]
      intro v w hvw
      rw [h6, h6] at hvw
      exact hF.2 p hvw
    have h7 := h4.eventually ((ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := E 2)
      (F := E 4)).mem_nhds h5)
    filter_upwards [h7, (φ.open_source.preimage continuous_snd).mem_nhds hp] with z hz hz'
    have h8 : Function.Injective (tiltIn F n φ (φ z.2) (z.1 - 0)) := hz
    rwa [injective_tiltIn_iff hF.1 hn hφ (φ.map_source hz'), φ.left_inv hz', sub_zero] at h8
  have h2 := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun a p => Function.Injective (tilt F n p a)) h1
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨r / 2, by positivity, fun a ha => h3 ?_⟩
  rw [Real.dist_eq, sub_zero]
  linarith

end Read

section Charts

variable {F n : M → E 4} {ρ : M → ℝ} {δ : ℝ} {φ : OpenPartialHomeomorph M (E 2)}

/-- A chart of the double. Its inverse is `y ↦ (φ⁻¹(c₁(y)), c₂(y))` with a smooth immersion `c`. -/
structure IsDblChart (ρ : M → ℝ) (φ : OpenPartialHomeomorph M (E 2))
    (e : OpenPartialHomeomorph (Dbl ρ) (E 2)) (c : E 2 → E 2 × ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ c e.target
  mem : ∀ y ∈ e.target, (c y).1 ∈ φ.target
  symm_eq : ∀ y ∈ e.target, (e.symm y).1 = (φ.symm (c y).1, (c y).2)
  inj : ∀ y ∈ e.target, Function.Injective (fderiv ℝ c y)

theorem hasFDerivAt_level (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {z : E 2 × ℝ} (hz : z.1 ∈ φ.target) :
    HasFDerivAt (fun z : E 2 × ℝ => z.2 ^ 2 - ρ (φ.symm z.1))
      ((2 * z.2) • ContinuousLinearMap.snd ℝ (E 2) ℝ -
        (fderiv ℝ (fun x => ρ (φ.symm x)) z.1).comp (ContinuousLinearMap.fst ℝ (E 2) ℝ)) z := by
  have h1 : HasFDerivAt (fun x => ρ (φ.symm x)) (fderiv ℝ (fun x => ρ (φ.symm x)) z.1) z.1 :=
    (((contDiffOn_read_real hρ hφ).contDiffAt (φ.open_target.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun z : E 2 × ℝ => z.2 ^ 2)
      ((2 * z.2) • ContinuousLinearMap.snd ℝ (E 2) ℝ) z := by
    simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).pow 2
  exact h2.sub (h1.comp z hasFDerivAt_fst)

/-- Every point of the double has a chart. -/
theorem DblData.exists_chart (h : DblData F n ρ δ) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (s : Dbl ρ) (hs : s.1.1 ∈ φ.source) : ∃ e c, s ∈ e.source ∧ IsDblChart ρ φ e c := by
  set H : E 2 × ℝ → ℝ := fun z => z.2 ^ 2 - ρ (φ.symm z.1) with hH
  have hO : IsOpen (φ.target ×ˢ (univ : Set ℝ)) := φ.open_target.prod isOpen_univ
  have hHs : ContDiffOn ℝ ∞ H (φ.target ×ˢ univ) :=
    (contDiff_snd.pow 2).contDiffOn.sub
      ((contDiffOn_read_real h.smooth_rho hφ).comp contDiff_fst.contDiffOn fun z hz => hz.1)
  have hz : (φ s.1.1, s.1.2) ∈ φ.target ×ˢ (univ : Set ℝ) := ⟨φ.map_source hs, trivial⟩
  have hd : fderiv ℝ H (φ s.1.1, s.1.2) ≠ 0 := by
    rw [(hasFDerivAt_level h.smooth_rho hφ (z := (φ s.1.1, s.1.2)) hz.1).fderiv]
    intro h0
    have h1 : s.1.2 = 0 := by
      have h2 := congrArg (fun l : E 2 × ℝ →L[ℝ] ℝ => l (0, 1)) h0
      simpa using h2
    have h2 : ρ s.1.1 = 0 := by rw [← s.2, h1]; norm_num
    refine h.regular _ h2 φ hφ hs (ContinuousLinearMap.ext fun v => ?_)
    have h3 := congrArg (fun l : E 2 × ℝ →L[ℝ] ℝ => l (v, 0)) h0
    simpa using h3
  obtain ⟨G, hG, hGO, hG1, hG2, hG3⟩ := exists_level_coords (m := 2)
    (by simp) hO hHs hz hd
  set A : OpenPartialHomeomorph (M × ℝ) (ℝ × E 2) :=
    (φ.prod (OpenPartialHomeomorph.refl ℝ)).trans G with hA
  obtain ⟨e, he1, he2, he3⟩ := exists_level_chart (P := fun z : M × ℝ => z.2 ^ 2 = ρ z.1) A
    (fun w hw => by
      have h1 : (A w).1 = w.2 ^ 2 - ρ (φ.symm (φ w.1)) := hG1 (φ w.1, w.2)
      rw [h1, φ.left_inv hw.1.1, sub_eq_zero]) s
  have ht : ∀ y ∈ e.target, ((0 : ℝ), y) ∈ G.target := fun y hy => by
    rw [he2] at hy
    exact hy.1
  have hc : ContDiffOn ℝ ∞ (fun y : E 2 => G.symm ((0 : ℝ), y)) e.target :=
    hG3.comp (contDiff_const.prodMk contDiff_id).contDiffOn ht
  refine ⟨e, fun y => G.symm (0, y), ?_, hc, fun y hy => (hGO (G.map_target (ht y hy))).1, he3, ?_⟩
  · rw [he1]
    exact ⟨⟨hs, trivial⟩, hG⟩
  · intro y hy
    have h1 := ((hG2.contDiffAt (G.open_source.mem_nhds (G.map_target (ht y hy)))).differentiableAt
      (by simp)).hasFDerivAt.comp y
      ((hc.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (G ∘ fun y : E 2 => G.symm ((0 : ℝ), y))
        (ContinuousLinearMap.inr ℝ ℝ (E 2)) y := by
      refine (ContinuousLinearMap.inr ℝ ℝ (E 2)).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hy] with y' hy'
      exact G.right_inv (ht y' hy')
    have h3 := h1.unique h2
    intro v w hvw
    have h4 : ContinuousLinearMap.inr ℝ ℝ (E 2) v = ContinuousLinearMap.inr ℝ ℝ (E 2) w := by
      rw [← h3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hvw]
    exact congrArg Prod.snd h4

variable {e : OpenPartialHomeomorph (Dbl ρ) (E 2)} {c : E 2 → E 2 × ℝ} {y : E 2}

omit [ChartedSpace (E 2) M] in
theorem IsDblChart.hasFDerivAt (hc : IsDblChart ρ φ e c) (hy : y ∈ e.target) :
    HasFDerivAt c (fderiv ℝ c y) y :=
  ((hc.smooth.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt

omit [ChartedSpace (E 2) M] in
/-- The equation of the double in a chart. -/
theorem IsDblChart.sq_eq (hc : IsDblChart ρ φ e c) (hy : y ∈ e.target) :
    (c y).2 ^ 2 = ρ (φ.symm (c y).1) := by
  have h1 := (e.symm y).2
  rwa [hc.symm_eq y hy] at h1

/-- The equation of the tangent plane of the double in a chart. -/
theorem IsDblChart.tangent_eq (hc : IsDblChart ρ φ e c) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hy : y ∈ e.target) (w : E 2) :
    2 * (c y).2 * (fderiv ℝ c y w).2 =
      fderiv ℝ (fun x => ρ (φ.symm x)) (c y).1 (fderiv ℝ c y w).1 := by
  have h1 := (hasFDerivAt_level hρ hφ (hc.mem y hy)).comp y (hc.hasFDerivAt hy)
  have h2 : HasFDerivAt ((fun z : E 2 × ℝ => z.2 ^ 2 - ρ (φ.symm z.1)) ∘ c)
      (0 : E 2 →L[ℝ] ℝ) y := by
    refine (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hy] with y' hy'
    exact sub_eq_zero.2 (hc.sq_eq hy')
  have h3 := congrArg (fun l : E 2 →L[ℝ] ℝ => l w) (h1.unique h2)
  exact sub_eq_zero.1 h3

end Charts

section Map

variable {F n : M → E 4} {ρ : M → ℝ} {δ : ℝ} {φ : OpenPartialHomeomorph M (E 2)}
  {e : OpenPartialHomeomorph (Dbl ρ) (E 2)} {c : E 2 → E 2 × ℝ} {x y : E 2}

theorem DblData.inner_tiltIn (h : DblData F n ρ δ) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hx : x ∈ φ.target) (a : ℝ) (v : E 2) :
    inner ℝ (tiltIn F n φ x a v) (n (φ.symm x)) = 0 := by
  have h1 : inner ℝ (fderiv ℝ (F ∘ φ.symm) x v) (n (φ.symm x)) = 0 := by
    rw [fderiv_read h.smooth_F hφ hx]
    exact h.inner_n _ _
  have h2 : inner ℝ (fderiv ℝ (n ∘ φ.symm) x v) (n (φ.symm x)) = 0 := by
    have h3 : HasFDerivAt (n ∘ φ.symm) (fderiv ℝ (n ∘ φ.symm) x) x :=
      (((contDiffOn_read h.smooth_n hφ).contDiffAt (φ.open_target.mem_nhds hx)).differentiableAt
        (by simp)).hasFDerivAt
    have h4 := h3.inner ℝ h3
    have h5 : (fun y => inner ℝ ((n ∘ φ.symm) y) ((n ∘ φ.symm) y)) = fun _ : E 2 => (1 : ℝ) := by
      funext y
      rw [real_inner_self_eq_norm_sq, Function.comp_apply, h.norm_n, one_pow]
    rw [h5] at h4
    have h6 := congrArg (fun l : E 2 →L[ℝ] ℝ => l v) (h4.unique (hasFDerivAt_const 1 x))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      zero_apply, Function.comp_apply] at h6
    rw [real_inner_comm] at h6
    linarith
  change inner ℝ (fderiv ℝ (F ∘ φ.symm) x v + a • fderiv ℝ (n ∘ φ.symm) x v) (n (φ.symm x)) = 0
  rw [inner_add_left, real_inner_smul_left, h1, h2, mul_zero, add_zero]

/-- The derivative of the map of the double in a chart. -/
theorem DblData.hasFDerivAt_map (h : DblData F n ρ δ) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hc : IsDblChart ρ φ e c) (hy : y ∈ e.target) :
    HasFDerivAt (dblMap F n ρ δ ∘ e.symm)
      (((tiltIn F n φ (c y).1 ((c y).2 - δ)).comp (ContinuousLinearMap.fst ℝ (E 2) ℝ) +
        (ContinuousLinearMap.snd ℝ (E 2) ℝ).smulRight (n (φ.symm (c y).1))).comp (fderiv ℝ c y)) y := by
  have hd : ∀ {f : M → E 4}, Smooth f →
      HasFDerivAt (fun z : E 2 × ℝ => (f ∘ φ.symm) z.1)
        ((fderiv ℝ (f ∘ φ.symm) (c y).1).comp (ContinuousLinearMap.fst ℝ (E 2) ℝ)) (c y) :=
    fun {f} hf => HasFDerivAt.comp (c y) (((contDiffOn_read hf hφ).contDiffAt
      (φ.open_target.mem_nhds (hc.mem y hy))).differentiableAt (by simp)).hasFDerivAt hasFDerivAt_fst
  have h1 : HasFDerivAt (fun z : E 2 × ℝ => z.2 - δ) (ContinuousLinearMap.snd ℝ (E 2) ℝ) (c y) :=
    hasFDerivAt_snd.sub_const δ
  have h2 := ((hd h.smooth_F).add (h1.smul (hd h.smooth_n))).comp y (hc.hasFDerivAt hy)
  have h3 : dblMap F n ρ δ ∘ e.symm =ᶠ[𝓝 y]
      (fun z : E 2 × ℝ => (F ∘ φ.symm) z.1 + (z.2 - δ) • (n ∘ φ.symm) z.1) ∘ c := by
    filter_upwards [e.open_target.mem_nhds hy] with y' hy'
    simp only [Function.comp_apply, dblMap, hc.symm_eq y' hy']
  refine (h2.congr_of_eventuallyEq h3).congr_fderiv ?_
  ext1 w
  simp only [tiltIn, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Function.comp_apply]
  abel

theorem DblData.fderiv_map (h : DblData F n ρ δ) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hc : IsDblChart ρ φ e c) (hy : y ∈ e.target) (w : E 2) :
    fderiv ℝ (dblMap F n ρ δ ∘ e.symm) y w =
      tiltIn F n φ (c y).1 ((c y).2 - δ) (fderiv ℝ c y w).1 +
        (fderiv ℝ c y w).2 • n (φ.symm (c y).1) := by
  rw [(h.hasFDerivAt_map hφ hc hy).fderiv]
  rfl

theorem DblData.injective_tiltIn (h : DblData F n ρ δ)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hc : IsDblChart ρ φ e c) (hy : y ∈ e.target) :
    Function.Injective (tiltIn F n φ (c y).1 ((c y).2 - δ)) := by
  rw [injective_tiltIn_iff h.smooth_F h.smooth_n hφ (hc.mem y hy)]
  exact h.inj ⟨(φ.symm (c y).1, (c y).2), hc.sq_eq hy⟩

/-- In the charts of the double the map is a smooth immersion. -/
theorem DblData.goodChart (h : DblData F n ρ δ) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hc : IsDblChart ρ φ e c) : GoodChart (dblMap F n ρ δ) e where
  smooth := by
    have hd : ∀ {f : M → E 4}, Smooth f → ContDiffOn ℝ ∞ (fun y => (f ∘ φ.symm) (c y).1) e.target :=
      fun {f} hf => (contDiffOn_read hf hφ).comp (contDiff_fst.comp_contDiffOn hc.smooth) hc.mem
    refine ((hd h.smooth_F).add (((contDiff_snd.comp_contDiffOn hc.smooth).sub
      (contDiffOn_const (c := δ))).smul (hd h.smooth_n))).congr fun y hy => ?_
    change dblMap F n ρ δ (e.symm y) =
      (F ∘ φ.symm) (c y).1 + ((c y).2 - δ) • (n ∘ φ.symm) (c y).1
    rw [dblMap, hc.symm_eq y hy]
    rfl
  inj := by
    intro y hy
    rw [injective_iff_map_eq_zero]
    intro w hw
    rw [h.fderiv_map hφ hc hy] at hw
    have h1 : (fderiv ℝ c y w).2 = 0 := by
      have h2 := congrArg (fun u => inner ℝ u (n (φ.symm (c y).1))) hw
      simp only [inner_add_left, real_inner_smul_left, h.inner_tiltIn hφ (hc.mem y hy),
        real_inner_self_eq_norm_sq, h.norm_n, inner_zero_left] at h2
      linarith
    rw [h1, zero_smul, add_zero] at hw
    have h2 := h.injective_tiltIn hφ hc hy (hw.trans (map_zero _).symm)
    exact hc.inj y hy ((Prod.ext h2 h1 : fderiv ℝ c y w = 0).trans (map_zero _).symm)

end Map

section Normal

variable {F n : M → E 4} {ρ : M → ℝ} {δ : ℝ} {φ : OpenPartialHomeomorph M (E 2)}
  {e : OpenPartialHomeomorph (Dbl ρ) (E 2)} {c : E 2 → E 2 × ℝ} {y : E 2}

/-- A normal field of the double, not normalized: the gradient of `t² - ρ`. -/
noncomputable def dblGrad (F n : M → E 4) (ρ : M → ℝ) (δ : ℝ) (s : Dbl ρ) : E 4 :=
  (2 * s.1.2) • n s.1.1 - gradVec (tilt F n s.1.1 (s.1.2 - δ)) (dreal ρ s.1.1)

/-- The unit normal field of the double. -/
noncomputable def dblNormal (F n : M → E 4) (ρ : M → ℝ) (δ : ℝ) (s : Dbl ρ) : E 4 :=
  ‖dblGrad F n ρ δ s‖⁻¹ • dblGrad F n ρ δ s

theorem DblData.grad_read (h : DblData F n ρ δ) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hc : IsDblChart ρ φ e c) (hy : y ∈ e.target) :
    dblGrad F n ρ δ (e.symm y) = (2 * (c y).2) • (n ∘ φ.symm) (c y).1 -
      gradVec (tiltIn F n φ (c y).1 ((c y).2 - δ))
        (fderiv ℝ (fun x => ρ (φ.symm x)) (c y).1) := by
  rw [dblGrad, hc.symm_eq y hy, gradVec_read h.smooth_F h.smooth_n h.smooth_rho hφ (hc.mem y hy)
    (h.inj ⟨(φ.symm (c y).1, (c y).2), hc.sq_eq hy⟩)]
  rfl

theorem DblData.contDiffAt_grad (h : DblData F n ρ δ)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hc : IsDblChart ρ φ e c) (hy : y ∈ e.target) :
    ContDiffAt ℝ ∞ (dblGrad F n ρ δ ∘ e.symm) y := by
  have ht := φ.open_target.mem_nhds (hc.mem y hy)
  have h1 : ContDiffAt ℝ ∞ c y := hc.smooth.contDiffAt (e.open_target.mem_nhds hy)
  have h2 : ContDiffAt ℝ ∞ (fun z : E 2 × ℝ => fderiv ℝ (fun x => ρ (φ.symm x)) z.1) (c y) :=
    ContDiffAt.comp (c y) (g := fderiv ℝ (fun x => ρ (φ.symm x))) (f := Prod.fst)
      (((contDiffOn_read_real h.smooth_rho hφ).fderiv_of_isOpen (m := ∞) φ.open_target
        (by simp)).contDiffAt ht) contDiffAt_fst
  have h3 := contDiffAt_gradVec (contDiffAt_tiltIn (δ := δ) h.smooth_F h.smooth_n hφ (hc.mem y hy)) h2
    (h.injective_tiltIn hφ hc hy)
  have h4 : ContDiffAt ℝ ∞ (fun z : E 2 × ℝ => (n ∘ φ.symm) z.1) (c y) :=
    ContDiffAt.comp (c y) (g := n ∘ φ.symm) (f := Prod.fst)
      ((contDiffOn_read h.smooth_n hφ).contDiffAt ht) contDiffAt_fst
  have h5 := (((contDiffAt_const (c := (2 : ℝ))).mul contDiffAt_snd).smul h4).sub h3
  refine (h5.comp y h1).congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds hy] with y' hy' using h.grad_read hφ hc hy'

/-- The gradient of `t² - ρ` is not zero on the double. -/
theorem DblData.grad_ne_zero (h : DblData F n ρ δ)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hc : IsDblChart ρ φ e c) (hy : y ∈ e.target) :
    dblGrad F n ρ δ (e.symm y) ≠ 0 := by
  rw [h.grad_read hφ hc hy]
  intro h0
  have hi := h.injective_tiltIn hφ hc hy
  have h1 : (c y).2 = 0 := by
    have h2 := congrArg (fun u => inner ℝ u (n (φ.symm (c y).1))) h0
    simp only [inner_sub_left, real_inner_smul_left, Function.comp_apply, inner_zero_left,
      real_inner_self_eq_norm_sq, h.norm_n] at h2
    rw [gradVec, h.inner_tiltIn hφ (hc.mem y hy)] at h2
    linarith
  rw [h1, mul_zero, zero_smul, zero_sub, neg_eq_zero, ← h1] at h0
  have h2 : ρ (φ.symm (c y).1) = 0 := by rw [← hc.sq_eq hy, h1]; norm_num
  have h3 := h.regular _ h2 φ hφ (φ.map_target (hc.mem y hy))
  rw [φ.right_inv (hc.mem y hy)] at h3
  refine h3 (ContinuousLinearMap.ext fun v => ?_)
  rw [← inner_gradVec hi, h0, inner_zero_left]
  rfl

/-- The gradient of `t² - ρ` is orthogonal to the double. -/
theorem DblData.inner_grad (h : DblData F n ρ δ)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hc : IsDblChart ρ φ e c) (hy : y ∈ e.target)
    (w : E 2) :
    inner ℝ (fderiv ℝ (dblMap F n ρ δ ∘ e.symm) y w) (dblGrad F n ρ δ (e.symm y)) = 0 := by
  have hi := h.injective_tiltIn hφ hc hy
  have hm := hc.mem y hy
  have h1 := h.inner_tiltIn hφ hm ((c y).2 - δ)
  have h2 := inner_gradVec hi (fderiv ℝ (fun x => ρ (φ.symm x)) (c y).1) (fderiv ℝ c y w).1
  have h3 : inner ℝ (gradVec (tiltIn F n φ (c y).1 ((c y).2 - δ))
      (fderiv ℝ (fun x => ρ (φ.symm x)) (c y).1)) (n (φ.symm (c y).1)) = 0 := h1 _
  have h4 := hc.tangent_eq h.smooth_rho hφ hy w
  rw [real_inner_comm] at h2 h3
  rw [h.grad_read hφ hc hy, h.fderiv_map hφ hc hy]
  simp only [inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    Function.comp_apply, h1, h2, h3, real_inner_self_eq_norm_sq, h.norm_n]
  linarith

end Normal

end SurfaceEmbedding.ClosedExtension
