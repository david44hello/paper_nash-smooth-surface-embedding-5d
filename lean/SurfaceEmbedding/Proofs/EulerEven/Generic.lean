-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.EulerEven.System
public import SurfaceEmbedding.Proofs.EulerEven.Family

@[expose] public section

/-!
# A generic immersion near a given one

Every immersion of a closed surface in `ℝ⁴` is joined by a short segment of immersions to one for which
a given vector `w ≠ 0` is a regular value of the tangent map and all singular solutions of
`F p - F q = t w` with `p ≠ q` are folds.
-/

namespace SurfaceEmbedding.EulerEven

open Set Topology Filter Manifold MeasureTheory
open scoped ContDiff Manifold

section Normalization

/-- The sum of the squares of the norms. -/
noncomputable def sq2 (v : E 2 × E 2) : ℝ := ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2

theorem contDiff_sq2 : ContDiff ℝ ∞ sq2 := (contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ)

theorem sq2_pos {v : E 2 × E 2} (hv : v ≠ 0) : 0 < sq2 v := by
  by_contra h
  have h1 : ‖v.1‖ ^ 2 = 0 := by
    have := sq_nonneg ‖v.1‖
    have := sq_nonneg ‖v.2‖
    simp only [sq2] at h
    linarith
  have h2 : ‖v.2‖ ^ 2 = 0 := by
    simp only [sq2] at h
    have := sq_nonneg ‖v.2‖
    linarith
  exact hv (Prod.ext (by simpa using h1) (by simpa using h2))

theorem sq2_smul (s : ℝ) (v : E 2 × E 2) : sq2 (s • v) = s ^ 2 * sq2 v := by
  simp only [sq2, Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem fderiv_sq2 (v : E 2 × E 2) : fderiv ℝ sq2 v v = 2 * sq2 v := by
  have h1 := ((hasStrictFDerivAt_norm_sq v.1).hasFDerivAt.comp v hasFDerivAt_fst).add
    ((hasStrictFDerivAt_norm_sq v.2).hasFDerivAt.comp v hasFDerivAt_snd)
  have h2 : HasFDerivAt sq2 _ v := h1
  rw [h2.fderiv]
  simp only [sq2, _root_.add_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    real_inner_self_eq_norm_sq, nsmul_eq_mul]
  push_cast
  ring

end Normalization

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F : M → E 4} {w : E 4}

/-- The difference map in two charts. -/
noncomputable def dif {W : Type*} [AddCommGroup W] (F : M → W) (φ ψ : OpenPartialHomeomorph M (E 2))
    (x : E 2 × E 2) : W := F (φ.symm x.1) - F (ψ.symm x.2)

/-- The generic conditions for the direction `w`. -/
structure Good (F : M → E 4) (w : E 4) : Prop where
  tangent : ∀ p, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, p ∈ φ.source ∧
    ∀ δ, fderiv ℝ (F ∘ φ.symm) (φ p) δ = w →
      Function.Injective (fderiv ℝ (tang (F ∘ φ.symm)) (φ p, δ))
  pair : ∀ p q, p ≠ q → ∃ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M,
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, p ∈ φ.source ∧ q ∈ ψ.source ∧
      ∀ t : ℝ, F p - F q = t • w → Function.Injective (fderiv ℝ (dif F φ ψ) (φ p, ψ q)) ∨
        ∃ (v : E 2 × E 2) (ℓ : E 2 × E 2 →L[ℝ] ℝ), fderiv ℝ (dif F φ ψ) (φ p, ψ q) v = 0 ∧ ℓ v ≠ 0 ∧
          FoldAt (dif F φ ψ) w (φ p, ψ q) v ℓ

section Smooth

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : M → W}
  {φ ψ : OpenPartialHomeomorph M (E 2)}

theorem contDiffOn_symm (hK : ContMDiff (𝓡 2) 𝓘(ℝ, W) ∞ K)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) : ContDiffOn ℝ ∞ (K ∘ φ.symm) φ.target :=
  contMDiffOn_iff_contDiffOn.mp (hK.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hφ))

theorem contDiffOn_dif (hK : ContMDiff (𝓡 2) 𝓘(ℝ, W) ∞ K)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) :
    ContDiffOn ℝ ∞ (dif K φ ψ) (φ.target ×ˢ ψ.target) :=
  ((contDiffOn_symm hK hφ).comp contDiffOn_fst fun _ hx => hx.1).sub
    ((contDiffOn_symm hK hψ).comp contDiffOn_snd fun _ hx => hx.2)

theorem fderiv_dif (hK : ContMDiff (𝓡 2) 𝓘(ℝ, W) ∞ K)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    {x : E 2 × E 2} (h1 : x.1 ∈ φ.target) (h2 : x.2 ∈ ψ.target) (v : E 2 × E 2) :
    fderiv ℝ (dif K φ ψ) x v =
      fderiv ℝ (K ∘ φ.symm) x.1 v.1 - fderiv ℝ (K ∘ ψ.symm) x.2 v.2 := by
  have h3 := (((contDiffOn_symm hK hφ).contDiffAt
    (φ.open_target.mem_nhds h1)).differentiableAt (by simp)).hasFDerivAt
  have h4 := (((contDiffOn_symm hK hψ).contDiffAt
    (ψ.open_target.mem_nhds h2)).differentiableAt (by simp)).hasFDerivAt
  have h5 : HasFDerivAt (dif K φ ψ) _ x :=
    (h3.comp x hasFDerivAt_fst).sub (h4.comp x hasFDerivAt_snd)
  rw [h5.fderiv]
  rfl

end Smooth

/-- The pairs of coordinates of different points. -/
def offDiag (φ ψ : OpenPartialHomeomorph M (E 2)) : Set (E 2 × E 2) :=
  {x | x ∈ φ.target ×ˢ ψ.target ∧ φ.symm x.1 ≠ ψ.symm x.2}

omit [ChartedSpace (E 2) M] in
theorem isOpen_offDiag [T2Space M] (φ ψ : OpenPartialHomeomorph M (E 2)) :
    IsOpen (offDiag φ ψ) := by
  have h1 : ContinuousOn (fun x : E 2 × E 2 => (φ.symm x.1, ψ.symm x.2)) (φ.target ×ˢ ψ.target) :=
    (φ.continuousOn_symm.comp continuousOn_fst fun _ hx => hx.1).prodMk
      (ψ.continuousOn_symm.comp continuousOn_snd fun _ hx => hx.2)
  exact h1.isOpen_inter_preimage (φ.open_target.prod ψ.open_target) isClosed_diagonal.isOpen_compl

variable [IsManifold (𝓡 2) ∞ M]

section Perturb

variable {m : ℕ} {K : M → E m →L[ℝ] E 4}

omit [IsManifold (𝓡 2) ∞ M] in
theorem smooth_chg (hF : Smooth F) (hK : ContMDiff (𝓡 2) 𝓘(ℝ, E m →L[ℝ] E 4) ∞ K) (a : E m) :
    Smooth (chg F K a) := by
  have h1 : ContMDiff (𝓡 2) (𝓡 4) ∞ fun p => K p a := hK.clm_apply contMDiff_const
  exact ContMDiff.add hF h1

/-- For small parameters the changed map is an immersion. -/
theorem exists_imm [CompactSpace M] (hF : Imm F)
    (hK : ContMDiff (𝓡 2) 𝓘(ℝ, E m →L[ℝ] E 4) ∞ K) :
    ∃ ε > 0, ∀ a : E m, ‖a‖ < ε → Imm (chg F K a) := by
  have h := (isCompact_univ (X := M)).eventually_forall_of_forall_eventually (x₀ := (0 : E m))
    (P := fun a p => Function.Injective (dmap (chg F K a) p)) fun p _ => ?_
  · obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨ε, hε, fun a ha => ⟨smooth_chg hF.1 hK a, fun p =>
      h1 (by rwa [dist_zero_right]) p (mem_univ p)⟩⟩
  set φ := chartAt (E 2) p with hφdef
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ φ.source := mem_chart_source _ p
  have hx := φ.map_source hp
  have hFφ : ContDiffOn ℝ ∞ (F ∘ φ.symm) φ.target := contDiffOn_symm hF.1 hφ
  have hKφ := contDiffOn_symm hK hφ
  have h1 : ContinuousAt (fderiv ℝ (F ∘ φ.symm)) (φ p) :=
    ((hFφ.contDiffAt (φ.open_target.mem_nhds hx)).fderiv_right (m := 1) (by simp)).continuousAt
  have h2 : ContinuousAt (fderiv ℝ (K ∘ φ.symm)) (φ p) :=
    ((hKφ.contDiffAt (φ.open_target.mem_nhds hx)).fderiv_right (m := 1) (by simp)).continuousAt
  have h3 : ContinuousAt (fun z : E m × M => φ z.2) (0, p) :=
    ContinuousAt.comp (g := φ) (f := Prod.snd) (x := ((0 : E m), p)) (φ.continuousAt hp)
      continuousAt_snd
  have h4 : ContinuousAt (fun z : E m × M => fderiv ℝ (F ∘ φ.symm) (φ z.2) +
      (ContinuousLinearMap.flip (fderiv ℝ (K ∘ φ.symm) (φ z.2))) z.1) (0, p) := by
    refine (ContinuousAt.comp (g := fderiv ℝ (F ∘ φ.symm)) (x := ((0 : E m), p)) h1 h3).add ?_
    refine ContinuousAt.clm_apply ?_ continuousAt_fst
    exact ((ContinuousLinearMap.flipₗᵢ ℝ (E 2) (E m) (E 4)).continuous.continuousAt).comp
      (ContinuousAt.comp (g := fderiv ℝ (K ∘ φ.symm)) (x := ((0 : E m), p)) h2 h3)
  have h5 := h4.eventually_mem (ContinuousLinearMap.isOpen_injective.mem_nhds (by
    change Function.Injective _
    simpa using CrossingControl.injective_fderiv_read_imm hF hφ hx))
  filter_upwards [h5, continuousAt_snd.eventually (φ.open_source.mem_nhds hp)] with z hz hq
  refine Oblique.injective_dmap (smooth_chg hF.1 hK z.1) hφ hq ?_
  have h6 : fderiv ℝ (chg F K z.1 ∘ φ.symm) (φ z.2) = fderiv ℝ (F ∘ φ.symm) (φ z.2) +
      (ContinuousLinearMap.flip (fderiv ℝ (K ∘ φ.symm) (φ z.2))) z.1 := by
    ext1 v
    exact fderiv_chg φ.open_target hFφ hKφ z.1 (φ.map_source hq) v
  rw [h6]
  exact hz

end Perturb

/-- Near every immersion there is a generic one. -/
theorem exists_good [T2Space M] [CompactSpace M] [SecondCountableTopology M] (hF : Imm F)
    (hw : w ≠ 0) : ∃ F₁ : M → E 4, Smooth F₁ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Imm fun p => F p + s • (F₁ p - F p)) ∧ Good F₁ w := by
  obtain ⟨m, K, hK⟩ := exists_rich (M := M)
  obtain ⟨ε, hε, himm⟩ := exists_imm hF hK.smooth
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.countable_cover_nhds
    fun p : M => (chartAt (E 2) p).open_source.mem_nhds (mem_chart_source (E 2) p)
  have hat : ∀ α : M, chartAt (E 2) α ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := fun α =>
    IsManifold.chart_mem_maximalAtlas α
  have hcov : ∀ p : M, ∃ α ∈ T, p ∈ (chartAt (E 2) α).source := fun p => by
    simpa using mem_iUnion₂.1 (hT.symm ▸ mem_univ p : p ∈ ⋃ x ∈ T, (chartAt (E 2) x).source)
  let ch : M → OpenPartialHomeomorph M (E 2) := fun α => chartAt (E 2) α
  -- the exceptional parameters
  let N₁ : M → Set (E m) := fun α => {a | ∃ x ∈ (ch α).target, ∃ v : E 2,
    fderiv ℝ (chg (F ∘ (ch α).symm) (K ∘ (ch α).symm) a) x v = w ∧
      ¬ Function.Injective (fderiv ℝ (tang (chg (F ∘ (ch α).symm) (K ∘ (ch α).symm) a)) (x, v))}
  let N₂ : M → M → Set (E m × ℝ) := fun α β => {b | ∃ x ∈ offDiag (ch α) (ch β),
    ∃ (t : ℝ) (v : E 2 × E 2), v ≠ 0 ∧
      chg (dif F (ch α) (ch β)) (dif K (ch α) (ch β)) b.1 x = t • w ∧
      fderiv ℝ (chg (dif F (ch α) (ch β)) (dif K (ch α) (ch β)) b.1) x v = 0 ∧ sq2 v = b.2 ∧
        ¬ FoldAt (chg (dif F (ch α) (ch β)) (dif K (ch α) (ch β)) b.1) w x v (fderiv ℝ sq2 v)}
  have h1 : ∀ α, volume (N₁ α) = 0 := fun α =>
    measure_tang volume (by simp) (ch α).open_target (contDiffOn_symm hF.1 (hat α))
      (contDiffOn_symm hK.smooth (hat α)) (hK.tangent _ (hat α)) hw
  have : (volume : Measure (E m × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h2 : ∀ α β, volume (N₂ α β) = 0 := fun α β => by
    refine measure_fold volume (by simp) (isOpen_offDiag _ _)
      ((contDiffOn_dif hF.1 (hat α) (hat β)).mono fun x hx => hx.1)
      ((contDiffOn_dif hK.smooth (hat α) (hat β)).mono fun x hx => hx.1) contDiff_sq2 ?_ w
    intro x hx v hv z₁ z₂
    obtain ⟨a, h3, h4⟩ := hK.pair _ (hat α) _ (hat β) x.1 hx.1.1 x.2 hx.1.2 hx.2 v.1 v.2 hv z₁ z₂
    refine ⟨a, h3, ?_⟩
    rw [fderiv_dif hK.smooth (hat α) (hat β) hx.1.1 hx.1.2]
    exact h4
  have h3 : volume ((⋃ α ∈ T, N₁ α) ×ˢ (univ : Set ℝ) ∪ ⋃ α ∈ T, ⋃ β ∈ T, N₂ α β) = 0 := by
    refine measure_union_null ?_ ((measure_biUnion_null_iff hTc).2 fun α _ =>
      (measure_biUnion_null_iff hTc).2 fun β _ => h2 α β)
    rw [Measure.volume_eq_prod, Measure.prod_prod, (measure_biUnion_null_iff hTc).2 fun α _ => h1 α,
      zero_mul]
  obtain ⟨b, hb, hb'⟩ : ∃ b ∈ Metric.ball (0 : E m) ε ×ˢ Ioi (0 : ℝ),
      b ∉ (⋃ α ∈ T, N₁ α) ×ˢ (univ : Set ℝ) ∪ ⋃ α ∈ T, ⋃ β ∈ T, N₂ α β := by
    by_contra! h
    have h4 := measure_mono_null h h3
    exact ((Metric.isOpen_ball.prod isOpen_Ioi).measure_pos volume
      ⟨(0, 1), Metric.mem_ball_self hε, mem_Ioi.2 one_pos⟩).ne' h4
  obtain ⟨a, c⟩ := b
  have ha : ‖a‖ < ε := by simpa using hb.1
  have hc : 0 < c := hb.2
  have ha1 : ∀ α ∈ T, a ∉ N₁ α := fun α hα h =>
    hb' (Or.inl ⟨mem_iUnion₂.2 ⟨α, hα, h⟩, mem_univ _⟩)
  have ha2 : ∀ α ∈ T, ∀ β ∈ T, (a, c) ∉ N₂ α β := fun α hα β hβ h =>
    hb' (Or.inr (mem_iUnion₂.2 ⟨α, hα, mem_iUnion₂.2 ⟨β, hβ, h⟩⟩))
  refine ⟨chg F K a, smooth_chg hF.1 hK.smooth a, fun s hs => ?_, ?_, ?_⟩
  · have h4 : (fun p => F p + s • (chg F K a p - F p)) = chg F K (s • a) := by
      ext1 p
      simp only [chg, add_sub_cancel_left, map_smul]
    rw [h4]
    refine himm _ (lt_of_le_of_lt ?_ ha)
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg a) hs.2
  · intro p
    obtain ⟨α, hα, hp⟩ := hcov p
    refine ⟨ch α, hat α, hp, fun δ hδ => ?_⟩
    by_contra h
    exact ha1 α hα ⟨ch α p, (ch α).map_source hp, δ, hδ, h⟩
  · intro p q hpq
    obtain ⟨α, hα, hp⟩ := hcov p
    obtain ⟨β, hβ, hq⟩ := hcov q
    refine ⟨ch α, hat α, ch β, hat β, hp, hq, fun t ht => ?_⟩
    have h4 : dif (chg F K a) (ch α) (ch β) = chg (dif F (ch α) (ch β)) (dif K (ch α) (ch β)) a := by
      ext1 x
      simp only [dif, chg, _root_.sub_apply]
      abel
    by_contra! h
    obtain ⟨h5, h6⟩ := h
    rw [injective_iff_map_eq_zero] at h5
    push Not at h5
    obtain ⟨v, hv, hv0⟩ := h5
    have h7 := sq2_pos hv0
    let r := √(c / sq2 v)
    have hr : r ^ 2 = c / sq2 v := Real.sq_sqrt (by positivity)
    have hr0 : r ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have h8 : sq2 (r • v) = c := by rw [sq2_smul, hr, div_mul_cancel₀ _ h7.ne']
    have h9 : r • v ≠ 0 := smul_ne_zero hr0 hv0
    refine h6 (r • v) (fderiv ℝ sq2 (r • v)) (by rw [map_smul, hv, smul_zero]) ?_ ?_
    · rw [fderiv_sq2, h8]
      positivity
    · by_contra h10
      refine ha2 α hα β hβ ⟨(ch α p, ch β q), ⟨⟨(ch α).map_source hp, (ch β).map_source hq⟩, ?_⟩, t,
        r • v, h9, ?_, ?_, h8, ?_⟩
      · dsimp only
        rw [(ch α).left_inv hp, (ch β).left_inv hq]
        exact hpq
      · rw [← h4]
        simp only [dif]
        rw [(ch α).left_inv hp, (ch β).left_inv hq, ht]
      · rw [← h4, map_smul, hv, smul_zero]
      · rw [← h4]
        exact h10

end SurfaceEmbedding.EulerEven
