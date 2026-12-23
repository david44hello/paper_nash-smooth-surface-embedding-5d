-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Decomposition
public import SurfaceEmbedding.Proofs.ClosedExtension.Sard
public import SurfaceEmbedding.Proofs.ClosedExtension.Double

@[expose] public section

/-!
# A compact piece of an immersed surface lies in a closed immersed surface
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

namespace ClosedExtension

section Function

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
  [SecondCountableTopology M]

/-- A cutoff with compact support that is `1` near a given compact set. -/
theorem exists_cutoff {K : Set M} (hK : IsCompact K) :
    ∃ (β : M → ℝ) (L : Set M), ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ β ∧ IsCompact L ∧
      K ⊆ interior {p | β p = 1} ∧ (∀ p ∉ L, β p = 0) ∧ ∀ p, β p ≤ 1 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E 2) M
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨β, h1, h2, h3⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (𝓡 2)
    hK.isClosed hKL
  exact ⟨β, L, β.contMDiff, hL, subset_interior_iff_mem_nhdsSet.2 h1, h2, fun p => (h3 p).2⟩

/-- A function with the regular value `0`, constant near `K`, whose set of nonnegative values lies in a
compact set `L` that is chosen before the constant. -/
theorem exists_level_function {K : Set M} (hK : IsCompact K) :
    ∃ L : Set M, IsCompact L ∧ ∀ δ : ℝ, 0 < δ → ∃ ρ : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ ∧
      K ⊆ interior {p | ρ p = δ ^ 2} ∧ (∀ p, 0 ≤ ρ p → p ∈ L) ∧ (∀ p, ρ p ≤ δ ^ 2) ∧
      ∀ p, ρ p = 0 → ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, p ∈ φ.source →
        fderiv ℝ (fun x => ρ (φ.symm x)) (φ p) ≠ 0 := by
  obtain ⟨β, L, hβ, hL, h1, h2, h3⟩ := exists_cutoff hK
  refine ⟨L, hL, fun δ hδ => ?_⟩
  obtain ⟨b, hb, hreg⟩ := exists_regular_value hβ (zero_lt_one (α := ℝ))
  have hb1 : 0 < 1 - b := sub_pos.2 hb.2
  set κ : ℝ := δ ^ 2 / (1 - b) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ * (1 - b) = δ ^ 2 := div_mul_cancel₀ _ hb1.ne'
  refine ⟨fun p => κ * (β p - b), contMDiff_const.mul (hβ.sub contMDiff_const), ?_, ?_, ?_, ?_⟩
  · refine h1.trans (interior_mono fun p hp => ?_)
    have hp' : β p = 1 := hp
    change κ * (β p - b) = δ ^ 2
    rw [hp', hκ1]
  · intro p hp
    by_contra hpL
    have hp' : 0 ≤ κ * (β p - b) := hp
    rw [h2 p hpL] at hp'
    nlinarith [hb.1]
  · intro p
    change κ * (β p - b) ≤ δ ^ 2
    rw [← hκ1]
    have := h3 p
    gcongr
  · intro p hp φ hφ hpφ h0
    have h4 : β p = b := sub_eq_zero.1 ((mul_eq_zero.1 hp).resolve_left hκ0.ne')
    refine hreg p h4 φ hφ hpφ ?_
    have h5 : DifferentiableAt ℝ (fun x => β (φ.symm x)) (φ p) :=
      ((contDiffOn_read_real hβ hφ).contDiffAt
        (φ.open_target.mem_nhds (φ.map_source hpφ))).differentiableAt (by simp)
    have h6 := ((h5.hasFDerivAt.sub_const b).const_mul κ).fderiv
    rw [h0] at h6
    exact (smul_eq_zero.1 h6.symm).resolve_left hκ0.ne'

end Function

section Topology

variable {M : Type*} [TopologicalSpace M] {ρ : M → ℝ} {δ : ℝ}

/-- The double is compact. -/
theorem compactSpace_dbl (hρ : Continuous ρ) {L : Set M} (hL : IsCompact L)
    (h1 : ∀ p, 0 ≤ ρ p → p ∈ L) (h2 : ∀ p, ρ p ≤ δ ^ 2) (hδ : 0 < δ) : CompactSpace (Dbl ρ) := by
  refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset
    (hL.prod (isCompact_Icc (a := -δ) (b := δ))) ?_ fun z hz => ?_)
  · exact isClosed_eq (continuous_snd.pow 2) (hρ.comp continuous_fst)
  · have hz' : z.2 ^ 2 = ρ z.1 := hz
    exact ⟨h1 _ (hz' ▸ sq_nonneg _), abs_le.1 (abs_le_of_sq_le_sq (hz' ▸ h2 _) hδ.le)⟩

/-- The upper sheet over the set where `ρ` is constant. -/
theorem exists_sheet (hδ : 0 < δ) (g : M → Dbl ρ) :
    ∃ j : OpenPartialHomeomorph M (Dbl ρ), j.source = interior {p | ρ p = δ ^ 2} ∧
      (∀ p ∈ j.source, (j p).1 = (p, δ)) ∧
      ∀ s ∈ j.target, j.symm s = s.1.1 ∧ s.1.2 = δ := by
  classical
  let f : M → Dbl ρ := fun p => if h : δ ^ 2 = ρ p then ⟨(p, δ), h⟩ else g p
  have hU : ∀ p ∈ interior {p | ρ p = δ ^ 2}, ρ p = δ ^ 2 := fun p hp => by
    have h : p ∈ {p | ρ p = δ ^ 2} := interior_subset hp
    exact h
  have hf : ∀ p ∈ interior {p | ρ p = δ ^ 2}, (f p).1 = (p, δ) := fun p hp => by
    simp only [f, (hU p hp).symm, dite_true]
  have ht : ∀ s : Dbl ρ, s.1.1 ∈ interior {p | ρ p = δ ^ 2} → 0 < s.1.2 → s.1.2 = δ :=
    fun s hs h0 => (sq_eq_sq₀ h0.le hδ.le).1 (s.2.trans (hU _ hs))
  have hc1 : Continuous fun s : Dbl ρ => s.1.1 := continuous_fst.comp continuous_subtype_val
  have hc2 : Continuous fun s : Dbl ρ => s.1.2 := continuous_snd.comp continuous_subtype_val
  refine ⟨{
    toFun := f
    invFun := fun s => s.1.1
    source := interior {p | ρ p = δ ^ 2}
    target := {s | s.1.1 ∈ interior {p | ρ p = δ ^ 2} ∧ 0 < s.1.2}
    map_source' := fun p hp => ?_
    map_target' := fun s hs => hs.1
    left_inv' := fun p hp => ?_
    right_inv' := fun s hs => ?_
    open_source := isOpen_interior
    open_target := (isOpen_interior.preimage hc1).inter (isOpen_lt continuous_const hc2)
    continuousOn_toFun := ?_
    continuousOn_invFun := hc1.continuousOn }, rfl, hf, fun s hs => ⟨rfl, ht s hs.1 hs.2⟩⟩
  · change (f p).1.1 ∈ _ ∧ 0 < (f p).1.2
    rw [hf p hp]
    exact ⟨hp, hδ⟩
  · rw [hf p hp]
  · apply Subtype.ext
    rw [hf _ hs.1]
    exact Prod.ext rfl (ht s hs.1 hs.2).symm
  · refine (IsEmbedding.subtypeVal (p := fun z : M × ℝ => z.2 ^ 2 = ρ z.1)).continuousOn_iff.2 ?_
    exact (continuous_id.prodMk continuous_const).continuousOn.congr hf

end Topology

section Structure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {F n : M → E 4} {ρ : M → ℝ} {δ : ℝ}

theorem DblData.exists_goodChart (h : DblData F n ρ δ) (s : Dbl ρ) :
    ∃ e, s ∈ e.source ∧ GoodChart (dblMap F n ρ δ) e := by
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) (n := ∞) s.1.1
  obtain ⟨e, c, hs, hc⟩ := h.exists_chart hφ s (mem_chart_source _ _)
  exact ⟨e, hs, h.goodChart hφ hc⟩

/-- The normal field of the double is a smooth unit normal field. -/
theorem DblData.isUnitNormalOn (h : DblData F n ρ δ) :
    letI := immersedCharts (dblMap F n ρ δ) h.exists_goodChart
    IsUnitNormalOn (dblMap F n ρ δ) (dblNormal F n ρ δ) univ := by
  let := immersedCharts (dblMap F n ρ δ) h.exists_goodChart
  have := isManifold_immersed h.exists_goodChart
  have himm := imm_immersed h.exists_goodChart
  have key : ∀ s : Dbl ρ, ∃ e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Dbl ρ), s ∈ e.source ∧
      ContDiffAt ℝ ∞ (dblGrad F n ρ δ ∘ e.symm) (e s) ∧ dblGrad F n ρ δ s ≠ 0 ∧
      ∀ w, inner ℝ (fderiv ℝ (dblMap F n ρ δ ∘ e.symm) (e s) w) (dblGrad F n ρ δ s) = 0 := by
    intro s
    have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) (n := ∞) s.1.1
    obtain ⟨e, c, hs, hc⟩ := h.exists_chart hφ s (mem_chart_source _ _)
    have hy := e.map_source hs
    have h1 := h.grad_ne_zero hφ hc hy
    have h2 := h.inner_grad hφ hc hy
    rw [e.left_inv hs] at h1 h2
    exact ⟨e, (h.goodChart hφ hc).mem_maximalAtlas _, hs, h.contDiffAt_grad hφ hc hy, h1, h2⟩
  refine ⟨⟨fun s _ => ContMDiffAt.contMDiffWithinAt ?_, fun s _ v => ?_⟩, fun s _ => ?_⟩
  · obtain ⟨e, he, hs, h1, h2, -⟩ := key s
    have h3 : (dblGrad F n ρ δ ∘ e.symm) (e s) ≠ 0 := by
      rwa [Function.comp_apply, e.left_inv hs]
    have h4 : ContDiffAt ℝ ∞ (dblNormal F n ρ δ ∘ e.symm) (e s) :=
      ((h1.norm ℝ h3).inv (norm_ne_zero_iff.2 h3)).smul h1
    refine (h4.contMDiffAt.comp s (contMDiffAt_of_mem_maximalAtlas he hs)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hs] with q hq
    simp only [Function.comp_apply, e.left_inv hq]
  · obtain ⟨e, he, hs, -, -, h3⟩ := key s
    rw [dmap_eq_fderiv_read himm.1 he hs, dblNormal, real_inner_smul_right]
    exact mul_eq_zero_of_right _ (h3 _)
  · obtain ⟨e, he, hs, -, h2, -⟩ := key s
    exact norm_smul_inv_norm (𝕜 := ℝ) h2

omit [IsManifold (𝓡 2) ∞ M] in
/-- Where `ρ` is constant and `t = δ`, the normal field is `n`. -/
theorem DblData.normal_eq (h : DblData F n ρ δ) (hδ : 0 < δ) {s : Dbl ρ}
    (hs : s.1.1 ∈ interior {p | ρ p = δ ^ 2}) (ht : s.1.2 = δ) : dblNormal F n ρ δ s = n s.1.1 := by
  have h1 : dreal ρ s.1.1 = 0 := by
    have h2 : ρ =ᶠ[𝓝 s.1.1] fun _ => δ ^ 2 := mem_interior_iff_mem_nhds.1 hs
    exact ((hasMFDerivAt_const (δ ^ 2) s.1.1).congr_of_eventuallyEq h2).mfderiv
  have h2 : dblGrad F n ρ δ s = (2 * δ) • n s.1.1 := by
    rw [dblGrad, h1, gradVec_zero, sub_zero, ht]
  have h3 : 0 < 2 * δ := by positivity
  rw [dblNormal, h2, norm_smul, h.norm_n, mul_one, Real.norm_of_nonneg h3.le, inv_smul_smul₀ h3.ne']

end Structure

/-- The statement for a compact set that is not empty, or for an empty surface. -/
theorem exists_extension_aux {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] {F n : M → E 4} (hF : Imm F)
    (hn : IsUnitNormalOn F n univ) {K : Set M} (hK : IsCompact K) (hKne : Nonempty M → K.Nonempty) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (_ : ChartedSpace (E 2) S) (_ : IsManifold (𝓡 2) ∞ S)
      (_ : T2Space S) (_ : SecondCountableTopology S) (_ : CompactSpace S)
      (j : OpenPartialHomeomorph M S) (Φ ν : S → E 4),
      K ⊆ j.source ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ j j.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ j.symm j.target ∧ Imm Φ ∧ IsUnitNormalOn Φ ν univ ∧
      ∀ p ∈ j.source, Φ (j p) = F p ∧ ν (j p) = n p := by
  have hns : Smooth n := contMDiffOn_univ.1 hn.1.1
  obtain ⟨L, hL, hfun⟩ := exists_level_function hK
  obtain ⟨r, hr, hinj⟩ := exists_tilt_injective hF hns hL
  have hδ : 0 < r / 2 := by positivity
  obtain ⟨ρ, h1, h2, h3, h4, h5⟩ := hfun (r / 2) hδ
  set δ := r / 2 with hδr
  have hD : DblData F n ρ δ := by
    refine ⟨hF.1, hns, fun p => hn.2 p trivial, fun p => hn.1.2 p trivial, h1, h5, fun s => ?_⟩
    have h6 : 0 ≤ ρ s.1.1 := s.2 ▸ sq_nonneg _
    refine hinj _ ?_ _ (h3 _ h6)
    have h7 : |s.1.2| ≤ δ := abs_le_of_sq_le_sq' (s.2 ▸ h4 _) hδ.le |> abs_le.2
    rw [abs_le] at h7 ⊢
    constructor <;> linarith [h7.1, h7.2]
  obtain ⟨g⟩ : Nonempty (M → Dbl ρ) := by
    rcases isEmpty_or_nonempty M with hM | hM
    · exact ⟨fun p => (hM.false p).elim⟩
    · obtain ⟨p, hp⟩ := hKne hM
      have h6 : p ∈ {p | ρ p = δ ^ 2} := interior_subset (h2 hp)
      exact ⟨fun _ => ⟨(p, δ), h6.symm⟩⟩
  obtain ⟨j, hj1, hj2, hj3⟩ := exists_sheet (ρ := ρ) hδ g
  let := immersedCharts (dblMap F n ρ δ) hD.exists_goodChart
  have hman := isManifold_immersed hD.exists_goodChart
  have himm := imm_immersed hD.exists_goodChart
  have hcomp : CompactSpace (Dbl ρ) := compactSpace_dbl h1.continuous hL h3 h4 hδ
  have hΦ : ∀ p ∈ j.source, dblMap F n ρ δ (j p) = F p := fun p hp => by
    rw [dblMap, hj2 p hp, sub_self, zero_smul, add_zero]
  have hsec : SecondCountableTopology (Dbl ρ) :=
    (IsEmbedding.subtypeVal (p := fun z : M × ℝ => z.2 ^ 2 = ρ z.1)).secondCountableTopology
  refine ⟨Dbl ρ, inferInstance, inferInstance, hman, inferInstance, hsec, hcomp, j,
    dblMap F n ρ δ, dblNormal F n ρ δ, hj1 ▸ h2, ?_, ?_, himm, hD.isUnitNormalOn,
    fun p hp => ⟨hΦ p hp, ?_⟩⟩
  · refine fun p hp => (contMDiffAt_of_comp himm (j.continuousAt hp) ?_).contMDiffWithinAt
    refine (hF.1 p).congr_of_eventuallyEq ?_
    filter_upwards [j.open_source.mem_nhds hp] with q hq using hΦ q hq
  · refine fun s hs => (contMDiffAt_of_comp hF (j.continuousAt_symm hs) ?_).contMDiffWithinAt
    refine (himm.1 s).congr_of_eventuallyEq ?_
    filter_upwards [j.open_target.mem_nhds hs] with q hq
    rw [Function.comp_apply, dblMap, (hj3 q hq).1, (hj3 q hq).2, sub_self, zero_smul, add_zero]
  · have h6 : (j p).1.1 = p := by rw [hj2 p hp]
    have h7 := hD.normal_eq hδ (s := j p) (by rw [h6, ← hj1]; exact hp) (by rw [hj2 p hp])
    rw [h7, h6]

end ClosedExtension

/-- Let `F` be an immersion with a unit normal field `n`, and let `K` be compact. There are a closed
surface `S`, a diffeomorphism `j` of an open set around `K` onto an open set of `S`, and an immersion of
`S` with a unit normal field that agree with `F` and `n` there. One takes the double
`{(p, t) : t² = ρ(p)}` of a compact piece `{ρ ≥ 0}` and the map `F + λ n` with a small function `λ`. -/
theorem exists_closed_extension {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] {F n : M → E 4} (hF : Imm F)
    (hn : IsUnitNormalOn F n univ) {K : Set M} (hK : IsCompact K) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (_ : ChartedSpace (E 2) S) (_ : IsManifold (𝓡 2) ∞ S)
      (_ : T2Space S) (_ : SecondCountableTopology S) (_ : CompactSpace S)
      (j : OpenPartialHomeomorph M S) (Φ ν : S → E 4),
      K ⊆ j.source ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ j j.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ j.symm j.target ∧ Imm Φ ∧ IsUnitNormalOn Φ ν univ ∧
      ∀ p ∈ j.source, Φ (j p) = F p ∧ ν (j p) = n p := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨p⟩⟩
  · exact ClosedExtension.exists_extension_aux hF hn hK fun h => (not_nonempty_iff.2 hM h).elim
  · obtain ⟨S, i1, i2, i3, i4, i5, i6, j, Φ, ν, h1, h2⟩ :=
      ClosedExtension.exists_extension_aux hF hn (hK.insert p) fun _ => insert_nonempty p K
    exact ⟨S, i1, i2, i3, i4, i5, i6, j, Φ, ν, (subset_insert p K).trans h1, h2⟩

end SurfaceEmbedding
