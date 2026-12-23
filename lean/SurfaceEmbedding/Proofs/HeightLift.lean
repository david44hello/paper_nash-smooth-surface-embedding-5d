-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Heights
public import SurfaceEmbedding.Proofs.HeightLift.Extremum
public import SurfaceEmbedding.Proofs.HeightLift.SaddleOneTwo

@[expose] public section

/-!
# Lemma 4.1, the height lift

A proper Morse function that is bounded below and has distinct critical values is the first coordinate
of a proper smooth embedding in `ℝ⁴`. Every level is embedded in `ℝ³`. On the regular levels the map is
isotopic to a union of round circles. The two sides of a critical level are treated with explicit models.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
  [SecondCountableTopology M]

/-- Every level is the union of a singular part and of regular circles. -/
theorem exists_parts {h : M → ℝ} (hm : IsMorse h) (hp : IsProperMap h)
    (hd : DistinctCriticalValues h) (c : ℝ) : ∃ K₀ K₁ : Set M, h ⁻¹' {c} = K₀ ∪ K₁ ∧ Disjoint K₀ K₁ ∧
      IsCompact K₀ ∧ RegCurve h K₁ c ∧ SingPart h c K₀ := by
  have hh := hm.1
  have hK := isCompact_level hp c
  have hreg : ∀ q, dfun h q ≠ 0 → Reg h q := fun q hq h0 =>
    hq ((fderiv_chart_eq hh q).symm.trans h0)
  by_cases hc : ∃ m, h m = c ∧ dfun h m = 0
  · obtain ⟨m, rfl, hm0⟩ := hc
    have hreg' : ∀ q, h q = h m → q ≠ m → Reg h q := fun q hq hqm =>
      hreg q fun h0 => hqm (hd q m h0 hm0 hq)
    rcases definite_or_sadCh hh hm hm0 with ⟨σ, hσ, hpos⟩ | ⟨a, b, ψ, H⟩
    · obtain ⟨hs, hiso⟩ := singPart_definite hm hm0 hσ hpos
      obtain ⟨U, hU, hUo, hmU⟩ := eventually_nhds_iff.mp hiso
      refine ⟨{m}, h ⁻¹' {h m} \ {m}, ?_, disjoint_sdiff_right, isCompact_singleton,
        ⟨?_, fun p hp => hp.1, fun p hp => hreg' p hp.1 hp.2, fun p hp => ?_⟩, hs⟩
      · exact (union_diff_cancel (s := {m}) (t := h ⁻¹' {h m})
          (singleton_subset_iff.mpr (show h m = h m from rfl))).symm
      · have : h ⁻¹' {h m} \ {m} = h ⁻¹' {h m} \ U := by
          ext q
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun h3 => h2 (hU q h3 h1)⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun h3 => h2 (by rw [show q = m from h3]; exact hmU)⟩
        rw [this]
        exact hK.diff hUo
      · filter_upwards [isOpen_compl_singleton.mem_nhds hp.2] with q h1 h2 using ⟨h2, h1⟩
    · obtain ⟨x, y, A, B, σ, β, K₀, K₁, D, h1, h2, h3, hN⟩ := exists_sadData hh hK H hreg'
      refine ⟨K₀, K₁, h1, h2, D.compact, h3, ?_⟩
      rcases hN with hN | hN
      · exact singPart_I hm D hN hreg'
      · exact singPart_II hm D hN hreg'
  · push Not at hc
    refine ⟨∅, h ⁻¹' {c}, by simp, by simp, isCompact_empty, ⟨hK, fun p hp => hp,
      fun p hp => hreg p (hc p hp), fun p _ => Eventually.of_forall fun q hq => hq⟩, singPart_empty h c⟩

/-- The linear map from triples to `ℝ³`. -/
noncomputable def toE3 (v : ℝ × ℝ × ℝ) : E 3 := !₂[v.1, v.2.1, v.2.2]

theorem contDiff_toE3 : ContDiff ℝ ∞ toE3 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ => v.1
    fun_prop
  · change ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ => v.2.1
    fun_prop
  · change ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ => v.2.2
    fun_prop

/-- The map into `ℝ⁴` as a function of the height and the lift. -/
noncomputable def toE4 (v : ℝ × ℝ × ℝ × ℝ) : E 4 :=
  WithLp.toLp 2 (Fin.cons v.1 (toE3 v.2 : Fin 3 → ℝ))

theorem contDiff_toE4 : ContDiff ℝ ∞ toE4 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ × ℝ => v.1
    fun_prop
  · change ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ × ℝ => v.2.1
    fun_prop
  · change ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ × ℝ => v.2.2.1
    fun_prop
  · change ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ × ℝ => v.2.2.2
    fun_prop

/-- The inverse of `toE4`. -/
def ofE4 (w : E 4) : ℝ × ℝ × ℝ × ℝ := (w 0, w 1, w 2, w 3)

theorem contDiff_ofE4 : ContDiff ℝ ∞ ofE4 := by unfold ofE4; fun_prop

theorem ofE4_toE4 (v : ℝ × ℝ × ℝ × ℝ) : ofE4 (toE4 v) = v := rfl

end SurfaceEmbedding.HeightLift

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff
open HeightLift

universe u

/-- **Lemma 4.1.** -/
theorem lemma41 : Paper.Lemma41.{u} := by
  intro M _ _ _ _ _ h hm hp hb hd
  have hh := hm.1
  obtain ⟨X, hX⟩ := exists_lift hh hp hb (exists_parts hm hp hd)
  have hXs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ X := fun p =>
    ((hX (h p)).1 p rfl).1.of_const.self_of_nhds
  have hpair : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ∞ fun p => (h p, X p) := hh.prodMk_space hXs
  set F : M → E 4 := Paper.withHeight h fun p => toE3 (X p) with hF
  have hFe : F = fun p => toE4 (h p, X p) := rfl
  have hFs : ContMDiff (𝓡 2) (𝓡 4) ∞ F := by
    rw [hFe]
    exact contDiff_toE4.contMDiff.comp hpair
  have hinj : Function.Injective F := by
    intro p q hpq
    have h1 : (h p, X p) = (h q, X q) := by
      rw [← ofE4_toE4 (h p, X p), ← ofE4_toE4 (h q, X q)]
      exact congrArg ofE4 hpq
    exact (hX (h q)).2 (congrArg Prod.fst h1) rfl (congrArg Prod.snd h1)
  have hproper : IsProperMap F := by
    refine isProperMap_of_comp_of_t2 hFs.continuous
      (g := fun w : E 4 => w 0) (by fun_prop) ?_
    exact hp
  refine ⟨fun p => toE3 (X p), contDiff_toE3.contMDiff.comp hXs, ⟨⟨hFs, fun p => ?_⟩, ?_⟩, hproper⟩
  · obtain ⟨-, φ, hφ, hpφ, G, hG, hGφ⟩ := (hX (h p)).1 p rfl
    -- the chart is a smooth function of the map
    set Γ : E 4 → E 2 := fun w => G (0, (ofE4 w).1, (ofE4 w).2) with hΓ
    have hΓs : ContDiffAt ℝ ∞ Γ (F p) := by
      have h1 : ContDiffAt ℝ ∞ G (0, h p, X p) := hG.self_of_nhds
      refine ContDiffAt.comp (F p) (g := G) (f := fun w : E 4 => ((0 : ℝ), (ofE4 w).1, (ofE4 w).2)) h1 ?_
      exact contDiffAt_const.prodMk (contDiff_ofE4.contDiffAt.fst.prodMk contDiff_ofE4.contDiffAt.snd)
    have hslice : Tendsto (fun q : M => ((0 : ℝ), q)) (𝓝 p) (𝓝 (0, p)) :=
      (Continuous.prodMk_right (0 : ℝ)).continuousAt
    have hΓF : (Γ ∘ F) =ᶠ[𝓝 p] φ := by
      filter_upwards [hslice.eventually hGφ] with q hq using hq
    have d1 : HasMFDerivAt (𝓡 2) (𝓡 4) F p (mfderiv (𝓡 2) (𝓡 4) F p) :=
      ((hFs p).mdifferentiableAt (by simp)).hasMFDerivAt
    have d2 : HasMFDerivAt (𝓡 4) (𝓡 2) Γ (F p) (mfderiv (𝓡 4) (𝓡 2) Γ (F p)) :=
      (hΓs.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    have d3 := (d2.comp p d1).congr_of_eventuallyEq hΓF.symm
    have hT : φ p ∈ φ.target := φ.map_source hpφ
    have d4 : HasMFDerivAt (𝓡 2) (𝓡 2) φ.symm (φ p) (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p)) :=
      (((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds hT)).mdifferentiableAt (by simp)).hasMFDerivAt
    have d5 := d4.comp p d3
    have d6 : HasMFDerivAt (𝓡 2) (𝓡 2) (φ.symm ∘ φ) p
        (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) p)) := by
      refine (hasMFDerivAt_id p).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_source.mem_nhds hpφ] with q hq using φ.left_inv hq
    have hid := hasMFDerivAt_unique d5 d6
    intro v w hvw
    have h1 := congrArg (fun L => L v) hid
    have h2 := congrArg (fun L => L w) hid
    have hvw' : mfderiv (𝓡 2) (𝓡 4) F p v = mfderiv (𝓡 2) (𝓡 4) F p w := hvw
    refine h1.symm.trans (Eq.trans ?_ h2)
    simp only [ContinuousLinearMap.comp_apply, hvw']
  · exact (IsClosedEmbedding.of_continuous_injective_isClosedMap hFs.continuous hinj
      hproper.isClosedMap).isEmbedding

end SurfaceEmbedding
