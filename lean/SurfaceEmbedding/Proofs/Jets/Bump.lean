-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Jets.Family
public import SurfaceEmbedding.Proofs.Jets.Calc

@[expose] public section

/-!
# Normal bumps

The change `F + r² Θ(σ / r) ζ N` of a map `F` along a normal field `N`, in a chart. The maps and the
metrics converge in `C¹`. The second fundamental form changes by the second derivative of the bump.
-/

namespace SurfaceEmbedding.Jets

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

theorem tendsto_second {τ : Type*} {l : Filter τ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E 2 → W} {x₀ : E 2} (hf : ContDiffAt ℝ ∞ f x₀) :
    Tendsto (fun z : τ × E 2 => fderiv ℝ (fderiv ℝ f) z.2) (l ×ˢ 𝓝 x₀)
      (𝓝 (fderiv ℝ (fderiv ℝ f) x₀)) :=
  (contDiffAt_fderiv' (contDiffAt_fderiv' hf)).continuousAt.tendsto.comp tendsto_snd

open Classical in
/-- A vector function in a chart, added to a map. -/
noncomputable def addChart (F : M → E 4) (ψ : OpenPartialHomeomorph M (E 2)) (H : E 2 → E 4) (p : M) :
    E 4 := F p + if p ∈ ψ.source then H (ψ p) else 0

section Add

variable {F : M → E 4} {ψ : OpenPartialHomeomorph M (E 2)} {H : E 2 → E 4} {K : Set (E 2)}

omit [ChartedSpace (E 2) M] in
theorem addChart_off (h0 : ∀ x ∉ K, H x = 0) {p : M} (hp : p ∉ ψ.symm '' K) :
    addChart F ψ H p = F p := by
  rw [addChart]
  split_ifs with h
  · rw [h0 _ fun hx => hp ⟨ψ p, hx, ψ.left_inv h⟩, add_zero]
  · rw [add_zero]

omit [ChartedSpace (E 2) M] in
theorem addChart_read {x : E 2} (hx : x ∈ ψ.target) :
    (addChart F ψ H ∘ ψ.symm) x = (F ∘ ψ.symm) x + H x := by
  simp [addChart, ψ.map_target hx, ψ.right_inv hx]

theorem smooth_addChart [T2Space M] (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hK : IsCompact K)
    (hKs : K ⊆ ψ.target) (hF : Smooth F) (hH : ∀ x ∈ ψ.target, ContDiffAt ℝ ∞ H x)
    (h0 : ∀ x ∉ K, H x = 0) : Smooth (addChart F ψ H) := by
  intro p
  by_cases hp : p ∈ ψ.source
  · have h1 : addChart F ψ H =ᶠ[𝓝 p] fun q => F q + H (ψ q) := by
      filter_upwards [ψ.open_source.mem_nhds hp] with q hq
      rw [addChart, ite_eq_left hq]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
    exact (hF p).add ((hH _ (ψ.map_source hp)).contMDiffAt.comp p
      (contMDiffAt_of_mem_maximalAtlas hψ hp))
  · have hc : IsClosed (ψ.symm '' K) :=
      (hK.image_of_continuousOn (ψ.continuousOn_symm.mono hKs)).isClosed
    have hp' : p ∉ ψ.symm '' K := by
      rintro ⟨x, hx, rfl⟩
      exact hp (ψ.map_target (hKs hx))
    refine ContMDiffAt.congr_of_eventuallyEq (hF p) ?_
    filter_upwards [hc.isOpen_compl.mem_nhds hp'] with q hq using addChart_off h0 hq

variable [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
theorem addChart_derivs (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hF : Smooth F)
    (hH : ∀ x ∈ ψ.target, ContDiffAt ℝ ∞ H x) {x : E 2} (hx : x ∈ ψ.target) :
    fderiv ℝ (addChart F ψ H ∘ ψ.symm) x = fderiv ℝ (F ∘ ψ.symm) x + fderiv ℝ H x ∧
    fderiv ℝ (fderiv ℝ (addChart F ψ H ∘ ψ.symm)) x =
      fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) x + fderiv ℝ (fderiv ℝ H) x := by
  have hG : ∀ y ∈ ψ.target, ContDiffAt ℝ ∞ (F ∘ ψ.symm) y := fun y hy =>
    (contDiffOn_read hF hψ).contDiffAt (ψ.open_target.mem_nhds hy)
  have h1 : ∀ y ∈ ψ.target, fderiv ℝ (addChart F ψ H ∘ ψ.symm) y =
      fderiv ℝ (F ∘ ψ.symm) y + fderiv ℝ H y := by
    intro y hy
    have h2 : addChart F ψ H ∘ ψ.symm =ᶠ[𝓝 y] fun z => (F ∘ ψ.symm) z + H z := by
      filter_upwards [ψ.open_target.mem_nhds hy] with z hz using addChart_read hz
    rw [h2.fderiv_eq]
    exact fderiv_fun_add ((hG y hy).differentiableAt (by simp)) ((hH y hy).differentiableAt (by simp))
  refine ⟨h1 x hx, ?_⟩
  have h3 : fderiv ℝ (addChart F ψ H ∘ ψ.symm) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (F ∘ ψ.symm) y + fderiv ℝ H y := by
    filter_upwards [ψ.open_target.mem_nhds hx] with y hy using h1 y hy
  rw [h3.fderiv_eq]
  exact fderiv_fun_add (differentiableAt_fderiv (hG x hx)) (differentiableAt_fderiv (hH x hx))

omit [IsManifold (𝓡 2) ∞ M] in
/-- Small changes in a chart form a family of small changes. -/
theorem fam_addChart [T2Space M] {τ : Type*} {l : Filter τ} {H : τ → E 2 → E 4}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hK : IsCompact K) (hKs : K ⊆ ψ.target)
    (hF : Smooth F) (hH : ∀ r, ∀ x ∈ ψ.target, ContDiffAt ℝ ∞ (H r) x) (h0 : ∀ r, ∀ x ∉ K, H r x = 0)
    (t0 : ∀ x₀ ∈ K, Tendsto (fun z : τ × E 2 => H z.1 z.2) (l ×ˢ 𝓝 x₀) (𝓝 0))
    (t1 : ∀ x₀ ∈ K, Tendsto (fun z : τ × E 2 => fderiv ℝ (H z.1) z.2) (l ×ˢ 𝓝 x₀) (𝓝 0))
    (t2 : ∀ x₀ ∈ K, ∀ v w, IsBoundedUnder (· ≤ ·) (l ×ˢ 𝓝 x₀)
      fun z : τ × E 2 => ‖fderiv ℝ (fderiv ℝ (H z.1)) z.2 v w‖)
    (t3 : ∀ x₀ ∈ K, ∀ u v w, Tendsto (fun z : τ × E 2 => inner ℝ (fderiv ℝ (F ∘ ψ.symm) z.2 u)
      (fderiv ℝ (fderiv ℝ (H z.1)) z.2 v w)) (l ×ˢ 𝓝 x₀) (𝓝 0)) :
    Fam l F ψ K fun r => addChart F ψ (H r) := by
  have hG : ∀ y ∈ ψ.target, ContDiffAt ℝ ∞ (F ∘ ψ.symm) y := fun y hy =>
    (contDiffOn_read hF hψ).contDiffAt (ψ.open_target.mem_nhds hy)
  have hz : ∀ x₀ ∉ K, ∀ᶠ z : τ × E 2 in l ×ˢ 𝓝 x₀, H z.1 =ᶠ[𝓝 z.2] fun _ => 0 := by
    intro x₀ hx
    have h1 : ∀ᶠ y in 𝓝 x₀, ∀ r, H r =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(hK.isClosed.isOpen_compl.eventually_mem hx).eventually_nhds] with y hy r
      filter_upwards [hy] with x hx using h0 r x hx
    exact (tendsto_snd.eventually h1).mono fun z hz => hz z.1
  have hz1 : ∀ x₀ ∉ K, ∀ᶠ z : τ × E 2 in l ×ˢ 𝓝 x₀, H z.1 z.2 = 0 ∧ fderiv ℝ (H z.1) z.2 = 0 ∧
      fderiv ℝ (fderiv ℝ (H z.1)) z.2 = 0 := by
    intro x₀ hx
    filter_upwards [hz x₀ hx] with z hz
    refine ⟨hz.eq_of_nhds, by rw [hz.fderiv_eq]; simp, ?_⟩
    rw [hz.fderiv.fderiv_eq]
    simp
  have hev : ∀ x₀ ∈ ψ.target, ∀ᶠ z : τ × E 2 in l ×ˢ 𝓝 x₀, z.2 ∈ ψ.target := fun x₀ hx =>
    Fam.eventually_target l hx
  refine ⟨hψ, hK, hKs, hF, fun r => smooth_addChart hψ hK hKs hF (hH r) (h0 r),
    fun r p hp => addChart_off (h0 r) hp, fun x₀ hx => ?_, fun x₀ hx => ?_, fun x₀ hx v w => ?_,
    fun x₀ hx u v w => ?_⟩
  · have h1 : Tendsto (fun z : τ × E 2 => H z.1 z.2) (l ×ˢ 𝓝 x₀) (𝓝 0) := by
      by_cases hx' : x₀ ∈ K
      · exact t0 x₀ hx'
      · exact tendsto_const_nhds.congr' ((hz1 x₀ hx').mono fun z hz => hz.1.symm)
    have h2 := ((hG x₀ hx).continuousAt.tendsto.comp tendsto_snd).add h1
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hev x₀ hx] with z hz using (addChart_read hz).symm
  · have h1 : Tendsto (fun z : τ × E 2 => fderiv ℝ (H z.1) z.2) (l ×ˢ 𝓝 x₀) (𝓝 0) := by
      by_cases hx' : x₀ ∈ K
      · exact t1 x₀ hx'
      · exact tendsto_const_nhds.congr' ((hz1 x₀ hx').mono fun z hz => hz.2.1.symm)
    have h2 := ((contDiffAt_fderiv (hG x₀ hx)).continuousAt.tendsto.comp tendsto_snd).add h1
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hev x₀ hx] with z hz using (addChart_derivs hψ hF (hH z.1) hz).1.symm
  · have h1 : IsBoundedUnder (· ≤ ·) (l ×ˢ 𝓝 x₀)
        fun z : τ × E 2 => ‖fderiv ℝ (fderiv ℝ (H z.1)) z.2 v w‖ := by
      by_cases hx' : x₀ ∈ K
      · exact t2 x₀ hx' v w
      · refine ⟨0, eventually_map.2 ?_⟩
        filter_upwards [hz1 x₀ hx'] with z hz
        rw [hz.2.2]
        simp
    have h2 : Tendsto (fun z : τ × E 2 => ‖fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) z.2 v w‖) (l ×ˢ 𝓝 x₀)
        (𝓝 ‖fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) x₀ v w‖) :=
      (tendsto_apply (tendsto_apply (tendsto_second (hG x₀ hx)) tendsto_const_nhds)
        tendsto_const_nhds).norm
    have h3 := isBoundedUnder_add h2.isBoundedUnder_le h1 fun z => norm_add_le _ _
    refine h3.mono_le ?_
    filter_upwards [hev x₀ hx] with z hz
    rw [(addChart_derivs hψ hF (hH z.1) hz).2]
    rfl
  · have h1 : Tendsto (fun z : τ × E 2 => inner ℝ (fderiv ℝ (F ∘ ψ.symm) z.2 u)
        (fderiv ℝ (fderiv ℝ (H z.1)) z.2 v w)) (l ×ˢ 𝓝 x₀) (𝓝 0) := by
      by_cases hx' : x₀ ∈ K
      · exact t3 x₀ hx' u v w
      · refine tendsto_const_nhds.congr' ((hz1 x₀ hx').mono fun z hz => ?_)
        simp only [hz.2.2, zero_apply, inner_zero_right]
    have h2 : Tendsto (fun z : τ × E 2 => inner ℝ (fderiv ℝ (F ∘ ψ.symm) z.2 u)
        (fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) z.2 v w)) (l ×ˢ 𝓝 x₀) (𝓝 (inner ℝ
          (fderiv ℝ (F ∘ ψ.symm) x₀ u) (fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) x₀ v w))) :=
      (tendsto_apply ((contDiffAt_fderiv (hG x₀ hx)).continuousAt.tendsto.comp tendsto_snd)
        tendsto_const_nhds).inner (tendsto_apply (tendsto_apply (tendsto_second (hG x₀ hx))
          tendsto_const_nhds) tendsto_const_nhds)
    have h3 := h2.add h1
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hev x₀ hx] with z hz
    rw [(addChart_derivs hψ hF (hH z.1) hz).2, add_apply, add_apply, inner_add_right]

end Add

section Bump

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The vector function `r² Θ(σ / r) ζ N` in a chart. -/
noncomputable def bumpFun (N : M → E 4) (ψ : OpenPartialHomeomorph M (E 2)) (σ : E 2 → V)
    (ζ : E 2 → ℝ) (r : ℝ) (x : E 2) : E 4 := scaled σ ζ r x • N (ψ.symm x)

/-- The data of a normal bump: a normal field that is smooth near the compact support. -/
structure BumpData (F N : M → E 4) (ψ : OpenPartialHomeomorph M (E 2)) (K : Set (E 2)) (σ : E 2 → V)
    (ζ : E 2 → ℝ) : Prop where
  mem : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M
  compact : IsCompact K
  subset : K ⊆ ψ.target
  smooth_base : Smooth F
  smooth_σ : ContDiff ℝ ∞ σ
  smooth_ζ : ContDiff ℝ ∞ ζ
  off : ∀ x ∉ K, ζ x = 0
  smooth_N : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun y => N (ψ.symm y)) y
  normal : ∀ p, ∀ v : TangentSpace (𝓡 2) p, inner ℝ (dmap F p v) (N p) = 0

namespace BumpData

variable {F N : M → E 4} {ψ : OpenPartialHomeomorph M (E 2)} {K : Set (E 2)} {σ : E 2 → V}
  {ζ : E 2 → ℝ}

theorem bumpFun_off (h : BumpData F N ψ K σ ζ) (r : ℝ) {x : E 2} (hx : x ∉ K) :
    bumpFun N ψ σ ζ r x = 0 := by
  rw [bumpFun, scaled_eq_zero' (h.off x hx), zero_smul]

theorem contDiffAt_scaled (h : BumpData F N ψ K σ ζ) (r : ℝ) (x : E 2) :
    ContDiffAt ℝ ∞ (scaled σ ζ r) x := (contDiff_scaled h.smooth_σ h.smooth_ζ r).contDiffAt

theorem contDiffAt_bumpFun (h : BumpData F N ψ K σ ζ) (r : ℝ) (x : E 2) :
    ContDiffAt ℝ ∞ (bumpFun N ψ σ ζ r) x := by
  by_cases hx : x ∈ K
  · exact (h.contDiffAt_scaled r x).smul (h.smooth_N x hx).self_of_nhds
  · refine (contDiffAt_const (c := (0 : E 4))).congr_of_eventuallyEq ?_
    filter_upwards [h.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy using h.bumpFun_off r hy

theorem fderiv_bumpFun (h : BumpData F N ψ K σ ζ) (r : ℝ) {x : E 2}
    (hx : ContDiffAt ℝ ∞ (fun y => N (ψ.symm y)) x) : fderiv ℝ (bumpFun N ψ σ ζ r) x =
      scaled σ ζ r x • fderiv ℝ (fun y => N (ψ.symm y)) x +
        (fderiv ℝ (scaled σ ζ r) x).smulRight (N (ψ.symm x)) :=
  fderiv_fun_smul ((h.contDiffAt_scaled r x).differentiableAt (by simp))
    (hx.differentiableAt (by simp))

theorem second_bumpFun (h : BumpData F N ψ K σ ζ) (r : ℝ) {x : E 2}
    (hx : ContDiffAt ℝ ∞ (fun y => N (ψ.symm y)) x) (v w : E 2) :
    fderiv ℝ (fderiv ℝ (bumpFun N ψ σ ζ r)) x v w =
      scaled σ ζ r x • fderiv ℝ (fderiv ℝ fun y => N (ψ.symm y)) x v w +
        fderiv ℝ (scaled σ ζ r) x v • fderiv ℝ (fun y => N (ψ.symm y)) x w +
        fderiv ℝ (scaled σ ζ r) x w • fderiv ℝ (fun y => N (ψ.symm y)) x v +
        fderiv ℝ (fderiv ℝ (scaled σ ζ r)) x v w • N (ψ.symm x) :=
  second_smul (h.contDiffAt_scaled r x) hx v w

/-- The part of the second derivative without second derivatives of the bump is small. -/
theorem tendsto_rest (h : BumpData F N ψ K σ ζ) {x₀ : E 2} (hx : x₀ ∈ K) {v w : ℝ × E 2 → E 2}
    {v₀ w₀ : E 2} (hv : Tendsto v (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 v₀))
    (hw : Tendsto w (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 w₀)) :
    Tendsto (fun z : ℝ × E 2 => fderiv ℝ (fderiv ℝ (bumpFun N ψ σ ζ z.1)) z.2 (v z) (w z) -
      fderiv ℝ (fderiv ℝ (scaled σ ζ z.1)) z.2 (v z) (w z) • N (ψ.symm z.2))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 0) := by
  obtain ⟨s0, s1, -⟩ := scaled_small h.smooth_σ h.smooth_ζ x₀
  have hN := (h.smooth_N x₀ hx).self_of_nhds
  have n1 : Tendsto (fun z : ℝ × E 2 => fderiv ℝ (fun y => N (ψ.symm y)) z.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 (fderiv ℝ (fun y => N (ψ.symm y)) x₀)) :=
    (contDiffAt_fderiv hN).continuousAt.tendsto.comp tendsto_snd
  have n2 : Tendsto (fun z : ℝ × E 2 => fderiv ℝ (fderiv ℝ fun y => N (ψ.symm y)) z.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 (fderiv ℝ (fderiv ℝ fun y => N (ψ.symm y)) x₀)) :=
    tendsto_second hN
  have h1 := ((s0.smul (tendsto_apply (tendsto_apply n2 hv) hw)).add
    ((tendsto_apply s1 hv).smul (tendsto_apply n1 hw))).add
    ((tendsto_apply s1 hw).smul (tendsto_apply n1 hv))
  simp only [zero_apply, zero_smul, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_snd.eventually (h.smooth_N x₀ hx)] with z hz
  rw [h.second_bumpFun z.1 hz, add_sub_cancel_right]

omit [FiniteDimensional ℝ V] in
theorem tendsto_N (h : BumpData F N ψ K σ ζ) {x₀ : E 2} (hx : x₀ ∈ K) :
    Tendsto (fun z : ℝ × E 2 => N (ψ.symm z.2)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 (N (ψ.symm x₀))) :=
  (h.smooth_N x₀ hx).self_of_nhds.continuousAt.tendsto.comp tendsto_snd

omit [FiniteDimensional ℝ V] in
theorem inner_read (h : BumpData F N ψ K σ ζ) {x : E 2} (hx : x ∈ ψ.target) (v : E 2) :
    inner ℝ (fderiv ℝ (F ∘ ψ.symm) x v) (N (ψ.symm x)) = 0 := by
  rw [fderiv_read h.smooth_base h.mem hx]
  exact h.normal _ _

variable [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
omit [IsManifold (𝓡 2) ∞ M] in
/-- A normal bump is a family of small changes. -/
theorem fam [T2Space M] (h : BumpData F N ψ K σ ζ) :
    Fam (𝓝[>] (0 : ℝ)) F ψ K fun r => addChart F ψ (bumpFun N ψ σ ζ r) := by
  have hs := scaled_small h.smooth_σ h.smooth_ζ
  refine fam_addChart h.mem h.compact h.subset h.smooth_base (fun r x _ => h.contDiffAt_bumpFun r x)
    (fun r x hx => h.bumpFun_off r hx) (fun x₀ hx => ?_) (fun x₀ hx => ?_) (fun x₀ hx v w => ?_)
    fun x₀ hx u v w => ?_
  · have h1 := (hs x₀).1.smul (h.tendsto_N hx)
    rwa [zero_smul] at h1
  · refine tendsto_clm_of_basis fun i => ?_
    have n1 : Tendsto (fun z : ℝ × E 2 => fderiv ℝ (fun y => N (ψ.symm y)) z.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 (fderiv ℝ (fun y => N (ψ.symm y)) x₀)) :=
      (contDiffAt_fderiv (h.smooth_N x₀ hx).self_of_nhds).continuousAt.tendsto.comp tendsto_snd
    have h1 := ((hs x₀).1.smul (tendsto_apply n1 (tendsto_const_nhds (x := e i)))).add
      ((tendsto_apply (hs x₀).2.1 (tendsto_const_nhds (x := e i))).smul (h.tendsto_N hx))
    simp only [zero_apply, zero_smul, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [tendsto_snd.eventually (h.smooth_N x₀ hx)] with z hz
    rw [h.fderiv_bumpFun z.1 hz]
    rfl
  · have h1 := (h.tendsto_rest hx (tendsto_const_nhds (x := v))
      (tendsto_const_nhds (x := w))).norm.isBoundedUnder_le
    have h2 : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) fun z : ℝ × E 2 =>
        ‖fderiv ℝ (fderiv ℝ (scaled σ ζ z.1)) z.2 v w • N (ψ.symm z.2)‖ := by
      obtain ⟨a, ha⟩ := (hs x₀).2.2 v w
      obtain ⟨b, hb⟩ := (h.tendsto_N hx).norm.isBoundedUnder_le
      rw [eventually_map] at ha hb
      refine ⟨a * b, eventually_map.2 ?_⟩
      filter_upwards [ha, hb] with z h1 h2
      rw [norm_smul]
      exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    refine isBoundedUnder_add h1 h2 fun z => ?_
    exact norm_le_norm_sub_add _ _
  · have hxt := h.subset hx
    have hc : Tendsto (fun z : ℝ × E 2 => fderiv ℝ (F ∘ ψ.symm) z.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀)
        (𝓝 (fderiv ℝ (F ∘ ψ.symm) x₀)) := (contDiffAt_fderiv ((contDiffOn_read h.smooth_base
      h.mem).contDiffAt (ψ.open_target.mem_nhds hxt))).continuousAt.tendsto.comp tendsto_snd
    have h1 := (tendsto_apply hc (tendsto_const_nhds (x := u))).inner (𝕜 := ℝ)
      (h.tendsto_rest hx (tendsto_const_nhds (x := v)) (tendsto_const_nhds (x := w)))
    rw [inner_zero_right] at h1
    refine h1.congr' ?_
    filter_upwards [Fam.eventually_target (𝓝[>] (0 : ℝ)) hxt] with z hz
    rw [inner_sub_right, real_inner_smul_right, h.inner_read hz, mul_zero, sub_zero]

omit [IsManifold (𝓡 2) ∞ M] in
/-- The second fundamental form of the changed map, minus the second derivative of the bump, tends to
the old second fundamental form. -/
theorem tendsto_sform [T2Space M] (h : BumpData F N ψ K σ ζ) {x₀ : E 2} (hx : x₀ ∈ K)
    (hinj : Function.Injective (fderiv ℝ (F ∘ ψ.symm) x₀)) {y : E 2 → E 2} (hy : ContinuousAt y x₀) :
    Tendsto (fun z : ℝ × E 2 =>
      sform (addChart F ψ (bumpFun N ψ σ ζ z.1) ∘ ψ.symm) z.2 (y z.2) (y z.2) -
        fderiv ℝ (fderiv ℝ (scaled σ ζ z.1)) z.2 (y z.2) (y z.2) • N (ψ.symm z.2))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 (sform (F ∘ ψ.symm) x₀ (y x₀) (y x₀))) := by
  have hxt := h.subset hx
  have hG := (contDiffOn_read h.smooth_base h.mem).contDiffAt (ψ.open_target.mem_nhds hxt)
  have hyt : Tendsto (fun z : ℝ × E 2 => y z.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 (y x₀)) :=
    hy.tendsto.comp tendsto_snd
  have hD := h.fam.tendsto_one x₀ hxt
  have hD2 : Tendsto (fun z : ℝ × E 2 => fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) z.2 (y z.2) (y z.2))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 (fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) x₀ (y x₀) (y x₀))) :=
    tendsto_apply (tendsto_apply (tendsto_second hG) hyt) hyt
  have h1 := tendsto_nproj hinj hD (hD2.add (h.tendsto_rest hx hyt hyt))
  rw [add_zero] at h1
  -- the projection of `N` changes little, and the second derivative of the bump is bounded
  have h2 : Tendsto (fun z : ℝ × E 2 => nproj (fderiv ℝ (addChart F ψ (bumpFun N ψ σ ζ z.1) ∘ ψ.symm)
      z.2) (N (ψ.symm z.2)) - N (ψ.symm z.2)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 0) := by
    have h3 := (tendsto_nproj hinj hD (h.tendsto_N hx)).sub (h.tendsto_N hx)
    rwa [nproj_of_normal fun v => h.inner_read hxt v, sub_self] at h3
  have h3 : Tendsto (fun z : ℝ × E 2 => fderiv ℝ (fderiv ℝ (scaled σ ζ z.1)) z.2 (y z.2) (y z.2) •
      (nproj (fderiv ℝ (addChart F ψ (bumpFun N ψ σ ζ z.1) ∘ ψ.symm) z.2) (N (ψ.symm z.2)) -
        N (ψ.symm z.2))) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 0) := by
    refine IsBoundedUnder.smul_tendsto_zero ?_ h2
    obtain ⟨a, ha⟩ := isBoundedUnder_bilin (scaled_small h.smooth_σ h.smooth_ζ x₀).2.2
    obtain ⟨b, hb⟩ := hyt.norm.isBoundedUnder_le
    rw [eventually_map] at ha hb
    refine ⟨a * b * b, eventually_map.2 ?_⟩
    filter_upwards [ha, hb] with z h1 h2
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    have h5 : 0 ≤ a := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ (scaled σ ζ z.1)) z.2)) h1
    exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) h5) h2 (norm_nonneg _)
      (mul_nonneg h5 ((norm_nonneg _).trans h2))
  have h4 := h1.add h3
  rw [add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [Fam.eventually_target (𝓝[>] (0 : ℝ)) hxt] with z hz
  have h5 := (addChart_derivs (H := bumpFun N ψ σ ζ z.1) h.mem h.smooth_base
    (fun x _ => h.contDiffAt_bumpFun z.1 x) hz).2
  set A := fderiv ℝ (addChart F ψ (bumpFun N ψ σ ζ z.1) ∘ ψ.symm) z.2 with hA
  set c := fderiv ℝ (fderiv ℝ (scaled σ ζ z.1)) z.2 (y z.2) (y z.2) with hc
  rw [sform, h5, ← hA, smul_sub, ← nproj_smul, add_apply, add_apply, add_sub, ← nproj_add]
  congr 2
  abel

omit [IsManifold (𝓡 2) ∞ M] in
omit [IsManifold (𝓡 2) ∞ M] in
/-- Where `σ = 0` the second fundamental form changes by `⟨dσ, dσ⟩ ζ N`. -/
theorem sform_at_zero (h : BumpData F N ψ K σ ζ) {x : E 2} (hx : x ∈ K) (h0 : σ x = 0) {r : ℝ}
    (hr : 0 < r) (v w : E 2) :
    sform (addChart F ψ (bumpFun N ψ σ ζ r) ∘ ψ.symm) x v w = sform (F ∘ ψ.symm) x v w +
      (inner ℝ (fderiv ℝ σ x v) (fderiv ℝ σ x w) * ζ x) • N (ψ.symm x) := by
  have hxt := h.subset hx
  obtain ⟨s0, s1, s2⟩ := scaled_at_zero h.smooth_σ h.smooth_ζ hr.ne' h0
  have hN := (h.smooth_N x hx).self_of_nhds
  obtain ⟨d1, d2⟩ := addChart_derivs (H := bumpFun N ψ σ ζ r) h.mem h.smooth_base
    (fun x _ => h.contDiffAt_bumpFun r x) hxt
  have d1' : fderiv ℝ (bumpFun N ψ σ ζ r) x = 0 := by
    rw [h.fderiv_bumpFun r hN, s0, s1]
    ext
    simp
  rw [sform, d1, d1', add_zero, d2, add_apply, add_apply, h.second_bumpFun r hN, s0, s1, s2]
  simp only [zero_smul, zero_apply, add_zero, zero_add]
  rw [nproj_add, nproj_smul, nproj_of_normal fun v => h.inner_read hxt v, sform]

end BumpData

end Bump

end SurfaceEmbedding.Jets
