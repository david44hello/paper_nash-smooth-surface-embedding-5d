-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.MeanCurvature

@[expose] public section

/-!
# Coordinates in which a function is the first coordinate

Near a point where the derivative of a smooth function `H` is not zero, `H` is the first coordinate of
a smooth coordinate system. The set `{H = 0}` then has the other coordinates as a chart.
-/

namespace SurfaceEmbedding.ClosedExtension

open Set Topology Manifold Filter Module
open scoped Manifold ContDiff

section Inverse

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The inverse function theorem, with an inverse that is smooth on the whole target. -/
theorem exists_smooth_inverse {g : V → W} {O : Set V} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O)
    {z₀ : V} (hz : z₀ ∈ O) (L : V ≃L[ℝ] W) (hL : (L : V →L[ℝ] W) = fderiv ℝ g z₀) :
    ∃ G : OpenPartialHomeomorph V W, z₀ ∈ G.source ∧ G.source ⊆ O ∧ (∀ z, G z = g z) ∧
      ContDiffOn ℝ ∞ G.symm G.target := by
  have hc : ∀ z ∈ O, ContDiffAt ℝ ∞ g z := fun z hz => hg.contDiffAt (hO.mem_nhds hz)
  have hd : ∀ z ∈ O, HasFDerivAt g (fderiv ℝ g z) z := fun z hz =>
    ((hc z hz).differentiableAt (by simp)).hasFDerivAt
  have hO' : IsOpen (O ∩ fderiv ℝ g ⁻¹' range ((↑) : (V ≃L[ℝ] W) → V →L[ℝ] W)) :=
    (hg.continuousOn_fderiv_of_isOpen hO (by simp)).isOpen_inter_preimage hO
      ContinuousLinearEquiv.isOpen
  have h0 : HasFDerivAt g (L : V →L[ℝ] W) z₀ := hL ▸ hd z₀ hz
  set G₀ := (hc z₀ hz).toOpenPartialHomeomorph g h0 (by simp) with hG₀
  refine ⟨G₀.restrOpen _ hO', ⟨?_, hz, L, hL⟩, fun z hz' => hz'.2.1, fun z => rfl, ?_⟩
  · exact (hc z₀ hz).mem_toOpenPartialHomeomorph_source h0 (by simp)
  · intro w hw
    have h1 := (G₀.restrOpen _ hO').map_target hw
    obtain ⟨L', hL'⟩ := h1.2.2
    refine ((G₀.restrOpen _ hO').contDiffAt_symm hw (f₀' := L') ?_ (hc _ h1.2.1)).contDiffWithinAt
    rw [hL']
    exact hd _ h1.2.1

end Inverse

section Level

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A nonzero linear form is the first coordinate of a linear coordinate system. -/
theorem exists_equiv_fst {m : ℕ} (hV : finrank ℝ V = m + 1) {l : V →L[ℝ] ℝ} (hl : l ≠ 0) :
    ∃ L : V ≃L[ℝ] ℝ × E m, ∀ v, (L v).1 = l v := by
  obtain ⟨u, hu⟩ : ∃ u, l u = 1 := by
    obtain ⟨w, hw⟩ : ∃ w, l w ≠ 0 := by
      by_contra! h
      exact hl (ContinuousLinearMap.ext h)
    exact ⟨(l w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩
  have hsurj : Function.Surjective l.toLinearMap := fun r => ⟨r • u, by simp [hu]⟩
  have hk : finrank ℝ (LinearMap.ker l.toLinearMap) = finrank ℝ (E m) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker l.toLinearMap
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_self, hV] at h1
    rw [finrank_euclideanSpace, Fintype.card_fin]
    omega
  let κ := LinearEquiv.ofFinrankEq (LinearMap.ker l.toLinearMap) (E m) hk
  let π : V →ₗ[ℝ] LinearMap.ker l.toLinearMap :=
    LinearMap.codRestrict _ (LinearMap.id - l.toLinearMap.smulRight u) fun v => by simp [hu]
  let T : V →ₗ[ℝ] ℝ × E m := l.toLinearMap.prod (κ.toLinearMap.comp π)
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : l v = 0 := congrArg Prod.fst hv
    have h2 : κ (π v) = 0 := congrArg Prod.snd hv
    have h3 : v - l v • u = 0 := congrArg Subtype.val (κ.map_eq_zero_iff.1 h2)
    simpa [h1] using h3
  have hdim : finrank ℝ V = finrank ℝ (ℝ × E m) := by
    rw [hV, finrank_prod, finrank_self, finrank_euclideanSpace, Fintype.card_fin, add_comm]
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq T hT hdim).toContinuousLinearEquiv, fun v => rfl⟩

/-- Near a point with nonzero derivative a smooth function is the first of smooth coordinates. -/
theorem exists_level_coords {m : ℕ} (hV : finrank ℝ V = m + 1) {H : V → ℝ} {O : Set V}
    (hO : IsOpen O) (hH : ContDiffOn ℝ ∞ H O) {z₀ : V} (hz : z₀ ∈ O) (hd : fderiv ℝ H z₀ ≠ 0) :
    ∃ G : OpenPartialHomeomorph V (ℝ × E m), z₀ ∈ G.source ∧ G.source ⊆ O ∧
      (∀ z, (G z).1 = H z) ∧ ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target := by
  obtain ⟨L, hL⟩ := exists_equiv_fst hV hd
  let P : V →L[ℝ] E m := (ContinuousLinearMap.snd ℝ ℝ (E m)).comp (L : V →L[ℝ] ℝ × E m)
  have hg : ContDiffOn ℝ ∞ (fun z => (H z, P z)) O := hH.prodMk P.contDiff.contDiffOn
  have h1 : HasFDerivAt H (fderiv ℝ H z₀) z₀ :=
    ((hH.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hLg : (L : V →L[ℝ] ℝ × E m) = fderiv ℝ (fun z => (H z, P z)) z₀ := by
    rw [(h1.prodMk P.hasFDerivAt).fderiv]
    ext v : 1
    exact Prod.ext (hL v) rfl
  obtain ⟨G, h2, h3, h4, h5⟩ := exists_smooth_inverse hO hg hz L hLg
  exact ⟨G, h2, h3, fun z => by rw [h4], (hg.mono h3).congr fun z _ => h4 z, h5⟩

end Level

section Chart

variable {W Y : Type*} [TopologicalSpace W] [TopologicalSpace Y] {P : W → Prop}

/-- If a set is given by the vanishing of the first coordinate, the other coordinates are a chart. -/
theorem exists_level_chart (A : OpenPartialHomeomorph W (ℝ × Y))
    (hA : ∀ w ∈ A.source, (P w ↔ (A w).1 = 0)) (s₀ : {w // P w}) :
    ∃ e : OpenPartialHomeomorph {w // P w} Y, e.source = {s : {w // P w} | (s : W) ∈ A.source} ∧
      e.target = {y | ((0 : ℝ), y) ∈ A.target} ∧
      ∀ y ∈ e.target, ((e.symm y : {w // P w}) : W) = A.symm (0, y) := by
  classical
  have hP : ∀ y : Y, ((0 : ℝ), y) ∈ A.target → P (A.symm (0, y)) := fun y hy =>
    (hA _ (A.map_target hy)).2 (by rw [A.right_inv hy])
  let inv : Y → {w // P w} := fun y =>
    if hy : ((0 : ℝ), y) ∈ A.target then ⟨A.symm (0, y), hP y hy⟩ else s₀
  have hinv : ∀ y, ((0 : ℝ), y) ∈ A.target → ((inv y : {w // P w}) : W) = A.symm (0, y) :=
    fun y hy => by simp only [inv, dite_true, hy]
  have hzero : ∀ s : {w // P w}, (s : W) ∈ A.source → ((0 : ℝ), (A s).2) = A s := fun s hs =>
    Prod.ext ((hA s hs).1 s.2).symm rfl
  have hcont : Continuous fun y : Y => ((0 : ℝ), y) := by fun_prop
  refine ⟨{
    toFun := fun s => (A s).2
    invFun := inv
    source := {s : {w // P w} | (s : W) ∈ A.source}
    target := {y | ((0 : ℝ), y) ∈ A.target}
    map_source' := fun s hs => ?_
    map_target' := fun y hy => ?_
    left_inv' := fun s hs => ?_
    right_inv' := fun y hy => ?_
    open_source := A.open_source.preimage continuous_subtype_val
    open_target := A.open_target.preimage hcont
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_ }, rfl, rfl, hinv⟩
  · change ((0 : ℝ), (A s).2) ∈ A.target
    rw [hzero s hs]
    exact A.map_source hs
  · change ((inv y : {w // P w}) : W) ∈ A.source
    rw [hinv y hy]
    exact A.map_target hy
  · have h1 : ((0 : ℝ), (A s).2) ∈ A.target := by
      rw [hzero s hs]
      exact A.map_source hs
    apply Subtype.ext
    rw [hinv _ h1, hzero s hs, A.left_inv hs]
  · rw [hinv y hy, A.right_inv hy]
  · exact continuous_snd.comp_continuousOn
      (A.continuousOn.comp continuous_subtype_val.continuousOn fun s hs => hs)
  · refine (IsEmbedding.subtypeVal (p := P)).continuousOn_iff.2 ?_
    exact (A.continuousOn_symm.comp hcont.continuousOn fun y hy => hy).congr hinv

end Chart

end SurfaceEmbedding.ClosedExtension
