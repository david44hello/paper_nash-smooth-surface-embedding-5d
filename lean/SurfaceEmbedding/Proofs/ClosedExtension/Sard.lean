-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.ClosedExtension.Coords
public import SurfaceEmbedding.Proofs.TensorBasics

@[expose] public section

/-!
# Regular values of a smooth function on a surface

The critical values of a smooth real function on a surface form a set of Hausdorff dimension less than
one. Where the second derivative is not zero, the critical points lie on a curve and the function is
quadratically flat along them. Where it is zero, the function is flat to third order.
-/

namespace SurfaceEmbedding.ClosedExtension

open Set Topology Manifold Filter Module
open scoped Manifold ContDiff NNReal ENNReal

section Flat

theorem inter_mem_nhdsWithin_right {X : Type*} [TopologicalSpace X] {s t : Set X} {x : X}
    (h : t ∈ 𝓝 x) : t ∩ s ∈ 𝓝[s] x := by
  rw [inter_comm]
  exact inter_mem_nhdsWithin s h

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A bound of order `k` for the derivative gives a bound of order `k + 1` for the map. -/
theorem norm_sub_le_pow {f : V → W} {B : Set V} (hB : Convex ℝ B) {K : ℝ} (hK : 0 ≤ K) {k : ℕ}
    (hd : ∀ z ∈ B, DifferentiableAt ℝ f z) {x y : V} (hx : x ∈ B) (hy : y ∈ B)
    (hb : ∀ z ∈ B, ‖fderiv ℝ f z‖ ≤ K * ‖z - x‖ ^ k) : ‖f y - f x‖ ≤ K * ‖y - x‖ ^ (k + 1) := by
  have hC : Convex ℝ (B ∩ Metric.closedBall x ‖y - x‖) := hB.inter (convex_closedBall _ _)
  have h1 : ∀ z ∈ B ∩ Metric.closedBall x ‖y - x‖, ‖fderiv ℝ f z‖ ≤ K * ‖y - x‖ ^ k := by
    intro z hz
    refine (hb z hz.1).trans ?_
    have h2 : ‖z - x‖ ≤ ‖y - x‖ := by simpa [dist_eq_norm] using hz.2
    gcongr
  have h3 := hC.norm_image_sub_le_of_norm_fderiv_le (fun z hz => hd z hz.1) h1
    (x := x) (y := y) ⟨hx, by simp⟩ ⟨hy, by simp [dist_eq_norm]⟩
  rwa [mul_assoc, ← pow_succ] at h3

omit [NormedSpace ℝ V] [NormedSpace ℝ W] in
theorem holderOnWith_of_pow {f : V → W} {s : Set V} {K : ℝ≥0} {k : ℕ}
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖f y - f x‖ ≤ K * ‖y - x‖ ^ k) : HolderOnWith K k f s := by
  intro x hx y hy
  have h1 := h y hy x hx
  rw [edist_nndist, edist_nndist, NNReal.coe_natCast, ENNReal.rpow_natCast]
  rw [← dist_eq_norm, ← dist_eq_norm] at h1
  exact_mod_cast h1

/-- Near each point of an open set a smooth map is Lipschitz on a ball. -/
theorem exists_ball_lipschitz {f : V → W} {O : Set V} (hO : IsOpen O) {x : V} (hx : x ∈ O)
    (hf : ContDiffAt ℝ ∞ f x) : ∃ r > 0, ∃ K : ℝ≥0, Metric.ball x r ⊆ O ∧
      LipschitzOnWith K f (Metric.ball x r) := by
  obtain ⟨K, t, ht, hK⟩ := (hf.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (inter_mem (hO.mem_nhds hx) ht)
  exact ⟨r, hr, K, h.trans inter_subset_left, hK.mono (h.trans inter_subset_right)⟩

end Flat

section Plane

variable {g : E 2 → ℝ} {O : Set (E 2)}

/-- Critical points with a second derivative that is not zero. -/
def crit₁ (g : E 2 → ℝ) (O : Set (E 2)) : Set (E 2) :=
  {x ∈ O | fderiv ℝ g x = 0 ∧ fderiv ℝ (fderiv ℝ g) x ≠ 0}

/-- Critical points at which the second derivative is zero. -/
def crit₂ (g : E 2 → ℝ) (O : Set (E 2)) : Set (E 2) :=
  {x ∈ O | fderiv ℝ g x = 0 ∧ fderiv ℝ (fderiv ℝ g) x = 0}

theorem contDiffOn_fderiv (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) :
    ContDiffOn ℝ ∞ (fderiv ℝ g) O := hg.fderiv_of_isOpen hO (by simp)

theorem holder_crit₁ (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) {x : E 2} (hx : x ∈ crit₁ g O) :
    ∃ C : ℝ≥0, ∃ t ∈ 𝓝[crit₁ g O] x, HolderOnWith C (2 : ℕ) g t := by
  have h1 := contDiffOn_fderiv hO hg
  obtain ⟨r, hr, K, hr', hK⟩ := exists_ball_lipschitz hO hx.1 (h1.contDiffAt (hO.mem_nhds hx.1))
  refine ⟨K, Metric.ball x r ∩ crit₁ g O, inter_mem_nhdsWithin_right (Metric.ball_mem_nhds x hr), ?_⟩
  refine holderOnWith_of_pow fun y hy z hz => ?_
  refine norm_sub_le_pow (k := 1) (convex_ball x r) K.2 (fun w hw => ?_) hy.1 hz.1 fun w hw => ?_
  · exact (hg.contDiffAt (hO.mem_nhds (hr' hw))).differentiableAt (by simp)
  · have h2 := hK.norm_sub_le hw hy.1
    rwa [hy.2.2.1, sub_zero, ← pow_one ‖w - y‖] at h2

theorem holder_crit₂ (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) {x : E 2} (hx : x ∈ crit₂ g O) :
    ∃ C : ℝ≥0, ∃ t ∈ 𝓝[crit₂ g O] x, HolderOnWith C (3 : ℕ) g t := by
  have h1 := contDiffOn_fderiv hO hg
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ g)) O := h1.fderiv_of_isOpen hO (by simp)
  obtain ⟨r, hr, K, hr', hK⟩ := exists_ball_lipschitz hO hx.1 (h2.contDiffAt (hO.mem_nhds hx.1))
  refine ⟨K, Metric.ball x r ∩ crit₂ g O, inter_mem_nhdsWithin_right (Metric.ball_mem_nhds x hr), ?_⟩
  refine holderOnWith_of_pow fun y hy z hz => ?_
  have h3 : ∀ w ∈ Metric.ball x r, ‖fderiv ℝ g w‖ ≤ K * ‖w - y‖ ^ 2 := fun w hw => by
    have h4 := norm_sub_le_pow (f := fderiv ℝ g) (k := 1) (convex_ball x r) K.2 (fun w hw =>
      (h1.contDiffAt (hO.mem_nhds (hr' hw))).differentiableAt (by simp)) hy.1 hw fun w hw => by
        have h5 := hK.norm_sub_le hw hy.1
        rwa [hy.2.2.2, sub_zero, ← pow_one ‖w - y‖] at h5
    rwa [hy.2.2.1, sub_zero] at h4
  exact norm_sub_le_pow (k := 2) (convex_ball x r) K.2 (fun w hw =>
    (hg.contDiffAt (hO.mem_nhds (hr' hw))).differentiableAt (by simp)) hy.1 hz.1 h3

/-- A bound for the dimension near each point is a bound for the dimension. -/
theorem dimH_le_of_local {X : Type*} [EMetricSpace X] [SecondCountableTopology X] {s : Set X}
    {d : ℝ≥0∞} (h : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, dimH t ≤ d) : dimH s ≤ d := by
  choose! t ht hd using h
  obtain ⟨u, hus, huc, hu⟩ := TopologicalSpace.countable_cover_nhdsWithin ht
  refine (dimH_mono hu).trans ?_
  rw [dimH_bUnion huc]
  exact iSup₂_le fun x hx => hd x (hus hx)

/-- The nondegenerate critical points lie on curves. -/
theorem dimH_crit₁_le (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) : dimH (crit₁ g O) ≤ 1 := by
  refine dimH_le_of_local fun x hx => ?_
  have h1 := contDiffOn_fderiv hO hg
  obtain ⟨v, w, hvw⟩ : ∃ v w, fderiv ℝ (fderiv ℝ g) x w v ≠ 0 := by
    by_contra! h
    exact hx.2.2 (ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun v => h v w)
  have h2 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ g y v) O := h1.clm_apply contDiffOn_const
  have h3 : fderiv ℝ (fun y => fderiv ℝ g y v) x ≠ 0 := by
    intro h0
    have h4 := ((h1.contDiffAt (hO.mem_nhds hx.1)).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const v x)
    have h5 := congrArg (fun l : E 2 →L[ℝ] ℝ => l w) (h4.fderiv.symm.trans h0)
    simp at h5
    exact hvw h5
  obtain ⟨G, hxG, hGO, hG1, -, hG2⟩ := exists_level_coords (m := 1) (by simp) hO h2 hx.1 h3
  refine ⟨G.source ∩ crit₁ g O, inter_mem_nhdsWithin_right (G.open_source.mem_nhds hxG), ?_⟩
  have h6 : G.source ∩ crit₁ g O ⊆
      (fun y : E 1 => G.symm ((0 : ℝ), y)) '' {y | ((0 : ℝ), y) ∈ G.target} := by
    rintro y ⟨hy, hy'⟩
    have h7 : ((0 : ℝ), (G y).2) = G y := Prod.ext (by
      rw [hG1, hy'.2.1]
      rfl) rfl
    refine ⟨(G y).2, ?_, ?_⟩
    · change ((0 : ℝ), (G y).2) ∈ G.target
      rw [h7]
      exact G.map_source hy
    · change G.symm ((0 : ℝ), (G y).2) = y
      rw [h7, G.left_inv hy]
  have h8 : DifferentiableOn ℝ (fun y : E 1 => G.symm ((0 : ℝ), y)) {y | ((0 : ℝ), y) ∈ G.target} :=
    (hG2.differentiableOn (by simp)).comp (by fun_prop) fun y hy => hy
  refine (dimH_mono h6).trans (h8.dimH_image_le.trans ((dimH_mono (subset_univ _)).trans ?_))
  rw [Real.dimH_univ_eq_finrank]
  simp

/-- The critical values of a smooth function on an open set of the plane have dimension at most
`2 / 3`. -/
theorem dimH_critical_values_le (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) :
    dimH (g '' {x ∈ O | fderiv ℝ g x = 0}) ≤ 2 / 3 := by
  have h1 : {x ∈ O | fderiv ℝ g x = 0} = crit₁ g O ∪ crit₂ g O := by
    ext x
    by_cases h : fderiv ℝ (fderiv ℝ g) x = 0 <;> simp [crit₁, crit₂, h] <;> tauto
  have h2 : dimH (crit₂ g O) ≤ 2 := by
    refine (dimH_mono (subset_univ _)).trans ?_
    rw [Real.dimH_univ_eq_finrank]
    simp
  have h3 := dimH_image_le_of_locally_holder_on (by norm_num) fun x hx => holder_crit₁ hO hg hx
  have h4 := dimH_image_le_of_locally_holder_on (by norm_num) fun x hx => holder_crit₂ hO hg hx
  rw [h1, image_union, dimH_union]
  refine max_le (h3.trans ?_) (h4.trans ?_)
  · refine (ENNReal.div_le_div_right (dimH_crit₁_le hO hg) _).trans ?_
    rw [← ENNReal.toReal_le_toReal (by simp) (by finiteness)]
    norm_num
  · refine (ENNReal.div_le_div_right h2 _).trans ?_
    norm_num

end Plane

section Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  [SecondCountableTopology M]

omit [IsManifold (𝓡 2) ∞ M] [SecondCountableTopology M] in
/-- A critical point in one chart is a critical point in every other chart. -/
theorem fderiv_read_eq_zero {β : M → ℝ} (hβ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ β)
    {φ ψ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M} (hp : p ∈ φ.source) (hp' : p ∈ ψ.source)
    (h0 : fderiv ℝ (fun x => β (φ.symm x)) (φ p) = 0) :
    fderiv ℝ (fun x => β (ψ.symm x)) (ψ p) = 0 := by
  have h1 : ψ.symm (ψ p) ∈ φ.source := by rwa [ψ.left_inv hp']
  have h2 : (fun x => β (ψ.symm x)) =ᶠ[𝓝 (ψ p)] (fun x => β (φ.symm x)) ∘ (φ ∘ ψ.symm) := by
    filter_upwards [(ψ.continuousAt_symm (ψ.map_source hp')).preimage_mem_nhds
      (φ.open_source.mem_nhds h1)] with x hx
    simp only [Function.comp_apply]
    rw [φ.left_inv hx]
  have h3 : (φ ∘ ψ.symm) (ψ p) = φ p := by simp [ψ.left_inv hp']
  have h4 : DifferentiableAt ℝ (fun x => β (φ.symm x)) ((φ ∘ ψ.symm) (ψ p)) := by
    rw [h3]
    exact ((contDiffOn_read_real hβ hφ).contDiffAt
      (φ.open_target.mem_nhds (φ.map_source hp))).differentiableAt (by simp)
  have h5 := (contDiffAt_chart_change hφ hψ (ψ.map_source hp') h1).differentiableAt (by simp)
  rw [h2.fderiv_eq, fderiv_comp _ h4 h5, h3, h0, ContinuousLinearMap.zero_comp]

/-- Every interval contains a regular value of a smooth function on a surface. -/
theorem exists_regular_value {β : M → ℝ} (hβ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ β) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, ∀ p, β p = c → ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, p ∈ φ.source →
      fderiv ℝ (fun x => β (φ.symm x)) (φ p) ≠ 0 := by
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.countable_cover_nhds
    fun p : M => (chartAt (E 2) p).open_source.mem_nhds (mem_chart_source (E 2) p)
  have hat : ∀ p : M, chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    IsManifold.chart_mem_maximalAtlas
  set B : Set ℝ := ⋃ q ∈ t, (fun x => β ((chartAt (E 2) q).symm x)) ''
    {x ∈ (chartAt (E 2) q).target | fderiv ℝ (fun x => β ((chartAt (E 2) q).symm x)) x = 0} with hB
  have hd : dimH B < finrank ℝ ℝ := by
    rw [hB, dimH_bUnion htc, finrank_self]
    refine (iSup₂_le fun q _ => dimH_critical_values_le (chartAt (E 2) q).open_target
      (contDiffOn_read_real hβ (hat q))).trans_lt ?_
    rw [← ENNReal.toReal_lt_toReal (by finiteness) (by simp)]
    norm_num
  obtain ⟨c, hcB, hc⟩ := (dense_compl_of_dimH_lt_finrank hd).exists_between hab
  refine ⟨c, hc, fun p hp φ hφ hpφ h0 => hcB ?_⟩
  obtain ⟨q, hq, hpq⟩ : ∃ q ∈ t, p ∈ (chartAt (E 2) q).source := by
    simpa using ht.ge (mem_univ p)
  refine mem_biUnion hq ⟨chartAt (E 2) q p, ⟨(chartAt (E 2) q).map_source hpq,
    fderiv_read_eq_zero hβ hφ (hat q) hpφ hpq h0⟩, ?_⟩
  simp only [(chartAt (E 2) q).left_inv hpq, hp]

end Surface

end SurfaceEmbedding.ClosedExtension
