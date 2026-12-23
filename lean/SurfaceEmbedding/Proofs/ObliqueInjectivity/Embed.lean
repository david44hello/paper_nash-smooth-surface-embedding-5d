-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Charts

@[expose] public section

/-!
# From a local linear projection to global embeddings

Near a point the composite of the interpolated maps with a fixed linear projection has a derivative
close to a fixed isomorphism, so it is injective on a ball. Compactness gives the global statement.
-/

namespace SurfaceEmbedding.Oblique

open Set Topology Manifold Filter
open scoped Manifold ContDiff

/-- A property that holds eventually near each point of a compact space holds eventually
everywhere. -/
theorem eventually_forall_of_local {X ι : Type*} [TopologicalSpace X] [CompactSpace X] {l : Filter ι}
    {Q : ι → X → Prop} (h : ∀ x, ∃ t ∈ 𝓝 x, ∀ᶠ z in l, ∀ y ∈ t, Q z y) : ∀ᶠ z in l, ∀ y, Q z y := by
  have h1 := isCompact_univ.induction_on (p := fun S => ∀ᶠ z in l, ∀ y ∈ S, Q z y) (by simp)
    (fun s t hst ht => ht.mono fun z hz y hy => hz y (hst hy))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with z h1 h2 y hy
      exact hy.elim (h1 y) (h2 y))
    (fun x _ => by
      obtain ⟨t, ht, h'⟩ := h x
      exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, h'⟩)
  exact h1.mono fun z hz y => hz y (mem_univ y)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The straight interpolation of two maps. -/
def interp {n : ℕ} (F G : M → E n) (s : ℝ) (p : M) : E n := F p + s • (G p - F p)

theorem smooth_interp {n : ℕ} {F G : M → E n} (hF : Smooth F) (hG : Smooth G) (s : ℝ) :
    Smooth (interp F G s) := by
  have h : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : M => s) := contMDiff_const
  exact ContMDiff.add hF (h.smul (ContMDiff.sub hG hF))

theorem fderiv_interp {n : ℕ} {F G : M → E n} (hF : Smooth F) (hG : Smooth G) (s : ℝ)
    {φ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) :
    fderiv ℝ (interp F G s ∘ φ.symm) x = fderiv ℝ (F ∘ φ.symm) x +
      s • (fderiv ℝ (G ∘ φ.symm) x - fderiv ℝ (F ∘ φ.symm) x) := by
  have h1 := (differentiableAt_read hF hφ hx).hasFDerivAt
  have h2 := (differentiableAt_read hG hφ hx).hasFDerivAt
  exact (h1.add ((h2.sub h1).const_smul s)).fderiv

/-- The local step: near each point the interpolations are injective immersions for small `z`. -/
theorem local_injective [IsManifold (𝓡 2) ∞ M] {F : M → E 4} (hF : Smooth F) {f : ℝ → M → E 4}
    (hf : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (f z)) (p₀ : M) {π : E 4 →L[ℝ] E 2}
    (hπ : Function.Injective (fun v => π (dmap F p₀ v)))
    (hob : ∀ ε > 0, ∃ V ∈ 𝓝 p₀, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p ∈ V,
      ‖π.comp (fderiv ℝ (f z ∘ (chartAt (E 2) p₀).symm) (chartAt (E 2) p₀ p) -
        fderiv ℝ (F ∘ (chartAt (E 2) p₀).symm) (chartAt (E 2) p₀ p))‖ < ε) :
    ∃ W ∈ 𝓝 p₀, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, InjOn (interp F (f z) s) W ∧
      ∀ p ∈ W, Function.Injective (dmap (interp F (f z) s) p) := by
  set φ := chartAt (E 2) p₀ with hφdef
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀ : p₀ ∈ φ.source := mem_chart_source _ p₀
  have ht₀ : φ p₀ ∈ φ.target := φ.map_source hp₀
  set A : E 2 →L[ℝ] E 2 := π.comp (fderiv ℝ (F ∘ φ.symm) (φ p₀)) with hAdef
  have hA : Function.Injective A := by
    intro v w hvw
    refine hπ ?_
    change π (dmap F p₀ v) = π (dmap F p₀ w)
    rw [dmap_eq_fderiv hF p₀ v, dmap_eq_fderiv hF p₀ w]
    exact hvw
  obtain ⟨m, hm, hAm⟩ := exists_lower_bound hA
  obtain ⟨V, hV, hz⟩ := hob (m / 3) (by positivity)
  have h1 : ∀ᶠ x in 𝓝 (φ p₀), φ.symm x ∈ V := by
    have h2 : ContinuousAt φ.symm (φ p₀) := φ.symm.continuousAt ht₀
    refine h2.preimage_mem_nhds ?_
    rwa [φ.left_inv hp₀]
  have h3 : ∀ᶠ x in 𝓝 (φ p₀),
      ‖π.comp (fderiv ℝ (F ∘ φ.symm) x - fderiv ℝ (F ∘ φ.symm) (φ p₀))‖ < m / 3 := by
    have h4 : ContinuousAt (fun x => ‖π.comp (fderiv ℝ (F ∘ φ.symm) x -
        fderiv ℝ (F ∘ φ.symm) (φ p₀))‖) (φ p₀) :=
      (continuousAt_const.clm_comp (((continuousOn_fderiv_read hF hφ).continuousAt
        (φ.open_target.mem_nhds ht₀)).sub continuousAt_const)).norm
    refine h4.eventually_lt continuousAt_const ?_
    simp only [sub_self, ContinuousLinearMap.comp_zero, norm_zero]
    positivity
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((φ.open_target.eventually_mem ht₀).and (h1.and h3))
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ p₀) r, inter_mem (φ.open_source.mem_nhds hp₀)
    ((φ.continuousAt hp₀).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)), ?_⟩
  filter_upwards [hf, hz] with z hfz hz s hs
  have hG : Smooth (interp F (f z) s) := smooth_interp hF hfz s
  have hdG : ∀ x ∈ Metric.ball (φ p₀) r, DifferentiableAt ℝ (interp F (f z) s ∘ φ.symm) x :=
    fun x hx => differentiableAt_read hG hφ (hball x hx).1
  have hnear : ∀ x ∈ Metric.ball (φ p₀) r,
      ‖π.comp (fderiv ℝ (interp F (f z) s ∘ φ.symm) x) - A‖ ≤ 2 * m / 3 := by
    intro x hx
    obtain ⟨hxt, hxV, hxF⟩ := hball x hx
    have h5 := hz _ hxV
    rw [φ.right_inv hxt] at h5
    have h6 : π.comp (fderiv ℝ (interp F (f z) s ∘ φ.symm) x) - A =
        π.comp (fderiv ℝ (F ∘ φ.symm) x - fderiv ℝ (F ∘ φ.symm) (φ p₀)) +
          s • π.comp (fderiv ℝ (f z ∘ φ.symm) x - fderiv ℝ (F ∘ φ.symm) x) := by
      rw [fderiv_interp hF hfz s hφ hxt, hAdef]
      ext1 v
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply, map_add, map_sub,
        map_smul]
      abel
    have h7 : ‖s • π.comp (fderiv ℝ (f z ∘ φ.symm) x - fderiv ℝ (F ∘ φ.symm) x)‖ ≤ m / 3 := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans h5.le
    rw [h6]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hcm : 2 * m / 3 < m := by linarith
  refine ⟨fun p hp q hq hpq => ?_, fun p hp => ?_⟩
  · have h8 : InjOn (fun x => π ((interp F (f z) s ∘ φ.symm) x)) (Metric.ball (φ p₀) r) := by
      refine injOn_of_fderiv_near hAm hcm (convex_ball _ _)
        (fun x hx => π.differentiableAt.comp x (hdG x hx)) fun x hx => ?_
      have h9 : fderiv ℝ (fun x => π ((interp F (f z) s ∘ φ.symm) x)) x =
          π.comp (fderiv ℝ (interp F (f z) s ∘ φ.symm) x) :=
        (π.hasFDerivAt.comp x (hdG x hx).hasFDerivAt).fderiv
      rw [h9]
      exact hnear x hx
    refine φ.injOn hp.1 hq.1 (h8 hp.2 hq.2 ?_)
    simp only [Function.comp_apply, φ.left_inv hp.1, φ.left_inv hq.1]
    rw [hpq]
  · refine injective_dmap hG hφ hp.1 ?_
    have h10 := injective_of_near hAm hcm (hnear _ hp.2)
    intro v w hvw
    refine h10 ?_
    simp only [ContinuousLinearMap.comp_apply, hvw]

/-- The global step. -/
theorem eventually_liftEmb [T2Space M] [CompactSpace M] {F : M → E 4} {k : ℕ} {u : M → E k}
    (hu : Smooth u) (hF : LiftEmb u F) {f : ℝ → M → E 4} (hf : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (f z))
    (h0 : TendstoUniformly f F (𝓝[>] 0))
    (hloc : ∀ p₀, ∃ W ∈ 𝓝 p₀, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      InjOn (interp F (f z) s) W ∧ ∀ p ∈ W, Function.Injective (dmap (interp F (f z) s) p)) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, LiftEmb u (interp F (f z) s) := by
  have himm : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p, ∀ s ∈ Icc (0 : ℝ) 1,
      Function.Injective (dmap (interp F (f z) s) p) := by
    refine eventually_forall_of_local fun p₀ => ?_
    obtain ⟨W, hW, h⟩ := hloc p₀
    exact ⟨W, hW, h.mono fun z hz p hp s hs => (hz s hs).2 p hp⟩
  have hinj : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ q : M × M, ∀ s ∈ Icc (0 : ℝ) 1,
      interp F (f z) s q.1 = interp F (f z) s q.2 → u q.1 = u q.2 → q.1 = q.2 := by
    refine eventually_forall_of_local fun q => ?_
    obtain ⟨p₁, p₂⟩ := q
    by_cases hp : p₁ = p₂
    · subst hp
      obtain ⟨W, hW, h⟩ := hloc p₁
      exact ⟨W ×ˢ W, prod_mem_nhds hW hW, h.mono fun z hz q hq s hs h1 _ => (hz s hs).1 hq.1 hq.2 h1⟩
    by_cases hu' : u p₁ = u p₂
    · have hne : F p₁ ≠ F p₂ := fun h => hp (hF.2.injective (Prod.ext h hu'))
      set δ := ‖F p₁ - F p₂‖ with hδdef
      have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hFc : Continuous F := hF.1.1.continuous
      have h2 : ∀ᶠ q : M × M in 𝓝 (p₁, p₂), δ / 2 < ‖F q.1 - F q.2‖ := by
        have h3 : ContinuousAt (fun q : M × M => ‖F q.1 - F q.2‖) (p₁, p₂) := by fun_prop
        exact continuousAt_const.eventually_lt h3 (by simp only [← hδdef]; linarith)
      refine ⟨_, h2, ?_⟩
      filter_upwards [Metric.tendstoUniformly_iff.mp h0 (δ / 4) (by positivity)] with z hz q hq s hs h4
      exfalso
      have h5 : ∀ p, ‖s • (f z p - F p)‖ ≤ δ / 4 := fun p => by
        rw [norm_smul, Real.norm_of_nonneg hs.1, ← dist_eq_norm, dist_comm]
        exact (mul_le_of_le_one_left dist_nonneg hs.2).trans (hz p).le
      have h6 : F q.1 - F q.2 = s • (f z q.2 - F q.2) - s • (f z q.1 - F q.1) := by
        simp only [interp] at h4
        rw [sub_eq_sub_iff_add_eq_add, h4, add_comm]
      have h7 : ‖F q.1 - F q.2‖ ≤ δ / 4 + δ / 4 := by
        rw [h6]
        exact (norm_sub_le _ _).trans (add_le_add (h5 _) (h5 _))
      have h8 : δ / 2 < ‖F q.1 - F q.2‖ := hq
      linarith
    · have huc : Continuous u := hu.continuous
      have h9 : IsOpen {q : M × M | u q.1 ≠ u q.2} :=
        isOpen_ne_fun (huc.comp continuous_fst) (huc.comp continuous_snd)
      exact ⟨_, h9.mem_nhds hu', Eventually.of_forall fun z q hq s _ _ h => absurd h hq⟩
  filter_upwards [hf, himm, hinj] with z hfz h1 h2 s hs
  have hG := smooth_interp hF.1.1 hfz s
  refine ⟨⟨hG, fun p => h1 p s hs⟩, ?_⟩
  refine (Continuous.isClosedEmbedding (hG.continuous.prodMk hu.continuous) ?_).isEmbedding
  intro p q hpq
  exact h2 (p, q) s hs (congrArg Prod.fst hpq) (congrArg Prod.snd hpq)

end SurfaceEmbedding.Oblique
