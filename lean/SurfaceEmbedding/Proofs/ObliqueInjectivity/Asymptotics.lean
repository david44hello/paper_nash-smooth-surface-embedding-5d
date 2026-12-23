-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Hessian

@[expose] public section

/-!
# The projection along the plane of a velocity loop

At a point `p₀` of the closed disk take `π w = (⟨F_y, w⟩, ⟨F_yy, w⟩)` with `F_y`, `F_yy` at `p₀`. It
vanishes on the plane of the loop at `p₀` and is small on the planes at nearby points.
-/

namespace SurfaceEmbedding.Oblique

open Set Topology Manifold Filter
open scoped Manifold ContDiff

/-- The linear map `w ↦ (⟨a, w⟩, ⟨b, w⟩)`. -/
noncomputable def planeProj (a b : E 4) : E 4 →L[ℝ] E 2 :=
  (innerSL ℝ a).smulRight (e 0) + (innerSL ℝ b).smulRight (e 1)

theorem planeProj_apply (a b w : E 4) :
    planeProj a b w = (inner ℝ a w : ℝ) • e 0 + (inner ℝ b w : ℝ) • e 1 := rfl

theorem norm_e (i : Fin 2) : ‖e i‖ = 1 := by simp [e]

theorem planeProj_eq_zero {a b w : E 4} (h : planeProj a b w = 0) :
    inner ℝ a w = 0 ∧ inner ℝ b w = 0 := by
  rw [planeProj_apply] at h
  have h0 := congrArg (fun v : E 2 => v 0) h
  have h1 := congrArg (fun v : E 2 => v 1) h
  simp [e] at h0 h1
  exact ⟨h0, h1⟩

/-- The projection along the plane of one jet is small on the plane of a nearby jet. -/
theorem norm_planeProj_le {a b w : E 4} {j : PosJet} (hw : w ∈ loopPlane j) :
    ‖planeProj a b w‖ ≤ (‖a - j.2 1‖ + ‖b - j.2 4‖) * ‖w‖ := by
  obtain ⟨h1, h2⟩ := mem_loopPlane.mp hw
  have ha : inner ℝ a w = inner ℝ (a - j.2 1) w := by rw [inner_sub_left, h1, sub_zero]
  have hb : inner ℝ b w = inner ℝ (b - j.2 4) w := by rw [inner_sub_left, h2, sub_zero]
  rw [planeProj_apply, ha, hb]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_e, norm_e, mul_one, mul_one, add_mul]
  exact add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)

theorem continuousOn_jet {G : E 2 → E 4} {U : Set (E 2)} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) :
    ContinuousOn (jet G) U := by
  have h1 := fun i => contDiffOn_pdv hU hG i
  have h2 := fun i j => (contDiffOn_pdv hU (h1 j) i).continuousOn
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · exact (h1 0).continuousOn
  · exact (h1 1).continuousOn
  · exact h2 0 0
  · exact h2 0 1
  · exact h2 1 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

theorem carrier_subset (d : CoordDisk M) : d.carrier ⊆ d.closedDisk :=
  image_mono Metric.ball_subset_closedBall

theorem isCompact_closedDisk (d : CoordDisk M) : IsCompact d.closedDisk :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (d.round.continuousOn_symm.mono d.closedBall_subset)

theorem isCompact_coord_image (d : CoordDisk M) : IsCompact (d.coord '' d.closedDisk) :=
  (isCompact_closedDisk d).image_of_continuousOn (d.coord.continuousOn.mono d.image_subset)

theorem coord_image_subset (d : CoordDisk M) : d.coord '' d.closedDisk ⊆ d.coord.target := by
  rintro _ ⟨p, hp, rfl⟩
  exact d.coord.map_source (d.image_subset hp)

/-- The loop minus its mean is bounded along the closed disk, uniformly in the phase. -/
theorem exists_loop_bound {F : M → E 4} (hF : Smooth F) {d : CoordDisk M} {a : M → ℝ}
    (L : VelocityLoop F d a) : ∃ C, 0 ≤ C ∧ ∀ p ∈ d.closedDisk, ∀ θ,
      ‖L.along (d.coord p) θ - loopMean (d.coord p, jet (d.read F) (d.coord p))‖ ≤ C := by
  have h1 : ContinuousOn (fun x => L.V (x, jet (d.read F) x) 0) (d.coord '' d.closedDisk) := by
    have h2 : ContinuousOn (fun x => (((x, jet (d.read F) x), 0) : PosJet × ℝ))
        (d.coord '' d.closedDisk) :=
      (continuousOn_id.prodMk ((continuousOn_jet d.coord.open_target
        (contDiffOn_read hF d.coord_mem)).mono (coord_image_subset d))).prodMk continuousOn_const
    refine L.smooth.continuousOn.comp h2 ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨L.jet_mem p hp, mem_univ _⟩
  obtain ⟨C, hC⟩ := (isCompact_coord_image d).exists_bound_of_continuousOn h1
  refine ⟨2 * |C|, by positivity, fun p hp θ => ?_⟩
  have hj := L.jet_mem p hp
  have h3 := hC _ (mem_image_of_mem _ hp)
  set j : PosJet := (d.coord p, jet (d.read F) (d.coord p))
  have h4 : ‖L.V j θ‖ = ‖L.V j 0‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), L.norm_sq j hj, L.norm_sq j hj]
  have h5 : ‖loopMean j‖ ≤ ‖L.V j 0‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), L.norm_sq j hj]
    linarith [sq_nonneg (a (d.coord.symm j.1))]
  have h6 : ‖L.V j 0‖ ≤ |C| := h3.trans (le_abs_self C)
  calc ‖L.V j θ - loopMean j‖ ≤ ‖L.V j θ‖ + ‖loopMean j‖ := norm_sub_le _ _
    _ ≤ 2 * |C| := by rw [h4]; linarith

/-- The estimate on the open disk, in the coordinates of the disk. -/
theorem disk_estimate {F : M → E 4} (hF : Smooth F) {d : CoordDisk M} {a : M → ℝ}
    (L : VelocityLoop F d a) {f : ℝ → M → E 4}
    (hx : TendstoUniformlyOn (fun z x => pdv 0 (d.read (f z)) x - L.lead x (x 0 / z)) 0 (𝓝[>] 0)
      (d.coord '' d.carrier))
    (hy : TendstoUniformlyOn (fun z x => pdv 1 (d.read (f z)) x - pdv 1 (d.read F) x) 0 (𝓝[>] 0)
      (d.coord '' d.carrier)) {p₀ : M} (hp₀ : p₀ ∈ d.closedDisk) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 p₀, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p ∈ V, p ∈ d.carrier →
      ‖(planeProj (jet (d.read F) (d.coord p₀) 1) (jet (d.read F) (d.coord p₀) 4)).comp
        (fderiv ℝ (d.read (f z)) (d.coord p) - fderiv ℝ (d.read F) (d.coord p))‖ ≤ ε := by
  set G := d.read F with hG
  set P := planeProj (jet G (d.coord p₀) 1) (jet G (d.coord p₀) 4)
  obtain ⟨C, hC0, hC⟩ := exists_loop_bound hF L
  have hs : p₀ ∈ d.coord.source := d.image_subset hp₀
  have h1 : ContinuousAt (fun p => jet G (d.coord p)) p₀ :=
    ContinuousAt.comp (g := jet G) ((continuousOn_jet d.coord.open_target
      (contDiffOn_read hF d.coord_mem)).continuousAt
        (d.coord.open_target.mem_nhds (d.coord.map_source hs))) (d.coord.continuousAt hs)
  have h2 : ContinuousAt (fun p => ‖jet G (d.coord p₀) 1 - jet G (d.coord p) 1‖ +
      ‖jet G (d.coord p₀) 4 - jet G (d.coord p) 4‖) p₀ :=
    ((continuousAt_const.sub (continuousAt_pi.mp h1 1)).norm).add
      ((continuousAt_const.sub (continuousAt_pi.mp h1 4)).norm)
  have h3 : ∀ᶠ p in 𝓝 p₀, ‖jet G (d.coord p₀) 1 - jet G (d.coord p) 1‖ +
      ‖jet G (d.coord p₀) 4 - jet G (d.coord p) 4‖ < ε / (2 * (C + 1)) :=
    h2.eventually_lt continuousAt_const (by
      simp only [sub_self, norm_zero, add_zero]
      positivity)
  refine ⟨_, h3, ?_⟩
  have hη : 0 < ε / (4 * (‖P‖ + 1)) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hx _ hη, Metric.tendstoUniformlyOn_iff.mp hy _ hη]
    with z hzx hzy p hpV hp
  have hmem : d.coord p ∈ d.coord '' d.carrier := mem_image_of_mem _ hp
  have h4 := hzx _ hmem
  have h5 := hzy _ hmem
  rw [dist_comm, dist_eq_norm] at h4 h5
  simp only [Pi.zero_apply, sub_zero] at h4 h5
  have hμ : ‖jet G (d.coord p₀) 1 - jet G (d.coord p) 1‖ +
      ‖jet G (d.coord p₀) 4 - jet G (d.coord p) 4‖ ≤ ε / (2 * (C + 1)) := le_of_lt hpV
  have hpc := carrier_subset d hp
  set x := d.coord p
  have h6 := hC p hpc (x 0 / z)
  set w := L.along x (x 0 / z) - loopMean (x, jet G x)
  have hw : w ∈ loopPlane (x, jet G x) :=
    Submodule.sub_mem _ (L.mem_plane _ (L.jet_mem p hpc) _) (Submodule.starProjection_apply_mem _ _)
  have h7 : ‖P w‖ ≤ ε / 2 := by
    refine (norm_planeProj_le hw).trans ?_
    calc _ ≤ ε / (2 * (C + 1)) * C := mul_le_mul hμ h6 (norm_nonneg _) (by positivity)
      _ ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have hP : ‖P‖ * (ε / (4 * (‖P‖ + 1))) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg P]
  have h8 : ∀ v : E 4, ‖v‖ < ε / (4 * (‖P‖ + 1)) → ‖P v‖ ≤ ε / 4 := fun v hv =>
    ((P.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv.le (norm_nonneg _))).trans hP
  refine (opNorm_le_columns _).trans ?_
  have h9 : (fderiv ℝ (d.read (f z)) x - fderiv ℝ G x) (e 0) =
      (pdv 0 (d.read (f z)) x - L.lead x (x 0 / z)) + w := by
    simp only [sub_apply, w, VelocityLoop.lead, pdv, ← hG]
    abel
  have h10 : ‖P ((fderiv ℝ (d.read (f z)) x - fderiv ℝ G x) (e 0))‖ ≤ ε / 4 + ε / 2 := by
    rw [h9, map_add]
    exact (norm_add_le _ _).trans (add_le_add (h8 _ h4) h7)
  have h11 : ‖P ((fderiv ℝ (d.read (f z)) x - fderiv ℝ G x) (e 1))‖ ≤ ε / 4 := h8 _ h5
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  linarith

/-- Some linear projection to the plane is injective on a tangent plane. -/
theorem exists_projection {F : M → E 4} (hF : Imm F) (p : M) :
    ∃ P : E 4 →L[ℝ] E 2, Function.Injective (fun v => P (dmap F p v)) := by
  let A : E 2 →ₗ[ℝ] E 4 := (dmap F p).toLinearMap
  have hA : Function.Injective A := hF.2 p
  obtain ⟨B, hB⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)
  refine ⟨B.toContinuousLinearMap, Function.LeftInverse.injective (g := id) fun v => ?_⟩
  exact LinearMap.congr_fun hB v

variable [IsManifold (𝓡 2) ∞ M]

/-- The estimate off the open disk, from the convergence of the first derivatives there. -/
theorem exterior_estimate {F : M → E 4} (hF : Smooth F) {S : Set M} {f : ℝ → M → E 4}
    (hf : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (f z)) (hext : TendstoCq 2 f F S) (p₀ : M) (P : E 4 →L[ℝ] E 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 p₀, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p ∈ V, p ∈ S →
      ‖P.comp (fderiv ℝ (f z ∘ (chartAt (E 2) p₀).symm) (chartAt (E 2) p₀ p) -
        fderiv ℝ (F ∘ (chartAt (E 2) p₀).symm) (chartAt (E 2) p₀ p))‖ < ε := by
  set φ := chartAt (E 2) p₀
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀ : p₀ ∈ φ.source := mem_chart_source _ p₀
  obtain ⟨r, hr, hrt⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (φ.open_target.mem_nhds (φ.map_source hp₀))
  have h1 := Metric.tendstoUniformlyOn_iff.mp
    (hext φ hφ _ hrt (isCompact_closedBall _ _) 1 one_le_two) (ε / (‖P‖ + 1)) (by positivity)
  refine ⟨φ.source ∩ φ ⁻¹' Metric.closedBall (φ p₀) r, inter_mem (φ.open_source.mem_nhds hp₀)
    ((φ.continuousAt hp₀).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr)), ?_⟩
  filter_upwards [hf, h1] with z hfz hz p hp hpS
  have h2 := hz (φ p) ⟨hp.2, by simpa [φ.left_inv hp.1] using hpS⟩
  have ht := φ.map_source hp.1
  rw [dist_comm, dist_eq_norm, Pi.zero_apply, sub_zero, norm_iteratedFDeriv_one] at h2
  have h3 : fderiv ℝ (fun y => f z (φ.symm y) - F (φ.symm y)) (φ p) =
      fderiv ℝ (f z ∘ φ.symm) (φ p) - fderiv ℝ (F ∘ φ.symm) (φ p) :=
    fderiv_fun_sub (differentiableAt_read hfz hφ ht) (differentiableAt_read hF hφ ht)
  rw [h3] at h2
  calc _ ≤ ‖P‖ * ‖fderiv ℝ (f z ∘ φ.symm) (φ p) - fderiv ℝ (F ∘ φ.symm) (φ p)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖P‖ * (ε / (‖P‖ + 1)) := mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg P]

/-- An estimate in the coordinates of the disk gives one in the preferred chart. -/
theorem estimate_change {F : M → E 4} (hF : Smooth F) {f : ℝ → M → E 4}
    (hf : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (f z)) (d : CoordDisk M) {S : Set M} {p₀ : M}
    (hp₀ : p₀ ∈ d.coord.source) {P : E 4 →L[ℝ] E 2}
    (h : ∀ ε > 0, ∃ V ∈ 𝓝 p₀, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p ∈ V, p ∈ S →
      ‖P.comp (fderiv ℝ (d.read (f z)) (d.coord p) - fderiv ℝ (d.read F) (d.coord p))‖ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 p₀, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p ∈ V, p ∈ S →
      ‖P.comp (fderiv ℝ (f z ∘ (chartAt (E 2) p₀).symm) (chartAt (E 2) p₀ p) -
        fderiv ℝ (F ∘ (chartAt (E 2) p₀).symm) (chartAt (E 2) p₀ p))‖ < ε := by
  set φ := chartAt (E 2) p₀
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hpφ : p₀ ∈ φ.source := mem_chart_source _ p₀
  obtain ⟨C, hC, hT⟩ := exists_transition_bound hφ d.coord_mem hpφ hp₀
  obtain ⟨V, hV, hz⟩ := h (ε / (C + 1)) (by positivity)
  refine ⟨_, inter_mem hV (inter_mem hT (inter_mem (φ.open_source.mem_nhds hpφ)
    (d.coord.open_source.mem_nhds hp₀))), ?_⟩
  filter_upwards [hf, hz] with z hfz hz p ⟨hpV, hpT, hp1, hp2⟩ hpS
  have h1 := hz p hpV hpS
  have hpT' : ‖fderiv ℝ (d.coord ∘ φ.symm) (φ p)‖ ≤ C := hpT
  rw [fderiv_read_change hfz hφ d.coord_mem hp1 hp2, fderiv_read_change hF hφ d.coord_mem hp1 hp2,
    ← ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.comp_assoc]
  calc _ ≤ ‖P.comp (fderiv ℝ (d.read (f z)) (d.coord p) - fderiv ℝ (d.read F) (d.coord p))‖ *
        ‖fderiv ℝ (d.coord ∘ φ.symm) (φ p)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ε / (C + 1) * C := mul_le_mul h1 hpT' (norm_nonneg _) (by positivity)
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

/-- The projection along the plane of the loop is injective on the tangent plane. -/
theorem planeProj_injective {F : M → E 4} (hF : Imm F) (d : CoordDisk M) {p : M}
    (hp : p ∈ d.closedDisk) (h : 0 < d.hess (gam F) p) :
    Function.Injective (fun v => planeProj (jet (d.read F) (d.coord p) 1)
      (jet (d.read F) (d.coord p) 4) (dmap F p v)) := by
  have hsrc := d.image_subset hp
  have hφ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  intro v w hvw
  refine hF.2 p (sub_eq_zero.mp ?_)
  have h1 : planeProj (jet (d.read F) (d.coord p) 1) (jet (d.read F) (d.coord p) 4)
      (dmap F p v - dmap F p w) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hvw
  refine Submodule.disjoint_def.mp (loopPlane_disjoint hF.1 d hp h) _
    (mem_loopPlane.mpr (planeProj_eq_zero h1)) ?_
  have h2 : ∀ v : E 2, dmap F p v ∈
      LinearMap.range (fderiv ℝ (d.read F) (d.coord p)).toLinearMap := by
    intro v
    rw [dmap_eq_fderiv hF.1 p v,
      fderiv_read_change hF.1 hφ d.coord_mem (mem_chart_source _ p) hsrc]
    exact ⟨_, rfl⟩
  exact Submodule.sub_mem _ (h2 v) (h2 w)

/-- The first-order asymptotics give the oblique estimate. -/
theorem oblique_of_asymptotics [T2Space M] {F : M → E 4} (hF : Imm F)
    {d : CoordDisk M} {a : M → ℝ} (L : VelocityLoop F d a)
    (hhess : ∀ p ∈ d.closedDisk, 0 < d.hess (gam F) p) {f : ℝ → M → E 4}
    (hf : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (f z))
    (hx : TendstoUniformlyOn (fun z x => pdv 0 (d.read (f z)) x - L.lead x (x 0 / z)) 0 (𝓝[>] 0)
      (d.coord '' d.carrier))
    (hy : TendstoUniformlyOn (fun z x => pdv 1 (d.read (f z)) x - pdv 1 (d.read F) x) 0 (𝓝[>] 0)
      (d.coord '' d.carrier))
    (hext : TendstoCq 2 f F d.carrierᶜ) (p₀ : M) :
    ∃ π : E 4 →L[ℝ] E 2, Function.Injective (fun v => π (dmap F p₀ v)) ∧
      ∀ ε > 0, ∃ V ∈ 𝓝 p₀, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p ∈ V,
        ‖π.comp (fderiv ℝ (f z ∘ (chartAt (E 2) p₀).symm) (chartAt (E 2) p₀ p) -
          fderiv ℝ (F ∘ (chartAt (E 2) p₀).symm) (chartAt (E 2) p₀ p))‖ < ε := by
  by_cases hp₀ : p₀ ∈ d.closedDisk
  · refine ⟨_, planeProj_injective hF d hp₀ (hhess p₀ hp₀), fun ε hε => ?_⟩
    obtain ⟨V, hV, h1⟩ := estimate_change hF.1 hf d (d.image_subset hp₀)
      (fun ε hε => disk_estimate hF.1 L hx hy hp₀ hε) hε
    obtain ⟨W, hW, h2⟩ := exterior_estimate hF.1 hf hext p₀ (planeProj
      (jet (d.read F) (d.coord p₀) 1) (jet (d.read F) (d.coord p₀) 4)) hε
    refine ⟨V ∩ W, inter_mem hV hW, ?_⟩
    filter_upwards [h1, h2] with z h1 h2 p hp
    by_cases hpd : p ∈ d.carrier
    · exact h1 p hp.1 hpd
    · exact h2 p hp.2 hpd
  · obtain ⟨P, hP⟩ := exists_projection hF p₀
    refine ⟨P, hP, fun ε hε => ?_⟩
    obtain ⟨W, hW, h2⟩ := exterior_estimate hF.1 hf hext p₀ P hε
    refine ⟨W ∩ d.closedDiskᶜ,
      inter_mem hW ((isCompact_closedDisk d).isClosed.isOpen_compl.mem_nhds hp₀), ?_⟩
    filter_upwards [h2] with z h2 p hp
    exact h2 p hp.1 fun hpd => hp.2 (carrier_subset d hpd)

end SurfaceEmbedding.Oblique
