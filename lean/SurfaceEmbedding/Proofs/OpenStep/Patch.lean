-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.OpenStep.Normal
public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Hessian

@[expose] public section

/-!
# Diffeomorphisms between open sets of two surfaces

Charts, disks, induced metrics, second forms and the conditions on lists of disks are carried from one
surface to another by a diffeomorphism between open sets.
-/

namespace SurfaceEmbedding.OpenStep

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [TopologicalSpace S]
  [ChartedSpace (E 2) S]

/-- A diffeomorphism between open sets of two surfaces. -/
structure IsPatch (j : OpenPartialHomeomorph M S) : Prop where
  smooth : ContMDiffOn (𝓡 2) (𝓡 2) ∞ j j.source
  smooth_symm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ j.symm j.target

/-- The derivative at a point, as a linear map of the plane. -/
noncomputable def tang (j : M → S) (p : M) : E 2 →L[ℝ] E 2 := mfderiv (𝓡 2) (𝓡 2) j p

namespace IsPatch

variable {j : OpenPartialHomeomorph M S} (h : IsPatch j) {p : M}

include h

/-- A chart carried to the other surface. -/
theorem chart_mem [IsManifold (𝓡 2) ∞ S] {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) :
    j.symm.trans φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S :=
  OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    ((contMDiffOn_of_mem_maximalAtlas hφ).comp (h.smooth_symm.mono fun _ hz => hz.1) fun _ hz => hz.2)
    (h.smooth.comp ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono fun _ hz => hz.1) fun _ hz => hz.2)

theorem contMDiffAt (hp : p ∈ j.source) : ContMDiffAt (𝓡 2) (𝓡 2) ∞ j p :=
  h.smooth.contMDiffAt (j.open_source.mem_nhds hp)

theorem contMDiffAt_symm {s : S} (hs : s ∈ j.target) : ContMDiffAt (𝓡 2) (𝓡 2) ∞ j.symm s :=
  h.smooth_symm.contMDiffAt (j.open_target.mem_nhds hs)

theorem mdiffAt (hp : p ∈ j.source) : MDifferentiableAt (𝓡 2) (𝓡 2) j p :=
  (h.contMDiffAt hp).mdifferentiableAt (by simp)

theorem mdiff : j.MDifferentiable (𝓡 2) (𝓡 2) :=
  ⟨h.smooth.mdifferentiableOn (by simp), h.smooth_symm.mdifferentiableOn (by simp)⟩

theorem tang_bijective [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) ∞ S] (hp : p ∈ j.source) :
    Function.Bijective (tang j p) :=
  ⟨h.mdiff.mfderiv_injective hp, h.mdiff.mfderiv_surjective hp⟩

/-- The chain rule for a map that is carried to the other surface. -/
theorem dmap_tang (hp : p ∈ j.source) {n : ℕ} {f : M → E n} {g : S → E n}
    (hg : MDifferentiableAt (𝓡 2) (𝓡 n) g (j p)) (hfg : f =ᶠ[𝓝 p] g ∘ j) (v : E 2) :
    dmap g (j p) (tang j p v) = dmap f p v := by
  have h1 : dmap f p = (dmap g (j p)).comp (mfderiv (𝓡 2) (𝓡 2) j p) := by
    rw [dmap, hfg.mfderiv_eq, mfderiv_comp p hg (h.mdiffAt hp)]
    rfl
  rw [h1]
  rfl

/-- The restriction of a patch to an open set. -/
theorem restrOpen {s : Set M} (hs : IsOpen s) : IsPatch (j.restrOpen s hs) where
  smooth := h.smooth.mono fun _ hz => by
    rw [j.restrOpen_source] at hz
    exact hz.1
  smooth_symm := h.smooth_symm.mono fun _ hz => hz.1

end IsPatch

section Disk

variable [IsManifold (𝓡 2) ∞ S] {j : OpenPartialHomeomorph M S}

/-- A disk carried to the other surface. -/
noncomputable def push (h : IsPatch j) (d : CoordDisk M) (hd : d.closedDisk ⊆ j.source) :
    CoordDisk S where
  round := j.symm.trans d.round
  coord := j.symm.trans d.coord
  round_mem := h.chart_mem d.round_mem
  coord_mem := h.chart_mem d.coord_mem
  center := d.center
  radius := d.radius
  radius_pos := d.radius_pos
  closedBall_subset := fun x hx => ⟨d.closedBall_subset hx, hd ⟨x, hx, rfl⟩⟩
  image_subset := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : d.round.symm x ∈ j.source := hd ⟨x, hx, rfl⟩
    have h2 : d.round.symm x ∈ d.coord.source := d.image_subset ⟨x, hx, rfl⟩
    refine ⟨j.map_source h1, ?_⟩
    change j.symm (j (d.round.symm x)) ∈ d.coord.source
    rwa [j.left_inv h1]

variable (h : IsPatch j) (d : CoordDisk M) (hd : d.closedDisk ⊆ j.source)

theorem push_carrier : (push h d hd).carrier = j '' d.carrier := by
  rw [CoordDisk.carrier, CoordDisk.carrier, image_image]
  rfl

theorem push_closedDisk : (push h d hd).closedDisk = j '' d.closedDisk := by
  rw [CoordDisk.closedDisk, CoordDisk.closedDisk, image_image]
  rfl

theorem push_circle : (push h d hd).circle = j '' d.circle := by
  rw [CoordDisk.circle, CoordDisk.circle, image_image]
  rfl

omit [IsManifold (𝓡 2) ∞ S] in
theorem circle_subset (d : CoordDisk M) : d.circle ⊆ d.closedDisk :=
  image_mono Metric.sphere_subset_closedBall

variable {d} {p : M}

omit [IsManifold (𝓡 2) ∞ S] in
theorem mfderiv_push (h : IsPatch j) {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ j.source) (hp' : p ∈ φ.source) (v : E 2) :
    dmap (j.symm.trans φ) (j p) (tang j p v) = dmap φ p v := by
  refine h.dmap_tang hp ?_ ?_ v
  · have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) φ (j.symm (j p)) := by
      rw [j.left_inv hp]
      exact (chart_mdifferentiable hφ).mdifferentiableAt hp'
    exact h1.comp (j p) (h.mdiff.mdifferentiableAt_symm (j.map_source hp))
  · filter_upwards [j.open_source.mem_nhds hp] with q hq
    simp [j.left_inv hq]

theorem push_dxL (hp : p ∈ j.source) (hp' : p ∈ d.coord.source) (v : E 2) :
    (push h d hd).dxL (j p) (tang j p v) = d.dxL p v :=
  congrArg (fun w : E 2 => w 0) (mfderiv_push h d.coord_mem hp hp' v)

theorem push_dρ (hp : p ∈ j.source) (hp' : p ∈ d.round.source) (v : E 2) :
    (push h d hd).dρ (j p) (tang j p v) = d.dρ p v := by
  have h1 := mfderiv_push h d.round_mem hp hp' v
  have h2 : (push h d hd).round (j p) = d.round p := by
    change d.round (j.symm (j p)) = _
    rw [j.left_inv hp]
  change 2 * inner ℝ ((push h d hd).round (j p) - d.center)
    (dmap (j.symm.trans d.round) (j p) (tang j p v)) =
      2 * inner ℝ (d.round p - d.center) (dmap d.round p v)
  rw [h1, h2]

theorem push_Y (hp : p ∈ j.source) (hp' : p ∈ d.coord.source) :
    (push h d hd).Y (j p) = tang j p (d.Y p) := by
  have h2 : (push h d hd).coord (j p) = d.coord p := by
    change d.coord (j.symm (j p)) = _
    rw [j.left_inv hp]
  have hx := d.coord.map_source hp'
  have h3 : d.coord.symm (d.coord p) = p := d.coord.left_inv hp'
  have h4 := mfderiv_comp (d.coord p) (h.mdiffAt (by rwa [h3]))
    ((chart_mdifferentiable d.coord_mem).mdifferentiableAt_symm hx)
  have h5 : (push h d hd).Y (j p) = tang (j ∘ d.coord.symm) (d.coord p) (e 1) :=
    congrArg (fun x => tang (j ∘ d.coord.symm) x (e 1)) h2
  rw [h5]
  have h6 : tang (j ∘ d.coord.symm) (d.coord p) (e 1) =
      tang j (d.coord.symm (d.coord p)) (d.Y p) := congrArg (fun L => L (e 1)) h4
  rw [h6, h3]

omit [IsManifold (𝓡 2) ∞ S] in
theorem mem_round_source {d : CoordDisk M} (hp : p ∈ d.closedDisk) : p ∈ d.round.source := by
  obtain ⟨x, hx, rfl⟩ := hp
  exact d.round.map_target (d.closedBall_subset hx)

/-- A disk list on an open set is carried to a disk list on the other surface. -/
theorem push_position [IsManifold (𝓡 2) ∞ M] {ι : Type*} [LinearOrder ι] [Finite ι]
    {d : ι → CoordDisk M} (hpos : Position d) (h : IsPatch j)
    (hd : ∀ i, (d i).closedDisk ⊆ j.source) : Position fun i => push h (d i) (hd i) where
  locallyFinite := locallyFinite_of_finite _
  transverse i k hik := by
    rintro _ ⟨hi, hk⟩ v h1 h2
    rw [push_circle] at hi hk
    obtain ⟨p, hp, rfl⟩ := hi
    obtain ⟨q, hq, hpq⟩ := hk
    have hps := hd i (circle_subset _ hp)
    have hqs := hd k (circle_subset _ hq)
    obtain rfl := j.injOn hqs hps hpq
    obtain ⟨u, rfl⟩ := (h.tang_bijective hps).2 v
    rw [push_dρ h _ hps (mem_round_source (circle_subset _ hp))] at h1
    rw [push_dρ h _ hps (mem_round_source (circle_subset _ hq))] at h2
    rw [hpos.transverse i k hik q ⟨hp, hq⟩ u h1 h2, map_zero]
  no_triple i k l hik hkl := by
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨hi, hk⟩, hl⟩
    rw [push_circle] at hi hk hl
    obtain ⟨p, hp, rfl⟩ := hi
    obtain ⟨q, hq, hpq⟩ := hk
    obtain ⟨r, hr, hpr⟩ := hl
    have hps := hd i (circle_subset _ hp)
    obtain rfl := j.injOn (hd k (circle_subset _ hq)) hps hpq
    obtain rfl := j.injOn (hd l (circle_subset _ hr)) hps hpr
    exact (hpos.no_triple i k l hik hkl).subset ⟨⟨hp, hq⟩, hr⟩
  critical i k hik := by
    refine ((hpos.critical i k hik).image j).subset ?_
    rintro _ ⟨⟨hk, hi⟩, v, hv, h1, h2⟩
    rw [push_circle] at hk
    rw [push_closedDisk] at hi
    obtain ⟨p, hp, rfl⟩ := hk
    obtain ⟨q, hq, hpq⟩ := hi
    have hps := hd k (circle_subset _ hp)
    obtain rfl := j.injOn (hd i hq) hps hpq
    obtain ⟨u, rfl⟩ := (h.tang_bijective hps).2 v
    rw [push_dρ h _ hps (mem_round_source (circle_subset _ hp))] at h1
    rw [push_dxL h _ hps ((d i).image_subset hq)] at h2
    exact ⟨q, ⟨⟨hp, hq⟩, u, fun h0 => hv (by rw [h0, map_zero]), h1, h2⟩, rfl⟩
  crossing i k l hik hil hkl := by
    rintro _ ⟨⟨hk, hl⟩, hi⟩
    rw [push_circle] at hk hl
    rw [push_closedDisk] at hi
    obtain ⟨p, hp, rfl⟩ := hk
    obtain ⟨q, hq, hpq⟩ := hl
    obtain ⟨r, hr, hpr⟩ := hi
    have hps := hd k (circle_subset _ hp)
    obtain rfl := j.injOn (hd l (circle_subset _ hq)) hps hpq
    obtain rfl := j.injOn (hd i hr) hps hpr
    rw [push_Y h _ hps ((d k).image_subset (circle_subset _ hp)),
      push_dxL h _ hps ((d i).image_subset hr)]
    exact hpos.crossing i k l hik hil hkl r ⟨⟨hp, hq⟩, hr⟩
  tangency i := by
    refine ((hpos.tangency i).image j).subset ?_
    rintro _ ⟨hi, h1⟩
    rw [push_circle] at hi
    obtain ⟨p, hp, rfl⟩ := hi
    have hps := hd i (circle_subset _ hp)
    rw [push_Y h _ hps ((d i).image_subset (circle_subset _ hp)),
      push_dρ h _ hps (mem_round_source (circle_subset _ hp))] at h1
    exact ⟨p, ⟨hp, h1⟩, rfl⟩

end Disk

section Forms

variable [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) ∞ S] {j : OpenPartialHomeomorph M S} {p : M}
  {F n : M → E 4} {Φ ν : S → E 4}

omit [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) ∞ S] in
/-- The induced metric is carried to the other surface. -/
theorem gam_tang (h : IsPatch j) (hp : p ∈ j.source) (hΦ : Smooth Φ) (he : F =ᶠ[𝓝 p] Φ ∘ j)
    (v w : E 2) : gam Φ (j p) (tang j p v) (tang j p w) = gam F p v w := by
  have h1 := h.dmap_tang hp (hΦ.mdifferentiableAt (j p)) he
  change inner ℝ (dmap Φ (j p) (tang j p v)) (dmap Φ (j p) (tang j p w)) =
    inner ℝ (dmap F p v) (dmap F p w)
  rw [h1, h1]

/-- The second form is carried to the other surface. -/
theorem secondForm_tang (h : IsPatch j) (hp : p ∈ j.source) (hF : Imm F) (hΦ : Imm Φ)
    (he : F =ᶠ[𝓝 p] Φ ∘ j) (v w : E 2) :
    secondForm Φ (j p) (tang j p v) (tang j p w) = secondForm F p v w := by
  set φ := chartAt (E 2) p
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hpφ : p ∈ φ.source := mem_chart_source _ p
  have hs : j p ∈ (j.symm.trans φ).source := by
    refine ⟨j.map_source hp, ?_⟩
    change j.symm (j p) ∈ φ.source
    rwa [j.left_inv hp]
  have h1 : (j.symm.trans φ) (j p) = φ p := by
    change φ (j.symm (j p)) = _
    rw [j.left_inv hp]
  have h2 : ∀ v : E 2, dch (j.symm.trans φ) (j p) (tang j p v) = dch φ p v := fun v =>
    mfderiv_push h hφ hp hpφ v
  rw [secondForm_eq hΦ (h.chart_mem hφ) hs, secondForm_eq hF hφ hpφ, h1, h2, h2]
  refine sform_congr ?_ _ _
  have h3 := (φ.continuousAt_symm (φ.map_source hpφ)).eventually (p := fun q => F q = (Φ ∘ j) q)
    (by rwa [φ.left_inv hpφ])
  filter_upwards [h3] with x hx using hx.symm

theorem crossTest_tang (h : IsPatch j) (hp : p ∈ j.source) (hF : Imm F) (hΦ : Imm Φ)
    (he : F =ᶠ[𝓝 p] Φ ∘ j) (v w : E 2) :
    crossTest Φ (j p) (tang j p v) (tang j p w) = crossTest F p v w := by
  simp only [crossTest, secondForm_tang h hp hF hΦ he]

/-- The boundary conditions are carried to the other surface. -/
theorem push_boundary {ι : Type*} [LinearOrder ι] {d : ι → CoordDisk M} {U : Set M} (h : IsPatch j)
    (hd : ∀ i, (d i).closedDisk ⊆ j.source) (hF : Imm F) (hΦ : Imm Φ) (hU : U ⊆ j.source)
    (he : ∀ p ∈ U, F =ᶠ[𝓝 p] Φ ∘ j ∧ ν (j p) = n p) :
    BoundaryOn Φ ν (fun i => push h (d i) (hd i)) (j '' U) ↔ BoundaryOn F n d U := by
  have hY : ∀ i, ∀ p ∈ (d i).circle, (push h (d i) (hd i)).Y (j p) = tang j p ((d i).Y p) :=
    fun i p hp => push_Y h _ (hd i (circle_subset _ hp)) ((d i).image_subset (circle_subset _ hp))
  have hmem : ∀ i, ∀ p ∈ U, j p ∈ (push h (d i) (hd i)).circle ↔ p ∈ (d i).circle := by
    intro i p hp
    rw [push_circle]
    constructor
    · rintro ⟨q, hq, hpq⟩
      exact j.injOn (hd i (circle_subset _ hq)) (hU hp) hpq ▸ hq
    · exact fun hp => ⟨p, hp, rfl⟩
  constructor
  · intro hb
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro i p ⟨hp, hpU⟩
      have h1 := hb.ne_zero i (j p) ⟨(hmem i p hpU).2 hp, p, hpU, rfl⟩
      simpa only [hY i p hp, secondForm_tang h (hU hpU) hF hΦ (he p hpU).1] using h1
    · rintro i p ⟨hp, hpU⟩
      have h1 := hb.ne_neg i (j p) ⟨(hmem i p hpU).2 hp, p, hpU, rfl⟩
      simpa only [hY i p hp, secondForm_tang h (hU hpU) hF hΦ (he p hpU).1, (he p hpU).2] using h1
    · rintro i k hik p ⟨⟨hp, hp'⟩, hpU⟩
      have h1 := hb.pos i k hik (j p) ⟨⟨(hmem i p hpU).2 hp, (hmem k p hpU).2 hp'⟩, p, hpU, rfl⟩
      simpa only [hY i p hp, secondForm_tang h (hU hpU) hF hΦ (he p hpU).1, (he p hpU).2] using h1
    · rintro i k hik p ⟨⟨hp, hp'⟩, hpU⟩
      have h1 := hb.cross i k hik (j p) ⟨⟨(hmem i p hpU).2 hp, (hmem k p hpU).2 hp'⟩, p, hpU, rfl⟩
      simpa only [hY i p hp, hY k p hp', crossTest_tang h (hU hpU) hF hΦ (he p hpU).1] using h1
  · intro hb
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro i _ ⟨hp, p, hpU, rfl⟩
      have hp := (hmem i p hpU).1 hp
      have h1 := hb.ne_zero i p ⟨hp, hpU⟩
      simpa only [hY i p hp, secondForm_tang h (hU hpU) hF hΦ (he p hpU).1] using h1
    · rintro i _ ⟨hp, p, hpU, rfl⟩
      have hp := (hmem i p hpU).1 hp
      have h1 := hb.ne_neg i p ⟨hp, hpU⟩
      simpa only [hY i p hp, secondForm_tang h (hU hpU) hF hΦ (he p hpU).1, (he p hpU).2] using h1
    · rintro i k hik _ ⟨⟨hp, hp'⟩, p, hpU, rfl⟩
      have hp := (hmem i p hpU).1 hp
      have hp' := (hmem k p hpU).1 hp'
      have h1 := hb.pos i k hik p ⟨⟨hp, hp'⟩, hpU⟩
      simpa only [hY i p hp, secondForm_tang h (hU hpU) hF hΦ (he p hpU).1, (he p hpU).2] using h1
    · rintro i k hik _ ⟨⟨hp, hp'⟩, p, hpU, rfl⟩
      have hp := (hmem i p hpU).1 hp
      have hp' := (hmem k p hpU).1 hp'
      have h1 := hb.cross i k hik p ⟨⟨hp, hp'⟩, hpU⟩
      simpa only [hY i p hp, hY k p hp', crossTest_tang h (hU hpU) hF hΦ (he p hpU).1] using h1

omit [IsManifold (𝓡 2) ∞ M] in
/-- The Hessian of the coordinate `x` of a disk is carried to the other surface. -/
theorem push_hess (h : IsPatch j) {d : CoordDisk M} (hd : d.closedDisk ⊆ j.source) (hF : Smooth F)
    (hΦ : Smooth Φ) (he : ∀ p ∈ j.source, Φ (j p) = F p) (hp : p ∈ d.closedDisk) :
    (push h d hd).hess (gam Φ) (j p) = d.hess (gam F) p := by
  have h2 : (push h d hd).coord (j p) = d.coord p := by
    change d.coord (j.symm (j p)) = _
    rw [j.left_inv (hd hp)]
  have hpc := d.image_subset hp
  have hx : d.coord p ∈ (push h d hd).coord.target := by
    refine ⟨d.coord.map_source hpc, ?_⟩
    change d.coord.symm (d.coord p) ∈ j.source
    rw [d.coord.left_inv hpc]
    exact hd hp
  have h3 : ∀ y ∈ (push h d hd).coord.target,
      (Φ ∘ (push h d hd).coord.symm) =ᶠ[𝓝 y] F ∘ d.coord.symm := by
    intro y hy
    filter_upwards [(push h d hd).coord.open_target.mem_nhds hy] with z hz
    exact he _ hz.2
  rw [CoordDisk.hess, CoordDisk.hess, h2]
  congr 1
  refine christoffel_congr ?_ 0 1 1
  filter_upwards [(push h d hd).coord.open_target.mem_nhds hx] with y hy
  ext a b
  rw [Oblique.tenMat_gam hΦ (push h d hd).coord_mem hy, Oblique.tenMat_gam hF d.coord_mem hy.1,
    pdv_congr (h3 y hy), pdv_congr (h3 y hy)]

omit [IsManifold (𝓡 2) ∞ M] in
/-- The tensor `c dx²` of a disk is carried to the other surface. -/
theorem push_sq (h : IsPatch j) {d : CoordDisk M} (hd : d.closedDisk ⊆ j.source) (c : S → ℝ)
    (c' : M → ℝ) (hc : c (j p) = c' p) (hp : p ∈ j.source) (h0 : p ∉ d.carrier → c' p = 0)
    (v w : E 2) : (push h d hd).sq c (j p) (tang j p v) (tang j p w) = d.sq c' p v w := by
  change c (j p) * ((push h d hd).dxL (j p) (tang j p v) * (push h d hd).dxL (j p) (tang j p w)) =
    c' p * (d.dxL p v * d.dxL p w)
  rw [hc]
  by_cases hp' : p ∈ d.carrier
  · have hpc := d.image_subset (d.carrier_subset hp')
    rw [push_dxL h hd hp hpc, push_dxL h hd hp hpc]
  · rw [h0 hp', zero_mul, zero_mul]

end Forms

end SurfaceEmbedding.OpenStep
