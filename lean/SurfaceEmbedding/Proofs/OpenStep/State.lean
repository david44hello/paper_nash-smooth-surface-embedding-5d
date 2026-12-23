-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.OpenStep.Cutoff

@[expose] public section

/-!
# The state after a cut-off change

Where the cutoff is one, the new map is the corrected map of the auxiliary surface. Off the support of the
cutoff it is the old map. In the compact set between, the conditions are assumed. We glue the normals and
collect the second form, the boundary conditions and the metric.
-/

namespace SurfaceEmbedding.OpenStep

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [TopologicalSpace S]
  [ChartedSpace (E 2) S]

section Boundary

variable {ι κ : Type*} {F F' n n' : M → E 4} {d : ι → CoordDisk M}
  {U : Set M}

theorem boundary_mono {U' : Set M} (h : BoundaryOn F n d U) (hU : U' ⊆ U) : BoundaryOn F n d U' :=
  ⟨fun i p hp => h.ne_zero i p ⟨hp.1, hU hp.2⟩, fun i p hp => h.ne_neg i p ⟨hp.1, hU hp.2⟩,
    fun i k hik p hp => h.pos i k hik p ⟨hp.1, hU hp.2⟩,
    fun i k hik p hp => h.cross i k hik p ⟨hp.1, hU hp.2⟩⟩

theorem boundary_of_points (h : ∀ p ∈ U, BoundaryOn F n d {p}) : BoundaryOn F n d U :=
  ⟨fun i p hp => (h p hp.2).ne_zero i p ⟨hp.1, rfl⟩, fun i p hp => (h p hp.2).ne_neg i p ⟨hp.1, rfl⟩,
    fun i k hik p hp => (h p hp.2).pos i k hik p ⟨hp.1, rfl⟩,
    fun i k hik p hp => (h p hp.2).cross i k hik p ⟨hp.1, rfl⟩⟩

theorem boundary_congr (h : BoundaryOn F n d U) (he : ∀ p ∈ U, F' =ᶠ[𝓝 p] F ∧ n' p = n p) :
    BoundaryOn F' n' d U := by
  refine ⟨fun i p hp => ?_, fun i p hp => ?_, fun i k hik p hp => ?_, fun i k hik p hp => ?_⟩
  · rw [secondForm_congr (he p hp.2).1]
    exact h.ne_zero i p hp
  · rw [secondForm_congr (he p hp.2).1, (he p hp.2).2]
    exact h.ne_neg i p hp
  · rw [secondForm_congr (he p hp.2).1, (he p hp.2).2]
    exact h.pos i k hik p hp
  · have h1 := h.cross i k hik p hp
    simpa only [crossTest, secondForm_congr (he p hp.2).1] using h1

/-- The conditions pass to a subfamily. -/
theorem boundary_comp (h : BoundaryOn F n d U) {σ : κ → ι} (hσ : Function.Injective σ) :
    BoundaryOn F n (fun i => d (σ i)) U :=
  ⟨fun i => h.ne_zero (σ i), fun i => h.ne_neg (σ i), fun i k hik => h.pos (σ i) (σ k) (hσ.ne hik),
    fun i k hik => h.cross (σ i) (σ k) (hσ.ne hik)⟩

/-- The conditions on the disks that meet the set are enough. -/
theorem boundary_of_cover {σ : κ → ι} (h : BoundaryOn F n (fun i => d (σ i)) U)
    (hσ : ∀ i, ((d i).circle ∩ U).Nonempty → ∃ k, σ k = i) : BoundaryOn F n d U := by
  refine ⟨fun i p hp => ?_, fun i p hp => ?_, fun i k hik p hp => ?_, fun i k hik p hp => ?_⟩
  · obtain ⟨a, rfl⟩ := hσ i ⟨p, hp⟩
    exact h.ne_zero a p hp
  · obtain ⟨a, rfl⟩ := hσ i ⟨p, hp⟩
    exact h.ne_neg a p hp
  · obtain ⟨a, rfl⟩ := hσ i ⟨p, hp.1.1, hp.2⟩
    obtain ⟨b, rfl⟩ := hσ k ⟨p, hp.1.2, hp.2⟩
    exact h.pos a b (fun hab => hik (by rw [hab])) p hp
  · obtain ⟨a, rfl⟩ := hσ i ⟨p, hp.1.1, hp.2⟩
    obtain ⟨b, rfl⟩ := hσ k ⟨p, hp.1.2, hp.2⟩
    exact h.cross a b (fun hab => hik (by rw [hab])) p hp

/-- The conditions only concern the points of the circles. -/
theorem boundary_univ (h : BoundaryOn F n d U) (hU : ∀ i, (d i).circle ⊆ U) :
    BoundaryOn F n d univ :=
  ⟨fun i p hp => h.ne_zero i p ⟨hp.1, hU i hp.1⟩, fun i p hp => h.ne_neg i p ⟨hp.1, hU i hp.1⟩,
    fun i k hik p hp => h.pos i k hik p ⟨hp.1, hU i hp.1.1⟩,
    fun i k hik p hp => h.cross i k hik p ⟨hp.1, hU i hp.1.1⟩⟩

end Boundary

section Normal

variable [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) ∞ S] {j : OpenPartialHomeomorph M S} {p : M}
  {G n : M → E 4} {g ν : S → E 4}

/-- The normal plane is carried to the other surface. -/
theorem normalSpace_tang (h : IsPatch j) (hp : p ∈ j.source) (hg : Smooth g) (he : G =ᶠ[𝓝 p] g ∘ j) :
    normalSpace g (j p) = normalSpace G p := by
  have h1 := h.dmap_tang hp (hg.mdifferentiableAt (j p)) he
  rw [normalSpace, normalSpace]
  congr 1
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨u, rfl⟩ := (h.tang_bijective hp).2 v
    exact ⟨u, (h1 u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨tang j p u, h1 u⟩

theorem transport_tang (h : IsPatch j) (hp : p ∈ j.source) (hg : Smooth g) (he : G =ᶠ[𝓝 p] g ∘ j)
    (hn : ν (j p) = n p) : transport g ν (j p) = transport G n p := by
  simp only [transport, normalSpace_tang h hp hg he, hn]

omit [IsManifold (𝓡 2) ∞ M] in
theorem proj_ne_zero_of_norm (h : ‖transport G n p‖ = 1) :
    (normalSpace G p).starProjection (n p) ≠ 0 := by
  intro h0
  rw [transport, h0, smul_zero, norm_zero] at h
  exact zero_ne_one h

end Normal

/-- The setting of a step: the old map, its copy on the auxiliary surface, the cutoff and the regions. -/
structure Setup (j : OpenPartialHomeomorph M S) (F n : M → E 4) (Φ ν : S → E 4) (χ : M → ℝ)
    (K₁ K₂ U₀ : Set M) (d : ℕ → CoordDisk M) : Prop where
  patch : IsPatch j
  imm : Imm F
  normal : IsUnitNormalOn F n univ
  nonzero : NonzeroOn F univ
  boundary : BoundaryOn F n d univ
  locallyFinite : LocallyFinite fun i => (d i).closedDisk
  imm' : Imm Φ
  agree : ∀ p ∈ j.source, Φ (j p) = F p ∧ ν (j p) = n p
  smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ χ
  mem_Icc : ∀ p, χ p ∈ Icc (0 : ℝ) 1
  one : ∀ p ∈ K₁, χ p = 1
  zero : ∀ p ∉ K₂, χ p = 0
  isCompact : IsCompact K₂
  subset : K₁ ⊆ K₂
  subset_source : K₂ ⊆ j.source
  isOpen : IsOpen U₀
  disk_subset : (d 0).closedDisk ⊆ U₀
  closure_subset : closure U₀ ⊆ interior K₁

/-- The new normal: the one of the auxiliary surface near the disk, the transported one farther out. -/
noncomputable def newNormal (j : M → S) (K₁ : Set M) (G n : M → E 4) (μ : S → E 4) (p : M) : E 4 :=
  open Classical in if p ∈ interior K₁ then μ (j p) else transport G n p

omit [TopologicalSpace S] [ChartedSpace (E 2) S] in
theorem newNormal_inner {j : M → S} {K₁ : Set M} {G n : M → E 4} {μ : S → E 4} {p : M}
    (hp : p ∈ interior K₁) : newNormal j K₁ G n μ p = μ (j p) := ite_eq_left hp

namespace Setup

variable {j : OpenPartialHomeomorph M S} {F n : M → E 4} {Φ ν : S → E 4} {χ : M → ℝ}
  {K₁ K₂ U₀ : Set M} {d : ℕ → CoordDisk M} (H : Setup j F n Φ ν χ K₁ K₂ U₀ d) {g μ : S → E 4} {p : M}

include H

theorem interior_subset_source : interior K₁ ⊆ j.source :=
  interior_subset.trans (H.subset.trans H.subset_source)

/-- Where the cutoff is one the new map is the map of the auxiliary surface. -/
theorem blend_inner (hp : p ∈ interior K₁) : blend χ j F g =ᶠ[𝓝 p] g ∘ j := by
  filter_upwards [isOpen_interior.mem_nhds hp] with q hq
  exact blend_of_one (H.one q (interior_subset hq))

/-- Off the support of the cutoff the new map is the old map. -/
theorem blend_outer [T2Space M] (hp : p ∉ K₂) : blend χ j F g =ᶠ[𝓝 p] F := by
  filter_upwards [H.isCompact.isClosed.isOpen_compl.mem_nhds hp] with q hq
  exact blend_of_zero (H.zero q hq)

theorem smooth_blend [T2Space M] (hg : Smooth g) : Smooth (blend χ j F g) :=
  OpenStep.smooth_blend H.patch H.smooth H.isCompact H.subset_source H.zero H.imm.1 hg

variable [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) ∞ S]

/-- Off a neighbourhood of the disk the new normal is the transported normal. -/
theorem newNormal_eq (hg : Smooth g) (ht : ∀ s ∉ j '' U₀, μ s = transport g ν s) (hp : p ∉ U₀) :
    newNormal j K₁ (blend χ j F g) n μ p = transport (blend χ j F g) n p := by
  rw [newNormal]
  split_ifs with h
  · have hps := H.interior_subset_source h
    have h1 : j p ∉ j '' U₀ := by
      rintro ⟨q, hq, hqp⟩
      have hqs : q ∈ j.source := H.interior_subset_source (H.closure_subset (subset_closure hq))
      exact hp (j.injOn hqs hps hqp ▸ hq)
    rw [ht _ h1, transport_tang H.patch hps hg (H.blend_inner h) (H.agree p hps).2]
  · rfl

omit [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) ∞ S] in
theorem newNormal_outer [T2Space M] (hp : p ∉ K₂) :
    newNormal j K₁ (blend χ j F g) n μ p = n p := by
  have h1 : p ∉ interior K₁ := fun h => hp (H.subset (interior_subset h))
  rw [newNormal, ite_eq_right h1, transport_congr (H.blend_outer hp)]
  exact transport_self (H.normal.1.2 p (mem_univ _)) (H.normal.2 p (mem_univ _))

/-- The new normal is a smooth unit normal of the new map. -/
theorem isUnitNormalOn_newNormal [T2Space M] (hg : Imm g) (hμ : IsUnitNormalOn g μ univ)
    (ht : ∀ s ∉ j '' U₀, μ s = transport g ν s) (hG : Imm (blend χ j F g))
    (hV : ∀ p ∈ K₂ \ interior K₁, (normalSpace (blend χ j F g) p).starProjection (n p) ≠ 0) :
    IsUnitNormalOn (blend χ j F g) (newNormal j K₁ (blend χ j F g) n μ) univ := by
  set G := blend χ j F g with hGdef
  have hU : IsOpen (closure U₀)ᶜ := isClosed_closure.isOpen_compl
  have heq : ∀ p ∈ (closure U₀)ᶜ, newNormal j K₁ G n μ p = transport G n p := fun p hp =>
    H.newNormal_eq hg.1 ht fun h => hp (subset_closure h)
  have h1 : IsUnitNormalOn G (transport G n) (closure U₀)ᶜ := by
    refine isUnitNormalOn_transport hG hU (H.normal.1.1.mono (subset_univ _)) fun p hp => ?_
    by_cases hp1 : p ∈ interior K₁
    · refine proj_ne_zero_of_norm ?_
      rw [← heq p hp, newNormal_inner hp1]
      exact hμ.2 _ (mem_univ _)
    · by_cases hp2 : p ∈ K₂
      · exact hV p ⟨hp2, hp1⟩
      · refine proj_ne_zero_of_norm ?_
        rw [← heq p hp, H.newNormal_outer hp2]
        exact H.normal.2 _ (mem_univ _)
  have hcov : ∀ p, p ∈ interior K₁ ∨ p ∈ (closure U₀)ᶜ := fun p => by
    by_cases hp : p ∈ closure U₀
    · exact Or.inl (H.closure_subset hp)
    · exact Or.inr hp
  refine ⟨⟨fun p _ => ContMDiffAt.contMDiffWithinAt ?_, fun p _ v => ?_⟩, fun p _ => ?_⟩
  · rcases hcov p with hp | hp
    · have h2 : ContMDiffAt (𝓡 2) (𝓡 4) ∞ (μ ∘ j) p :=
        ContMDiffAt.comp p (hμ.1.1.contMDiffAt univ_mem)
          (H.patch.contMDiffAt (H.interior_subset_source hp))
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_interior.mem_nhds hp] with q hq using newNormal_inner hq
    · refine (h1.1.1.contMDiffAt (hU.mem_nhds hp)).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hp] with q hq using heq q hq
  · rcases hcov p with hp | hp
    · rw [newNormal_inner hp]
      have h2 : dmap g (j p) (tang j p v) = dmap G p v :=
        H.patch.dmap_tang (H.interior_subset_source hp) (hg.1.mdifferentiableAt _) (H.blend_inner hp) v
      exact (congrArg (fun w => inner ℝ w (μ (j p))) h2).symm.trans (hμ.1.2 _ (mem_univ _) _)
    · rw [heq p hp]
      exact h1.1.2 p hp v
  · rcases hcov p with hp | hp
    · rw [newNormal_inner hp]
      exact hμ.2 _ (mem_univ _)
    · rw [heq p hp]
      exact h1.2 p hp

/-- The second form of the new map is nowhere zero. -/
theorem nonzero_blend [T2Space M] (hg : Imm g) (hgn : NonzeroOn g univ) (hG : Imm (blend χ j F g))
    (hV : ∀ p ∈ K₂ \ interior K₁, ∃ v w, secondForm (blend χ j F g) p v w ≠ 0) :
    NonzeroOn (blend χ j F g) univ := by
  intro p _
  by_cases hp1 : p ∈ interior K₁
  · have hps := H.interior_subset_source hp1
    obtain ⟨v, w, h1⟩ := hgn (j p) (mem_univ _)
    obtain ⟨v, rfl⟩ := (H.patch.tang_bijective hps).2 v
    obtain ⟨w, rfl⟩ := (H.patch.tang_bijective hps).2 w
    exact ⟨v, w, by rwa [secondForm_tang H.patch hps hG hg (H.blend_inner hp1)] at h1⟩
  · by_cases hp2 : p ∈ K₂
    · exact hV p ⟨hp2, hp1⟩
    · obtain ⟨v, w, h1⟩ := H.nonzero p (mem_univ _)
      exact ⟨v, w, by rwa [secondForm_congr (H.blend_outer hp2)]⟩

/-- The boundary conditions of the new map for the later disks. -/
theorem boundary_blend [T2Space M] (hg : Imm g) (hG : Imm (blend χ j F g)) {N : ℕ} {σ : Fin N → ℕ}
    (hd : ∀ m, (d (σ m + 1)).closedDisk ⊆ j.source)
    (hσ : ∀ i, ((d (i + 1)).closedDisk ∩ K₂).Nonempty → ∃ m, σ m = i)
    (hb : BoundaryOn g μ (fun m => push H.patch (d (σ m + 1)) (hd m)) univ)
    (hV : ∀ p ∈ K₂ \ interior K₁, BoundaryOn (blend χ j F g) (transport (blend χ j F g) n) d {p}) :
    BoundaryOn (blend χ j F g) (newNormal j K₁ (blend χ j F g) n μ) (fun i => d (i + 1)) univ := by
  have h1 : BoundaryOn (blend χ j F g) (newNormal j K₁ (blend χ j F g) n μ) (fun i => d (i + 1))
      (interior K₁) := by
    refine boundary_of_cover (σ := σ) ?_ fun i ⟨p, hp, hp'⟩ =>
      hσ i ⟨p, circle_subset _ hp, H.subset (interior_subset hp')⟩
    refine (push_boundary H.patch hd hG hg H.interior_subset_source fun p hp =>
      ⟨H.blend_inner hp, (newNormal_inner hp).symm⟩).1 (boundary_mono hb (subset_univ _))
  refine boundary_of_points fun p _ => ?_
  by_cases hp1 : p ∈ interior K₁
  · exact boundary_mono h1 (singleton_subset_iff.2 hp1)
  · by_cases hp2 : p ∈ K₂
    · refine boundary_congr (boundary_comp (hV p ⟨hp2, hp1⟩) (add_left_injective 1)) ?_
      rintro q rfl
      exact ⟨EventuallyEq.rfl, ite_eq_right hp1⟩
    · refine boundary_congr (boundary_comp (boundary_mono H.boundary (subset_univ {p}))
        (add_left_injective 1)) ?_
      rintro q rfl
      exact ⟨H.blend_outer hp2, H.newNormal_outer hp2⟩

omit [IsManifold (𝓡 2) ∞ M] in
/-- Off the collar the metric is corrected exactly. -/
theorem metric_blend [T2Space M] (hd : (d 0).closedDisk ⊆ j.source) {a : M → ℝ} {a' : S → ℝ}
    (ha' : ∀ p ∈ j.source, a' (j p) = a p) (ha : ∀ p ∉ (d 0).carrier, a p = 0) (hg : Smooth g)
    (hm : gam g = gam Φ + (push H.patch (d 0) hd).sq fun s => a' s ^ 2)
    (hp : p ∉ K₂ \ interior K₁) :
    gam (blend χ j F g) p = (gam F + (d 0).sq fun p => a p ^ 2) p := by
  have h0 : p ∉ (d 0).carrier → a p ^ 2 = 0 := fun h => by rw [ha p h, sq, zero_mul]
  by_cases hp1 : p ∈ interior K₁
  · have hps := H.interior_subset_source hp1
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    have he : F =ᶠ[𝓝 p] Φ ∘ j := by
      filter_upwards [j.open_source.mem_nhds hps] with q hq using (H.agree q hq).1.symm
    have h1 := gam_tang H.patch hps hg (H.blend_inner (g := g) hp1) v w
    have h2 := gam_tang H.patch hps H.imm'.1 he v w
    have h3 := push_sq H.patch hd (fun s => a' s ^ 2) (fun p => a p ^ 2)
      (by rw [ha' p hps]) hps h0 v w
    refine h1.symm.trans ?_
    rw [hm]
    exact congrArg₂ (· + ·) h2 h3
  · have hp2 : p ∉ K₂ := fun h => hp ⟨h, hp1⟩
    have h1 : p ∉ (d 0).carrier := fun h => hp2 (H.subset (interior_subset
      (H.closure_subset (subset_closure (H.disk_subset ((d 0).carrier_subset h))))))
    have h2 : dmap (blend χ j F g) p = dmap F p := (H.blend_outer hp2).mfderiv_eq
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    have h3 : gam (blend χ j F g) p v w = gam F p v w := by
      rw [gam_apply, gam_apply, h2]
    have h4 : ((d 0).sq fun p => a p ^ 2) p v w = 0 := by
      change a p ^ 2 * _ = 0
      rw [h0 h1, zero_mul]
    refine h3.trans ?_
    change _ = gam F p v w + ((d 0).sq fun p => a p ^ 2) p v w
    rw [h4, add_zero]

end Setup

end SurfaceEmbedding.OpenStep
