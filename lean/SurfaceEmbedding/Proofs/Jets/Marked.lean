-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Jets.Normal

@[expose] public section

/-!
# The fields `Y` along the circles, and the marked points

The marked points are the crossings of two circles and the points where a field `Y` is tangent to its
own circle. They form a closed set with finitely many points in every compact set.
-/

namespace SurfaceEmbedding.Jets

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

section Disk

variable (d : CoordDisk M)

/-- The function in the round chart that vanishes on the circle. -/
noncomputable def circFun (x : E 2) : ℝ := ‖x - d.center‖ ^ 2 - d.radius ^ 2

theorem contDiff_circFun : ContDiff ℝ ∞ (circFun d) :=
  ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const

theorem fderiv_circFun (x v : E 2) : fderiv ℝ (circFun d) x v = 2 * inner ℝ (x - d.center) v := by
  have h1 : HasFDerivAt (fun x : E 2 => x - d.center) (ContinuousLinearMap.id ℝ (E 2)) x :=
    (hasFDerivAt_id x).sub_const _
  have h2 := (h1.norm_sq.sub_const (d.radius ^ 2)).fderiv
  change fderiv ℝ (fun x => ‖x - d.center‖ ^ 2 - d.radius ^ 2) x v = _
  rw [h2]
  simp [inner_sub_left]

theorem dρ_eq (p : M) (v : E 2) :
    d.dρ p v = fderiv ℝ (circFun d) (d.round p) (dch d.round p v) := (fderiv_circFun d _ _).symm

theorem circle_subset_closedDisk : d.circle ⊆ d.closedDisk :=
  image_mono Metric.sphere_subset_closedBall

theorem closedDisk_subset_round : d.closedDisk ⊆ d.round.source := by
  rintro _ ⟨x, hx, rfl⟩
  exact d.round.map_target (d.closedBall_subset hx)

theorem closedDisk_subset_coord : d.closedDisk ⊆ d.coord.source := d.image_subset

theorem mem_circle_iff {p : M} (hp : p ∈ d.round.source) :
    p ∈ d.circle ↔ circFun d (d.round p) = 0 := by
  have h1 : circFun d (d.round p) = 0 ↔ d.round p ∈ Metric.sphere d.center d.radius := by
    rw [circFun, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) d.radius_pos.le, Metric.mem_sphere,
      dist_eq_norm]
  rw [h1]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [d.round.right_inv (d.closedBall_subset (Metric.sphere_subset_closedBall hx))]
  · exact fun h => ⟨_, h, d.round.left_inv hp⟩

theorem isCompact_circle : IsCompact d.circle :=
  (isCompact_sphere d.center d.radius).image_of_continuousOn
    (d.round.continuousOn_symm.mono (Metric.sphere_subset_closedBall.trans d.closedBall_subset))

theorem nonempty_closedDisk : d.closedDisk.Nonempty :=
  ⟨_, _, Metric.mem_closedBall_self d.radius_pos.le, rfl⟩

variable {d} {ψ : OpenPartialHomeomorph M (E 2)} {p : M}

/-- The field `Y` read in a chart is a column of the change of coordinates. -/
theorem dch_Y (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ d.coord.source)
    (hp' : p ∈ ψ.source) :
    dch ψ p (d.Y p) = fderiv ℝ (ψ ∘ d.coord.symm) (d.coord p) (e 1) := by
  have hx : d.coord p ∈ d.coord.target := d.coord.map_source hp
  have hq : d.coord.symm (d.coord p) = p := d.coord.left_inv hp
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) ψ (d.coord.symm (d.coord p)) :=
    (chart_mdifferentiable hψ).mdifferentiableAt (by rwa [hq])
  have h2 := mfderiv_comp (d.coord p) h1 ((chart_mdifferentiable d.coord_mem).mdifferentiableAt_symm hx)
  rw [mfderiv_eq_fderiv] at h2
  have h3 : dch ψ p = dch ψ (d.coord.symm (d.coord p)) := by rw [hq]
  rw [h3]
  exact (congrArg (fun L => L (e 1)) h2).symm

theorem continuousAt_dch_Y (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ d.coord.source)
    (hp' : p ∈ ψ.source) : ContinuousAt (fun q => dch ψ q (d.Y q)) p := by
  have h1 : (fun q => dch ψ q (d.Y q)) =ᶠ[𝓝 p]
      fun q => fderiv ℝ (ψ ∘ d.coord.symm) (d.coord q) (e 1) := by
    filter_upwards [d.coord.open_source.mem_nhds hp, ψ.open_source.mem_nhds hp'] with q hq hq'
      using dch_Y hψ hq hq'
  refine ContinuousAt.congr_of_eventuallyEq ?_ h1
  have hτ : ContDiffAt ℝ ∞ (ψ ∘ d.coord.symm) (d.coord p) := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _ (contMDiffAt_of_mem_maximalAtlas hψ ?_)
      (contMDiffAt_symm_of_mem_maximalAtlas d.coord_mem (d.coord.map_source hp)))
    rwa [d.coord.left_inv hp]
  exact ((contDiffAt_fderiv hτ).continuousAt.comp (d.coord.continuousAt hp)).clm_apply
    continuousAt_const

theorem Y_ne_zero (hp : p ∈ d.coord.source) : d.Y p ≠ 0 := by
  intro h0
  have h1 : (mfderiv (𝓡 2) (𝓡 2) d.coord.symm (d.coord p) (e 1) : E 2) = 0 := h0
  have h2 := (chart_mdifferentiable d.coord_mem).symm.mfderiv_injective (d.coord.map_source hp)
    (h1.trans (map_zero (mfderiv (𝓡 2) (𝓡 2) d.coord.symm (d.coord p))).symm)
  have h3 : (e 1 : E 2) 1 = (0 : E 2) 1 := congrArg (fun v : E 2 => v 1) h2
  simp [e] at h3

theorem dch_Y_ne_zero (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ d.coord.source)
    (hp' : p ∈ ψ.source) : dch ψ p (d.Y p) ≠ 0 := fun h =>
  Y_ne_zero hp ((dch_bijective hψ hp').1 (h.trans (map_zero _).symm))

end Disk

section Marked

variable {ι : Type*} (d : ι → CoordDisk M)

/-- The marked points of one circle. -/
def markedOn (i : ι) : Set M :=
  {p ∈ (d i).circle | (d i).dρ p ((d i).Y p) = 0} ∪ ⋃ j ∈ {j | j ≠ i}, (d i).circle ∩ (d j).circle

/-- All marked points. -/
def marked : Set M := ⋃ i, markedOn d i

variable {d}

theorem markedOn_subset (i : ι) : markedOn d i ⊆ (d i).circle := by
  rintro p (hp | hp)
  · exact hp.1
  · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hp
    exact hj.1

theorem crossing_mem_marked {i j : ι} (hij : i ≠ j) {p : M} (hi : p ∈ (d i).circle)
    (hj : p ∈ (d j).circle) : p ∈ marked d :=
  mem_iUnion.2 ⟨i, Or.inr (mem_biUnion (x := j) hij.symm ⟨hi, hj⟩)⟩

theorem dρ_ne_zero {i : ι} {p : M} (hi : p ∈ (d i).circle) (hp : p ∉ marked d) :
    (d i).dρ p ((d i).Y p) ≠ 0 := fun h => hp (mem_iUnion.2 ⟨i, Or.inl ⟨hi, h⟩⟩)

/-- A crossing of two transverse circles is isolated. -/
theorem isolated_crossing [IsManifold (𝓡 2) ∞ M] {d₁ d₂ : CoordDisk M} {p : M} (h1 : p ∈ d₁.circle)
    (h2 : p ∈ d₂.circle) (ht : ∀ v : E 2, d₁.dρ p v = 0 → d₂.dρ p v = 0 → v = 0) :
    ∀ᶠ q in 𝓝 p, q ∈ d₁.circle ∩ d₂.circle → q = p := by
  have s1 := closedDisk_subset_round d₁ (circle_subset_closedDisk d₁ h1)
  have s2 := closedDisk_subset_round d₂ (circle_subset_closedDisk d₂ h2)
  set ψ := d₁.round with hψ
  have hx : ψ p ∈ ψ.target := ψ.map_source s1
  have hinv : ψ.symm (ψ p) = p := ψ.left_inv s1
  have hτ : ContDiffAt ℝ ∞ (d₂.round ∘ ψ.symm) (ψ p) :=
    contDiffAt_chart_change d₂.round_mem d₁.round_mem hx (by rwa [hinv])
  have hval : (d₂.round ∘ ψ.symm) (ψ p) = d₂.round p := by simp [hinv]
  set f : E 2 → ℝ × ℝ := fun x => (circFun d₁ x, circFun d₂ ((d₂.round ∘ ψ.symm) x)) with hf
  have c1 : DifferentiableAt ℝ (circFun d₁) (ψ p) :=
    (contDiff_circFun d₁).contDiffAt.differentiableAt (by simp)
  have c2 : DifferentiableAt ℝ (circFun d₂) ((d₂.round ∘ ψ.symm) (ψ p)) :=
    (contDiff_circFun d₂).contDiffAt.differentiableAt (by simp)
  have hd : HasFDerivAt f ((fderiv ℝ (circFun d₁) (ψ p)).prod
      ((fderiv ℝ (circFun d₂) ((d₂.round ∘ ψ.symm) (ψ p))).comp
        (fderiv ℝ (d₂.round ∘ ψ.symm) (ψ p)))) (ψ p) :=
    c1.hasFDerivAt.prodMk (c2.hasFDerivAt.comp _ (hτ.differentiableAt (by simp)).hasFDerivAt)
  have hinj : Function.Injective ((fderiv ℝ (circFun d₁) (ψ p)).prod
      ((fderiv ℝ (circFun d₂) ((d₂.round ∘ ψ.symm) (ψ p))).comp
        (fderiv ℝ (d₂.round ∘ ψ.symm) (ψ p)))) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨v', rfl⟩ := (dch_bijective d₁.round_mem s1).2 v
    have e1 : fderiv ℝ (circFun d₁) (ψ p) (dch ψ p v') = 0 := congrArg Prod.fst hv
    have e2 : fderiv ℝ (circFun d₂) ((d₂.round ∘ ψ.symm) (ψ p))
        (fderiv ℝ (d₂.round ∘ ψ.symm) (ψ p) (dch ψ p v')) = 0 := congrArg Prod.snd hv
    have e3 : fderiv ℝ (d₂.round ∘ ψ.symm) (ψ p) (dch ψ p v') = dch d₂.round p v' := by
      have h3 : d₂.round =ᶠ[𝓝 p] (d₂.round ∘ ψ.symm) ∘ ψ := by
        filter_upwards [ψ.open_source.mem_nhds s1] with q hq
        simp [ψ.left_inv hq]
      have h4 : MDifferentiableAt (𝓡 2) (𝓡 2) (d₂.round ∘ ψ.symm) (ψ p) :=
        (hτ.differentiableAt (by simp)).mdifferentiableAt
      have h5 := mfderiv_comp p h4 ((chart_mdifferentiable d₁.round_mem).mdifferentiableAt s1)
      rw [mfderiv_eq_fderiv] at h5
      rw [dch, dch, h3.mfderiv_eq, h5]
      rfl
    rw [e3, hval] at e2
    rw [ht v' ((dρ_eq d₁ p v').trans e1) ((dρ_eq d₂ p v').trans e2), map_zero]
  obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith
    ((fderiv ℝ (circFun d₁) (ψ p)).prod ((fderiv ℝ (circFun d₂) ((d₂.round ∘ ψ.symm) (ψ p))).comp
        (fderiv ℝ (d₂.round ∘ ψ.symm) (ψ p)))).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
  have h3 := hd.eventually_ne (c := 0) ⟨C, hC⟩
  rw [eventually_nhdsWithin_iff] at h3
  filter_upwards [(ψ.continuousAt s1).eventually h3, ψ.open_source.mem_nhds s1,
    d₂.round.open_source.mem_nhds s2] with q hq q1 q2 hqc
  by_contra hne
  refine hq (fun h => hne (ψ.injOn q1 s1 h)) ?_
  have e1 := (mem_circle_iff d₁ q1).1 hqc.1
  have e2 := (mem_circle_iff d₂ q2).1 hqc.2
  have e4 : (d₂.round ∘ ψ.symm) (ψ q) = d₂.round q := by simp [ψ.left_inv q1]
  simp only [hf, e4, e2]
  rw [e1]
  rfl

/-- A compact set of isolated points is finite. -/
theorem finite_of_isolated {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    (h : ∀ p ∈ S, ∀ᶠ q in 𝓝 p, q ∈ S → q = p) : S.Finite := by
  obtain ⟨t, ht⟩ := hS.elim_nhds_subcover' (fun p _ => {q | q ∈ S → q = p}) h
  refine (t.finite_toSet.image Subtype.val).subset fun q hq => ?_
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (ht hq)
  have hqp' : q ∈ S → q = p := hqp
  exact ⟨p, hp, (hqp' hq).symm⟩

variable [IsManifold (𝓡 2) ∞ M] [LinearOrder ι]

theorem finite_markedOn [T2Space M] (hd : Position d) (i : ι) : (markedOn d i).Finite := by
  refine (hd.tangency i).union ?_
  have h1 : {j | ((d j).closedDisk ∩ (d i).circle).Nonempty}.Finite :=
    hd.locallyFinite.finite_nonempty_inter_compact (isCompact_circle _)
  refine (h1.biUnion (t := fun j => ⋃ _ : j ≠ i, (d i).circle ∩ (d j).circle) fun j _ => ?_).subset ?_
  · refine finite_iUnion fun hji => ?_
    refine finite_of_isolated ((isCompact_circle _).inter (isCompact_circle _)) fun p hp => ?_
    exact isolated_crossing hp.1 hp.2 (hd.transverse i j hji.symm p hp)
  · intro p hp
    obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 hp
    exact mem_biUnion (x := j) ⟨p, circle_subset_closedDisk _ hpj.2, hpj.1⟩ (mem_iUnion.2 ⟨hj, hpj⟩)

/-- A compact set contains finitely many marked points. -/
theorem finite_marked_inter [T2Space M] (hd : Position d) {C : Set M} (hC : IsCompact C) :
    (marked d ∩ C).Finite := by
  refine ((hd.locallyFinite.finite_nonempty_inter_compact hC).biUnion
    fun i _ => finite_markedOn hd i).subset ?_
  rintro p ⟨hp, hpC⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  exact mem_biUnion (x := i) ⟨p, circle_subset_closedDisk _ (markedOn_subset i hi), hpC⟩ hi

theorem isClosed_of_subset_marked [T2Space M] [LocallyCompactSpace M] (hd : Position d) {S : Set M}
    (hS : S ⊆ marked d) : IsClosed S := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
  obtain ⟨C, hC, hpC⟩ := exists_compact_mem_nhds p
  have h1 : (S ∩ C).Finite := (finite_marked_inter hd hC).subset (inter_subset_inter_left _ hS)
  filter_upwards [hpC, h1.isClosed.isOpen_compl.mem_nhds fun h => hp h.1] with q hq hq' hqS
  exact hq' ⟨hqS, hq⟩

theorem locallyFinite_marked [T2Space M] [LocallyCompactSpace M] (hd : Position d) {S : Set M}
    (hS : S ⊆ marked d) : LocallyFinite fun q : S => ({(q : M)} : Set M) := by
  intro p
  obtain ⟨C, hC, hpC⟩ := exists_compact_mem_nhds p
  refine ⟨C, hpC, ?_⟩
  refine ((finite_marked_inter hd hC).preimage Subtype.val_injective.injOn).subset ?_
  rintro q ⟨x, hx, hxC⟩
  rw [mem_singleton_iff] at hx
  exact ⟨hS q.2, hx ▸ hxC⟩

omit [IsManifold (𝓡 2) ∞ M] in
theorem locallyFinite_circle (hd : Position d) : LocallyFinite fun i => (d i).circle :=
  hd.locallyFinite.subset fun i => circle_subset_closedDisk (d i)

omit [IsManifold (𝓡 2) ∞ M] in
theorem countable_index [SigmaCompactSpace M] (hd : Position d) : Countable ι :=
  countable_univ_iff.1 (hd.locallyFinite.countable_univ fun i => nonempty_closedDisk (d i))

theorem isClosed_marked [T2Space M] [LocallyCompactSpace M] (hd : Position d) :
    IsClosed (marked d) := isClosed_of_subset_marked hd subset_rfl

end Marked

end SurfaceEmbedding.Jets
