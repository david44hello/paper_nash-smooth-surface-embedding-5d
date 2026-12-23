-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LoopConstruction.Curves
public import SurfaceEmbedding.Proofs.LoopConstruction.Geometry

@[expose] public section

/-!
# The angle function along the later circles

The position conditions give a collar of the first circle in which the later circles are disjoint
curves transverse to `∂_y`. So there is a function that vanishes on the later circles in a smaller
collar and has `y`-derivative one on them off this collar.
-/

namespace SurfaceEmbedding.LoopConstruction

open Set Topology Filter Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The defining function of the circle of `d'` in the coordinates of `d`. -/
noncomputable def defn (d d' : CoordDisk M) (y : E 2) : ℝ :=
  ‖d'.round (d.coord.symm y) - d'.center‖ ^ 2 - d'.radius ^ 2

theorem closedDisk_subset_round (d : CoordDisk M) : d.closedDisk ⊆ d.round.source := by
  rintro _ ⟨y, hy, rfl⟩
  exact d.round.map_target (d.closedBall_subset hy)

theorem defn_circle (d d' : CoordDisk M) {p : M} (hp : p ∈ d'.circle) (hs : p ∈ d.coord.source) :
    defn d d' (d.coord p) = 0 := by
  obtain ⟨y, hy, rfl⟩ := hp
  rw [defn, d.coord.left_inv hs,
    d'.round.right_inv (d'.closedBall_subset (Metric.sphere_subset_closedBall hy)),
    mem_sphere_iff_norm.1 hy, sub_self]

/-- The points of the circle of `d'` in the closed disk `d` where `dx` vanishes on a tangent vector. -/
def critSet (d d' : CoordDisk M) : Set M :=
  {p ∈ d'.circle ∩ d.closedDisk | ∃ v : E 2, v ≠ 0 ∧ d'.dρ p v = 0 ∧ d.dxL p v = 0}

section Smooth

variable [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
theorem contDiffAt_round (d d' : CoordDisk M) {y : E 2} (hy : y ∈ d.coord.target)
    (hy' : d.coord.symm y ∈ d'.round.source) :
    ContDiffAt ℝ ∞ (d'.round ∘ d.coord.symm) y :=
  contDiffAt_chart_change d'.round_mem d.coord_mem hy hy'

omit [IsManifold (𝓡 2) ∞ M] in
theorem contDiffAt_defn (d d' : CoordDisk M) {y : E 2} (hy : y ∈ d.coord.target)
    (hy' : d.coord.symm y ∈ d'.round.source) : ContDiffAt ℝ ∞ (defn d d') y :=
  (((contDiffAt_round d d' hy hy').sub contDiffAt_const).norm_sq ℝ).sub contDiffAt_const

/-- The `y`-derivative of the defining function. -/
theorem pd_defn (d d' : CoordDisk M) {p : M} (hs : p ∈ d.coord.source) (hs' : p ∈ d'.round.source) :
    pd 1 (defn d d') (d.coord p) = d'.dρ p (d.Y p) := by
  have hx := d.coord.map_source hs
  have hq : d.coord.symm (d.coord p) = p := d.coord.left_inv hs
  have h1 := (contDiffAt_round d d' hx (by rw [hq]; exact hs')).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun y => (d'.round ∘ d.coord.symm) y - d'.center)
      (fderiv ℝ (d'.round ∘ d.coord.symm) (d.coord p)) (d.coord p) := h1.hasFDerivAt.sub_const _
  have h3 : HasFDerivAt (defn d d') _ (d.coord p) := (h2.norm_sq).sub_const (d'.radius ^ 2)
  rw [pd, h3.fderiv]
  have h4 := fderiv_change d.coord_mem d'.round_mem hs hs' (e 1)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, h4, Function.comp_apply, hq, nsmul_eq_mul, Nat.cast_ofNat]
  rfl

/-- Off the critical points the circle is transverse to `∂_y`. -/
theorem pd_defn_ne_zero (d d' : CoordDisk M) {p : M} (hp : p ∈ d'.circle) (hpd : p ∈ d.closedDisk)
    (hcr : p ∉ critSet d d') : pd 1 (defn d d') (d.coord p) ≠ 0 := by
  have hs := d.image_subset hpd
  rw [pd_defn d d' hs (closedDisk_subset_round d' (circle_subset d' hp))]
  intro h0
  refine hcr ⟨⟨hp, hpd⟩, d.Y p, Y_ne_zero d hs, h0, ?_⟩
  rw [dxL_eq, crd_Y d hs]
  simp [e]

end Smooth

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] {N : ℕ} {d : Fin (N + 1) → CoordDisk M}

/-- The later circles in the first closed disk. -/
def later (d : Fin (N + 1) → CoordDisk M) (i : Fin N) : Set M := (d i.succ).circle ∩ (d 0).closedDisk

omit [IsManifold (𝓡 2) ∞ M] in
theorem isCompact_later (i : Fin N) : IsCompact (later d i) :=
  (isCompact_circle _).inter_right (isClosed_closedDisk _)

omit [IsManifold (𝓡 2) ∞ M] in
theorem isCompact_coord_later (i : Fin N) : IsCompact ((d 0).coord '' later d i) :=
  (isCompact_later i).image_of_continuousOn
    ((d 0).coord.continuousOn.mono (inter_subset_right.trans (d 0).image_subset))

/-- The collar and the angle function. -/
theorem exists_collar_function (hd : Position d) {W₀ : Set M} (hW₀ : IsOpen W₀)
    (hCW : (d 0).circle ⊆ W₀) :
    ∃ (W : Set M) (h : E 2 → ℝ), IsOpen W ∧ (d 0).circle ⊆ W ∧ W ⊆ W₀ ∧
      (∀ i j : Fin N, i ≠ j →
        Disjoint ((d i.succ).circle ∩ (d j.succ).circle ∩ (d 0).closedDisk) W) ∧
      ContDiff ℝ ∞ h ∧ (∀ p ∈ (d 0).circle, h ((d 0).coord p) = 0) ∧
      (∀ i : Fin N, ∀ p ∈ later d i ∩ W, h ((d 0).coord p) = 0) ∧
      ∀ i : Fin N, ∀ p ∈ later d i \ W, pd 1 h ((d 0).coord p) = 1 := by
  set φ := (d 0).coord with hφ
  have hsrc : (d 0).closedDisk ⊆ φ.source := (d 0).image_subset
  -- the set of the crossings of two later circles, and the set of the critical points off the circle
  let X : Set M := ⋃ i : Fin N, ⋃ j : Fin N, ⋃ _ : i ≠ j,
    (d i.succ).circle ∩ (d j.succ).circle ∩ (d 0).closedDisk
  let Z : Set M := ⋃ i : Fin N, critSet (d 0) (d i.succ) \ (d 0).circle
  have hX : IsClosed X := by
    refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
      isClosed_iUnion_of_finite fun _ => ?_
    exact ((isCompact_circle _).isClosed.inter (isCompact_circle _).isClosed).inter
      (isClosed_closedDisk _)
  have hZ : IsClosed Z := by
    refine isClosed_iUnion_of_finite fun i => ?_
    exact ((hd.critical 0 i.succ (Fin.succ_pos i)).subset sdiff_subset).isClosed
  have hXC : ∀ p ∈ (d 0).circle, p ∉ X := by
    intro p hp hpX
    simp only [X, mem_iUnion] at hpX
    obtain ⟨i, j, hij, ⟨h1, h2⟩, -⟩ := hpX
    rcases lt_or_gt_of_ne hij with h3 | h3
    · have h4 := hd.no_triple 0 i.succ j.succ (Fin.succ_pos i) (Fin.succ_lt_succ_iff.2 h3)
      exact (h4 ▸ (⟨⟨hp, h1⟩, h2⟩ : p ∈ (d 0).circle ∩ (d i.succ).circle ∩ (d j.succ).circle) :
        p ∈ (∅ : Set M))
    · have h4 := hd.no_triple 0 j.succ i.succ (Fin.succ_pos j) (Fin.succ_lt_succ_iff.2 h3)
      exact (h4 ▸ (⟨⟨hp, h2⟩, h1⟩ : p ∈ (d 0).circle ∩ (d j.succ).circle ∩ (d i.succ).circle) :
        p ∈ (∅ : Set M))
  have hZC : ∀ p ∈ (d 0).circle, p ∉ Z := by
    intro p hp hpZ
    simp only [Z, mem_iUnion] at hpZ
    obtain ⟨i, hi⟩ := hpZ
    exact hi.2 hp
  let W₀' : Set M := W₀ ∩ (Xᶜ ∩ Zᶜ)
  have hW₀' : IsOpen W₀' := hW₀.inter (hX.isOpen_compl.inter hZ.isOpen_compl)
  let V₀ : Set (E 2) := φ.target ∩ φ.symm ⁻¹' W₀'
  have hV₀ : IsOpen V₀ := φ.isOpen_inter_preimage_symm hW₀'
  let Γ : Set (E 2) := ⋃ i : Fin N, φ '' later d i
  let D : Set (E 2) := φ '' (d 0).carrier
  let S : Set (E 2) := φ '' (d 0).circle
  have hDS : D ∪ S = φ '' (d 0).closedDisk := by rw [← image_union, closedDisk_eq]
  have hcarr : (d 0).carrier ⊆ φ.source := (Oblique.carrier_subset _).trans hsrc
  have hcirc : (d 0).circle ⊆ φ.source := (circle_subset _).trans hsrc
  have hlate : ∀ i, later d i ⊆ φ.source := fun i => inter_subset_right.trans hsrc
  have hΓD : Γ ⊆ D ∪ S := by
    rw [hDS]
    exact iUnion_subset fun i => image_mono inter_subset_right
  have hloc : ∀ q ∈ Γ ∩ D ∩ V₀, ∃ f : E 2 → ℝ, (∀ᶠ x in 𝓝 q, ContDiffAt ℝ ∞ f x) ∧
      (∀ᶠ x in 𝓝 q, x ∈ Γ → f x = 0) ∧ pd 1 f q ≠ 0 := by
    rintro q ⟨⟨hqΓ, hqD⟩, hqV⟩
    simp only [Γ, mem_iUnion] at hqΓ
    obtain ⟨i, p, hp, rfl⟩ := hqΓ
    have hps := hlate i hp
    have hpW : p ∈ W₀' := by
      have := hqV.2
      rwa [mem_preimage, φ.left_inv hps] at this
    have hpC : p ∉ (d 0).circle := by
      obtain ⟨p', hp', hpp⟩ := hqD
      rw [φ.injOn (hcarr hp') hps hpp] at hp'
      exact fun h => disjoint_left.1 (disjoint_carrier_circle _) hp' h
    have hpr : p ∈ (d i.succ).round.source := closedDisk_subset_round _ (circle_subset _ hp.1)
    refine ⟨defn (d 0) (d i.succ), ?_, ?_, ?_⟩
    · have hx := φ.map_source hps
      filter_upwards [φ.open_target.mem_nhds hx, (φ.continuousAt_symm hx).eventually
        ((d i.succ).round.open_source.mem_nhds (by rw [φ.left_inv hps]; exact hpr))] with y hy hy'
      exact contDiffAt_defn _ _ hy hy'
    · have h1 : ∀ j : Fin N, ∀ᶠ y in 𝓝 (φ p), j ≠ i → y ∉ φ '' later d j := by
        intro j
        by_cases hji : j = i
        · exact Eventually.of_forall fun y h => absurd hji h
        · have h2 : φ p ∉ φ '' later d j := by
            rintro ⟨p', hp', hpp⟩
            rw [φ.injOn (hlate j hp') hps hpp] at hp'
            refine hpW.2.1 ?_
            simp only [X, mem_iUnion]
            exact ⟨j, i, hji, ⟨hp'.1, hp.1⟩, hp.2⟩
          have h3 : ∀ᶠ y in 𝓝 (φ p), y ∈ (φ '' later d j)ᶜ :=
            (isCompact_coord_later j).isClosed.isOpen_compl.mem_nhds h2
          exact h3.mono fun y hy _ => hy
      filter_upwards [eventually_all.2 h1] with y hy hyΓ
      simp only [Γ, mem_iUnion] at hyΓ
      obtain ⟨j, hj⟩ := hyΓ
      by_cases hji : j = i
      · rw [hji] at hj
        obtain ⟨p', hp', rfl⟩ := hj
        exact defn_circle _ _ hp'.1 (hlate i hp')
      · exact absurd hj (hy j hji)
    · refine pd_defn_ne_zero _ _ hp.1 hp.2 fun hcr => hpW.2.2 ?_
      simp only [Z, mem_iUnion]
      exact ⟨i, hcr, hpC⟩
  obtain ⟨V, h, hV, hSV, hVV₀, hh, hhD, hh0, hh1⟩ := exists_turn_function (Γ := Γ) (S := S) (D := D)
    (W₀ := V₀) (isCompact_iUnion fun i => isCompact_coord_later i)
    ((isCompact_circle _).image_of_continuousOn (φ.continuousOn.mono hcirc))
    (φ.isOpen_image_of_subset_source (isOpen_carrier _) hcarr)
    (by rw [hDS]; exact Oblique.isCompact_coord_image _) hΓD hV₀
    (by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨φ.map_source (hcirc hp), ?_⟩
      rw [mem_preimage, φ.left_inv (hcirc hp)]
      exact ⟨hCW hp, hXC p hp, hZC p hp⟩) hloc
  have hWW : φ.source ∩ φ ⁻¹' V ⊆ W₀' := by
    rintro p ⟨hps, hpV⟩
    have h1 := (hVV₀ hpV).2
    rwa [mem_preimage, φ.left_inv hps] at h1
  refine ⟨φ.source ∩ φ ⁻¹' V, h, φ.isOpen_inter_preimage hV, fun p hp => ⟨hcirc hp, hSV ⟨p, hp, rfl⟩⟩,
    fun p hp => (hWW hp).1, ?_, hh, ?_, ?_, ?_⟩
  · intro i j hij
    rw [disjoint_left]
    intro p hp hpW
    refine (hWW hpW).2.1 ?_
    simp only [X, mem_iUnion]
    exact ⟨i, j, hij, hp⟩
  · intro p hp
    refine hhD _ ?_
    rintro ⟨p', hp', hpp⟩
    rw [φ.injOn (hcarr hp') (hcirc hp) hpp] at hp'
    exact disjoint_left.1 (disjoint_carrier_circle _) hp' hp
  · rintro i p ⟨hp, hpW⟩
    exact hh0 _ ⟨mem_iUnion.2 ⟨i, p, hp, rfl⟩, hpW.2⟩
  · rintro i p ⟨hp, hpW⟩
    exact hh1 _ ⟨mem_iUnion.2 ⟨i, p, hp, rfl⟩, fun h => hpW ⟨hlate i hp, h⟩⟩

end SurfaceEmbedding.LoopConstruction
