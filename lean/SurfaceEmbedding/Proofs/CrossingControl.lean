-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Decomposition
public import SurfaceEmbedding.Proofs.CrossingControl.ExteriorConditions
public import SurfaceEmbedding.Proofs.CrossingControl.Selection

@[expose] public section

/-!
# The conditions at the later circles after one primitive addition

On the open disk the second form of the new map is known up to small errors from the velocity loop and the
Gauss equation. A cross term above the threshold at the turns gives the conditions on the later circles
there. Off the disk they follow from convergence with two derivatives. The new normal is then chosen by a
partition of unity, for each small `z`.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

namespace CrossingControl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] {N : ℕ}
  {F n : M → E 4} {d : Fin (N + 1) → CoordDisk M} {P : Set M} {a : M → ℝ} [T2Space M]

omit [IsManifold (𝓡 2) ∞ M] in
theorem closure_carrier_subset (d : CoordDisk M) : closure d.carrier ⊆ d.closedDisk :=
  closure_minimal d.carrier_subset d.isCompact_closedDisk.isClosed

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
theorem mem_circle_of_notMem (d : CoordDisk M) {p : M} (hp : p ∈ d.closedDisk) (h : p ∉ d.carrier) :
    p ∈ d.circle := by
  obtain ⟨x, hx, rfl⟩ := hp
  refine ⟨x, ?_, rfl⟩
  have h1 : x ∉ Metric.ball d.center d.radius := fun h2 => h ⟨x, h2, rfl⟩
  rw [Metric.mem_ball, not_lt] at h1
  exact le_antisymm hx h1

/-- There are two nested neighbourhoods of the closed disk with closures in the given neighbourhood, off
`P`, whose points off the open disk satisfy the conditions of the collar. -/
theorem exists_collar [CompactSpace M] (h : PrimitiveData F n d P a) {U : Set M} (hU : IsOpen U)
    (hdU : (d 0).closedDisk ⊆ U) : ∃ U' U'' : Set M, IsOpen U' ∧ IsOpen U'' ∧ (d 0).closedDisk ⊆ U' ∧
      closure U' ⊆ U'' ∧ closure U'' ⊆ U ∧ (∀ p ∈ closure U'', p ∉ P) ∧
      ∀ p ∈ closure U'', p ∉ (d 0).carrier → p ∈ collarGood F n d P := by
  set O := (U ∩ Pᶜ) ∩ ((d 0).carrier ∪ interior (collarGood F n d P)) with hO
  have hOo : IsOpen O := (hU.inter h.finite.isClosed.isOpen_compl).inter
    ((isOpen_carrier _).union isOpen_interior)
  have hdO : (d 0).closedDisk ⊆ O := by
    intro p hp
    refine ⟨⟨hdU hp, fun hP => Set.disjoint_left.1 (h.disjoint 0) hP hp⟩, ?_⟩
    by_cases hc : p ∈ (d 0).carrier
    · exact Or.inl hc
    · exact Or.inr (mem_interior_iff_mem_nhds.2
        (collarGood_mem_nhds h (mem_circle_of_notMem _ hp hc)))
  obtain ⟨U'', h1, h2, h3⟩ := normal_exists_closure_subset (d 0).isCompact_closedDisk.isClosed hOo hdO
  obtain ⟨U', h4, h5, h6⟩ := normal_exists_closure_subset (d 0).isCompact_closedDisk.isClosed h1 h2
  exact ⟨U', U'', h4, h1, h5, h6, fun p hp => (h3 hp).1.1, fun p hp => (h3 hp).1.2,
    fun p hp hc => interior_subset ((h3 hp).2.resolve_left hc)⟩

omit [T2Space M] in
theorem contMDiffAt_transport {g : M → E 4} (hg : Imm g) {p : M} (hn : ContMDiffAt (𝓡 2) (𝓡 4) ∞ n p)
    (h0 : (normalSpace g p).starProjection (n p) ≠ 0) :
    ContMDiffAt (𝓡 2) (𝓡 4) ∞ (transport g n) p :=
  contMDiffAt_normalize (contMDiffAt_normalProj hg hn) h0

omit [T2Space M] in
/-- The maps have a nowhere-zero second form. -/
theorem eventually_nonzero (hF : Imm F) {d : CoordDisk M} {L : VelocityLoop F d a} {q : ℕ}
    {f : ℝ → M → E 4} (hf : Realizes F d a L q f) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), NonzeroOn (f z) univ := by
  obtain ⟨g₀, -⟩ := exists_met (isSmoothSym_gam hF.1) hF.isPos_gam
  obtain ⟨c, hc, h1⟩ := hf.second g₀
  filter_upwards [h1] with z hz p _
  obtain ⟨v, -, hv⟩ := hz p
  exact ⟨v, v, norm_pos_iff.1 (hc.trans_le hv)⟩

variable [CompactSpace M] {c₀ K₀ B m : ℝ} {L : VelocityLoop F (d 0) a} {q : ℕ} {f : ℝ → M → E 4}

/-- For small `z` the data for the choice of the normal are complete. -/
theorem Setup.eventually_selection (h : Setup F n d P a L q f c₀ K₀ B m) {U' U'' : Set M}
    (h1 : IsOpen U') (h2 : IsOpen U'') (h3 : (d 0).closedDisk ⊆ U') (h4 : closure U' ⊆ U'')
    (h5 : ∀ p ∈ closure U'', p ∉ P)
    (h6 : ∀ p ∈ closure U'', p ∉ (d 0).carrier → p ∈ collarGood F n d P) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), SelectionData (f z) (d 0).carrier U' U'' P (fun i : Fin N => (d i.succ).circle)
      (hessAt (f z) (d 0) 1 1) (transport (f z) n)
      (fun i p => secondForm (f z) p ((d i.succ).Y p) ((d i.succ).Y p)) := by
  have hsub : closure U' \ (d 0).carrier ⊆ collarGood F n d P := fun p hp =>
    h6 p (subset_closure (h4 hp.1)) hp.2
  have hsrc : ∀ p ∈ closure U', p ∈ (d 0).coord.source := fun p hp => by
    by_cases hc : p ∈ (d 0).carrier
    · exact (d 0).image_subset ((d 0).carrier_subset hc)
    · exact (hsub ⟨hp, hc⟩).1
  filter_upwards [h.real.imm, h.proj_ne, h.eventually_ne, eventually_all.2 h.not_opposite,
    h.exists_test, h.collar (isClosed_closure.sdiff (isOpen_carrier _)) (fun p hp => hp.2) hsub]
    with z hz hproj hne hopp htest hcol
  exact
    { imm := hz
      isOpen_D := isOpen_carrier _
      isOpen_U' := h1
      isOpen_U'' := h2
      isClosed_P := h.data.finite.isClosed
      closure_D := (closure_carrier_subset _).trans h3
      closure_U' := h4
      closure_U'' := h5
      isClosed_C := fun i => (isCompact_circle _).isClosed
      cont_A₀ := fun p hp => (contMDiffAt_hessAt hz (hsrc p hp) 1 1).continuousAt
      normal_A₀ := fun p hp => hessAt_mem hz (hsrc p hp) 1 1
      cont_A := fun i p hp => (contMDiffAt_pure hz (circle_source _ hp)).continuousAt
      normal_A := fun i p => secondForm_mem _ _ _ _
      smooth_ν₀ := fun p hp hP => contMDiffAt_transport hz
        (h.data.normal.1.1.contMDiffAt (h.data.finite.isClosed.isOpen_compl.mem_nhds hP))
        (hproj p ⟨hp, hP⟩)
      normal_ν₀ := fun p hp hP => ⟨Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _),
        norm_transport (hproj p ⟨hp, hP⟩)⟩
      ne_D := hne
      opp_D := fun p hp i hi => hopp i p hp hi
      test_D := htest
      no_crossing := by
        intro p hp i j hij hi
        have hc := mem_circle_of_notMem _ (closure_carrier_subset _ hp.1) hp.2
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · exact (h.data.position.no_triple 0 i.succ j.succ (Fin.succ_pos i) (Fin.succ_lt_succ_iff.2 hlt)).le
            ⟨⟨hc, hi.1⟩, hi.2⟩
        · exact (h.data.position.no_triple 0 j.succ i.succ (Fin.succ_pos j) (Fin.succ_lt_succ_iff.2 hlt)).le
            ⟨⟨hc, hi.2⟩, hi.1⟩
      ne_Z := fun p hp => (hcol p hp).1
      opp_Z := fun p hp => (hcol p hp).2.1
      pos_Z := fun p hp => (hcol p hp).2.2 }

/-- For small `z` there is a unit normal with the boundary conditions. -/
theorem Setup.eventually_normal (h : Setup F n d P a L q f c₀ K₀ B m) {U : Set M} (hU : IsOpen U)
    (hdU : (d 0).closedDisk ⊆ U) : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∃ ν : M → E 4, IsUnitNormalOn (f z) ν Pᶜ ∧
      BoundaryOn (f z) ν (fun i : Fin N => d i.succ) univ ∧
      ∀ p ∉ U, p ∉ P → ν p = transport (f z) n p := by
  obtain ⟨U', U'', h1, h2, h3, h4, h5, h6, h7⟩ := exists_collar h.data hU hdU
  have hcross : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ i j : Fin N, i ≠ j →
      (∀ p ∈ (d 0).carrier, p ∈ (d i.succ).circle ∩ (d j.succ).circle →
        0 < crossTest (f z) p ((d i.succ).Y p) ((d j.succ).Y p)) ∧
      ∀ p ∈ ((d i.succ).circle ∩ (d j.succ).circle) ∩ (d 0).carrierᶜ,
        0 < inner ℝ (secondForm (f z) p ((d i.succ).Y p) ((d i.succ).Y p)) (transport (f z) n p) ∧
        0 < crossTest (f z) p ((d i.succ).Y p) ((d j.succ).Y p) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun z h => absurd hij h
    · filter_upwards [h.crossTest_pos hij, h.exterior_crossing hij] with z hz1 hz2 _ using ⟨hz1, hz2⟩
  filter_upwards [h.eventually_selection h1 h2 h3 h4 h6 h7, eventually_all.2 h.exterior_circle, hcross]
    with z hsel hcirc hcr
  obtain ⟨ν, hν, hout, hin⟩ := hsel.exists_normal
  have hnotD : ∀ p ∉ closure U', p ∉ (d 0).carrier := fun p hp hc =>
    hp (subset_closure (h3 ((d 0).carrier_subset hc)))
  have hopp : ∀ i : Fin N, ∀ p ∈ (d i.succ).circle, ¬ ∃ s : ℝ, 0 ≤ s ∧
      secondForm (f z) p ((d i.succ).Y p) ((d i.succ).Y p) = -(s • ν p) := by
    intro i p hp
    by_cases hU' : p ∈ closure U'
    · exact (hin p hU').1 i hp
    · rw [hout p hU']
      exact hcirc i p ⟨hp, hnotD p hU'⟩
  refine ⟨ν, hν, ⟨fun i p hp h0 => ?_, fun i p hp h0 => ?_, fun i j hij p hp => ?_,
    fun i j hij p hp => ?_⟩, fun p hp _ => hout p fun hU' => hp (h5 (subset_closure (h4 hU')))⟩
  · exact hopp i p hp.1 ⟨0, le_rfl, by simpa using h0⟩
  · refine hopp i p hp.1 ⟨‖secondForm (f z) p ((d i.succ).Y p) ((d i.succ).Y p)‖, norm_nonneg _, ?_⟩
    have hne : ‖secondForm (f z) p ((d i.succ).Y p) ((d i.succ).Y p)‖ ≠ 0 := fun h1 =>
      hopp i p hp.1 ⟨0, le_rfl, by simpa using h1⟩
    rw [← smul_neg, ← h0, smul_smul, mul_inv_cancel₀ hne, one_smul]
  · by_cases hU' : p ∈ closure U'
    · exact (hin p hU').2 i j hij hp.1
    · rw [hout p hU']
      exact ((hcr i j hij).2 p ⟨hp.1, hnotD p hU'⟩).1
  · by_cases hc : p ∈ (d 0).carrier
    · exact (hcr i j hij).1 p hc hp.1
    · exact ((hcr i j hij).2 p ⟨hp.1, hc⟩).2

end CrossingControl

/-- Under the hypotheses of Lemma 2.2, for every bound `c₀` there is a threshold `T` with the following
property. If a loop is controlled with `c₀` and `T`, then the maps that realize it have, for small `z`,
a nowhere-zero second fundamental form and a unit normal off `P` that satisfies the boundary conditions
for the later circles and equals the transported old normal off a given neighbourhood of the closed
disk. -/
theorem exists_threshold {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] {N : ℕ}
    {F n : M → E 4} {d : Fin (N + 1) → CoordDisk M} {P : Set M} {a : M → ℝ}
    (h : PrimitiveData F n d P a) {U : Set M} (hU : IsOpen U) (hdU : (d 0).closedDisk ⊆ U) (c₀ : ℝ)
    (hc₀ : 0 < c₀) :
    ∃ T : ℝ, ∀ L : VelocityLoop F (d 0) a, LoopControl F d a L c₀ T → ∀ q, 2 ≤ q →
      ∀ f : ℝ → M → E 4, Realizes F (d 0) a L q f →
        ∃ ν : ℝ → M → E 4, ∀ᶠ z in 𝓝[>] (0 : ℝ), NonzeroOn (f z) univ ∧
          IsUnitNormalOn (f z) (ν z) Pᶜ ∧
          BoundaryOn (f z) (ν z) (fun i : Fin N => d i.succ) univ ∧
          ∀ p ∉ U, p ∉ P → ν z p = transport (f z) n p := by
  obtain ⟨K₀, B, m, hb⟩ := CrossingControl.exists_diskBounds h
  refine ⟨CrossingControl.threshold c₀ K₀ B m, fun L hL q hq f hf => ?_⟩
  have hS : CrossingControl.Setup F n d P a L q f c₀ K₀ B m := ⟨h, hc₀, hb, hL, hq, hf⟩
  obtain ⟨ν, hν⟩ := (hS.eventually_normal hU hdU).choice
  exact ⟨ν, (CrossingControl.eventually_nonzero h.imm hf).and hν⟩

end SurfaceEmbedding
