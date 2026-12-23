-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CrossingControl.Threshold

@[expose] public section

/-!
# The conditions off the open disk

Off the open disk the maps converge with two derivatives. So the strict conditions on the later circles
stay true for the new maps and the transported normal. In a collar of the first circle the direction of
the pure vector of the first disk is not opposite to the transported normal, and both have positive
products with the pure vectors of the later circles.
-/

namespace SurfaceEmbedding.CrossingControl

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {N : ℕ} {F n : M → E 4} {d : Fin (N + 1) → CoordDisk M} {P : Set M} {a : M → ℝ}

omit [IsManifold (𝓡 2) ∞ M] in
theorem isOpen_carrier (d : CoordDisk M) : IsOpen d.carrier :=
  d.round.isOpen_image_symm_of_subset_target Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans d.closedBall_subset)

omit [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] in
/-- A limit of unit vectors keeps a vector away from the opposite ray. -/
theorem not_opposite_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {A ν : α → E 4} {A₀ ν₀ : E 4}
    (hA : Tendsto A l (𝓝 A₀)) (hν : Tendsto ν l (𝓝 ν₀)) (h1 : ∀ᶠ s in l, ‖ν s‖ = 1) (h0 : A₀ ≠ 0)
    (hne : ‖A₀‖⁻¹ • A₀ ≠ -ν₀) : ¬ ∀ᶠ s in l, ∃ t : ℝ, 0 ≤ t ∧ A s = -(t • ν s) := by
  intro h
  have h2 : Tendsto (fun s => -(‖A s‖ • ν s)) l (𝓝 (-(‖A₀‖ • ν₀))) := (hA.norm.smul hν).neg
  have h3 : A₀ = -(‖A₀‖ • ν₀) := by
    refine tendsto_nhds_unique hA (h2.congr' ?_)
    filter_upwards [h, h1] with s ⟨t, ht, hs⟩ hs1
    have h4 : ‖A s‖ = t := by rw [hs, norm_neg, norm_smul, hs1, mul_one, Real.norm_of_nonneg ht]
    rw [h4, hs]
  have hn : ‖A₀‖ ≠ 0 := norm_ne_zero_iff.2 h0
  apply hne
  calc ‖A₀‖⁻¹ • A₀ = ‖A₀‖⁻¹ • (-(‖A₀‖ • ν₀)) := by rw [← h3]
    _ = -ν₀ := by rw [smul_neg, smul_smul, inv_mul_cancel₀ hn, one_smul]

section Normal

variable [T2Space M]

omit [IsManifold (𝓡 2) ∞ M] in
theorem continuousAt_normal (hP : P.Finite) (hn : IsUnitNormalOn F n Pᶜ) {p : M} (hp : p ∉ P) :
    ContinuousAt n p :=
  hn.1.1.continuousOn.continuousAt (hP.isClosed.isOpen_compl.mem_nhds hp)

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
theorem normal_mem (hn : IsUnitNormalOn F n Pᶜ) {p : M} (hp : p ∉ P) : n p ∈ normalSpace F p :=
  mem_normalSpace.2 (hn.1.2 p hp)

omit [T2Space M] in
/-- A limit of normal vectors is normal. -/
theorem mem_normalSpace_of_tendsto (hF : Imm F) (hn : IsUnitNormalOn F n Pᶜ) {α : Type*}
    {l : Filter α} [l.NeBot] {x : α → M} {p₀ : M} {w : E 4} (hx : Tendsto x l (𝓝 p₀))
    (hxP : ∀ᶠ s in l, x s ∉ P) (hw : Tendsto (fun s => n (x s)) l (𝓝 w)) : w ∈ normalSpace F p₀ := by
  set φ := chartAt (E 2) p₀
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hp : p₀ ∈ φ.source := mem_chart_source _ p₀
  rw [normalSpace_eq hF.1 hφ hp, range_fderiv_eq_span]
  have key : ∀ i, inner ℝ (pdv i (F ∘ φ.symm) (φ p₀)) w = 0 := by
    intro i
    have h1 : Tendsto (fun s => pdv i (F ∘ φ.symm) (φ (x s))) l (𝓝 (pdv i (F ∘ φ.symm) (φ p₀))) :=
      ((contDiffAt_pdv (contDiffAt_read hF.1 hφ (φ.map_source hp)) i).continuousAt.tendsto).comp
        ((φ.continuousAt hp).tendsto.comp hx)
    refine tendsto_nhds_unique (h1.inner hw) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hx (φ.open_source.mem_nhds hp), hxP] with s hs hsP
    have h2 := normal_mem hn hsP
    rw [normalSpace_eq hF.1 hφ hs] at h2
    exact (Submodule.inner_right_of_mem_orthogonal (K := LinearMap.range
      (fderiv ℝ (F ∘ φ.symm) (φ (x s))).toLinearMap) ⟨e i, rfl⟩ h2).symm
  exact mem_span_orthogonal (key 0) (key 1)

end Normal

section Setup

variable [T2Space M] [CompactSpace M] {c₀ K₀ B m : ℝ} {L : VelocityLoop F (d 0) a} {q : ℕ}
  {f : ℝ → M → E 4}

omit [T2Space M] in
/-- Every ultrafilter of pairs off the open disk converges, with convergent maps. -/
theorem Setup.exists_extLim (h : Setup F n d P a L q f c₀ K₀ B m) {S : Set M}
    (hS : S ⊆ (d 0).carrierᶜ) (𝒰 : Ultrafilter (ℝ × M))
    (hle : (𝒰 : Filter (ℝ × M)) ≤ 𝓝[>] (0 : ℝ) ×ˢ 𝓟 S) :
    ∃ p₀ ∈ closure S, ExtLim f F (d 0).carrierᶜ 𝒰 p₀ := by
  obtain ⟨p₀, hp₀, h1⟩ := exists_tendsto_of_compact isClosed_closure.isCompact 𝒰 (g := Prod.snd)
    ((eventually_mem_of_le hle).mono fun s hs => subset_closure hs)
  exact ⟨p₀, hp₀, h.data.imm, h.real.imm,
    fun φ hφ K hK hKc k hk => h.real.exterior φ hφ K hK hKc k (hk.trans h.two_le),
    hle.trans (prod_mono_right _ (principal_mono.2 hS)), h1⟩

omit [T2Space M] in
/-- The projection of the old normal does not vanish off the disk. -/
theorem Setup.proj_ne (h : Setup F n d P a L q f c₀ K₀ B m) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p ∈ (d 0).carrierᶜ ∩ Pᶜ,
      (normalSpace (f z) p).starProjection (n p) ≠ 0 := by
  refine eventually_forall_of_ultrafilter fun 𝒰 hle => ?_
  obtain ⟨p₀, -, h1⟩ := h.exists_extLim inter_subset_left 𝒰 hle
  have hP : ∀ᶠ s in (𝒰 : Filter (ℝ × M)), s.2 ∉ P := (eventually_mem_of_le hle).mono fun s hs => hs.2
  obtain ⟨w, hw, h2⟩ := exists_tendsto_of_compact (isCompact_sphere (0 : E 4) 1) 𝒰
    (g := fun s : ℝ × M => n s.2) (hP.mono fun s hs => by simpa using h.data.normal.2 s.2 hs)
  have hw1 : ‖w‖ = 1 := by simpa using hw
  have h3 := (h1.tendsto_transport h2
    (mem_normalSpace_of_tendsto h.data.imm h.data.normal h1.lim hP h2) hw1).1
  exact h3.eventually_ne (norm_ne_zero_iff.1 (by rw [hw1]; exact one_ne_zero))

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M] in
theorem norm_transport {g : M → E 4} {p : M} (h : (normalSpace g p).starProjection (n p) ≠ 0) :
    ‖transport g n p‖ = 1 := by
  rw [transport, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

omit [CompactSpace M] in
theorem ExtLim.tendsto_transport_of_notMem {l : Filter (ℝ × M)} {p₀ : M} {S : Set M}
    (h : ExtLim f F S l p₀) (hP : P.Finite) (hn : IsUnitNormalOn F n Pᶜ) (hp : p₀ ∉ P) :
    Tendsto (fun s : ℝ × M => transport (f s.1) n s.2) l (𝓝 (n p₀)) ∧
      ∀ᶠ s in l, ‖transport (f s.1) n s.2‖ = 1 := by
  have h1 : ‖n p₀‖ = 1 := hn.2 p₀ hp
  have h2 := h.tendsto_transport ((continuousAt_normal hP hn hp).tendsto.comp h.lim)
    (normal_mem hn hp) h1
  refine ⟨h2.2, ?_⟩
  filter_upwards [h2.1.eventually_ne (norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero))] with s hs
    using norm_transport hs

/-- The boundary conditions of a single later circle off the open disk. -/
theorem Setup.exterior_circle (h : Setup F n d P a L q f c₀ K₀ B m) (i : Fin N) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p ∈ (d i.succ).circle ∩ (d 0).carrierᶜ, ¬ ∃ s : ℝ, 0 ≤ s ∧
      secondForm (f z) p ((d i.succ).Y p) ((d i.succ).Y p) = -(s • transport (f z) n p) := by
  refine eventually_forall_of_ultrafilter fun 𝒰 hle => ?_
  obtain ⟨p₀, hp₀, h1⟩ := h.exists_extLim inter_subset_right 𝒰 hle
  rw [(((isCompact_circle _).isClosed).inter (isOpen_carrier _).isClosed_compl).closure_eq] at hp₀
  have hs := circle_source _ hp₀.1
  have hP : p₀ ∉ P := fun hp => Set.disjoint_left.1 (h.data.disjoint i.succ) hp (circle_subset _ hp₀.1)
  obtain ⟨h2, h3⟩ := h1.tendsto_transport_of_notMem h.data.finite h.data.normal hP
  rw [Ultrafilter.eventually_not]
  exact not_opposite_of_tendsto (h1.tendsto_secondForm hs hs) h2 h3
    (h.data.boundary.ne_zero i.succ p₀ ⟨hp₀.1, mem_univ _⟩)
    (h.data.boundary.ne_neg i.succ p₀ ⟨hp₀.1, mem_univ _⟩)

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M] in
theorem tendsto_crossVal {α : Type*} {l : Filter α} {A A' Z : α → E 4} {A₀ A₀' Z₀ : E 4}
    (hA : Tendsto A l (𝓝 A₀)) (hA' : Tendsto A' l (𝓝 A₀')) (hZ : Tendsto Z l (𝓝 Z₀)) (h0 : A₀ ≠ 0) :
    Tendsto (fun s => crossVal (A s) (A' s) (Z s)) l (𝓝 (crossVal A₀ A₀' Z₀)) := by
  have h1 := (hA.norm.inv₀ (norm_ne_zero_iff.2 h0)).smul hA
  exact (hA.inner hA').sub ((hZ.sub ((hZ.inner h1).smul h1)).norm.pow 2)

/-- The boundary conditions at a crossing of two later circles off the open disk. -/
theorem Setup.exterior_crossing (h : Setup F n d P a L q f c₀ K₀ B m) {i j : Fin N} (hij : i ≠ j) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p ∈ ((d i.succ).circle ∩ (d j.succ).circle) ∩ (d 0).carrierᶜ,
      0 < inner ℝ (secondForm (f z) p ((d i.succ).Y p) ((d i.succ).Y p)) (transport (f z) n p) ∧
      0 < crossTest (f z) p ((d i.succ).Y p) ((d j.succ).Y p) := by
  refine eventually_forall_of_ultrafilter fun 𝒰 hle => ?_
  obtain ⟨p₀, hp₀, h1⟩ := h.exists_extLim inter_subset_right 𝒰 hle
  rw [(((isCompact_circle _).isClosed.inter (isCompact_circle _).isClosed).inter
    (isOpen_carrier _).isClosed_compl).closure_eq] at hp₀
  have hs := circle_source _ hp₀.1.1
  have hs' := circle_source _ hp₀.1.2
  have hP : p₀ ∉ P := fun hp => Set.disjoint_left.1 (h.data.disjoint i.succ) hp
    (circle_subset _ hp₀.1.1)
  have hij' : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
  obtain ⟨h2, -⟩ := h1.tendsto_transport_of_notMem h.data.finite h.data.normal hP
  have h3 := ((h1.tendsto_secondForm hs hs).inner h2).eventually_const_lt
    (h.data.boundary.pos i.succ j.succ hij' p₀ ⟨hp₀.1, mem_univ _⟩)
  have h4 := (tendsto_crossVal (h1.tendsto_secondForm hs hs) (h1.tendsto_secondForm hs' hs')
    (h1.tendsto_secondForm hs hs') (h.data.boundary.ne_zero i.succ p₀ ⟨hp₀.1.1, mem_univ _⟩)
    ).eventually_const_lt (h.data.boundary.cross i.succ j.succ hij' p₀ ⟨hp₀.1, mem_univ _⟩)
  exact h3.and h4

end Setup

section Collar

/-- The points where the pure vector of the first disk and the old normal are compatible with each other
and with the later circles. -/
def collarGood (F n : M → E 4) (d : Fin (N + 1) → CoordDisk M) (P : Set M) : Set M :=
  {p | p ∈ (d 0).coord.source ∧ p ∉ P ∧ hessAt F (d 0) 1 1 p ≠ 0 ∧
    ‖hessAt F (d 0) 1 1 p‖⁻¹ • hessAt F (d 0) 1 1 p ≠ -n p ∧ ∀ i : Fin N, p ∈ (d i.succ).circle →
      0 < inner ℝ (hessAt F (d 0) 1 1 p) (secondForm F p ((d i.succ).Y p) ((d i.succ).Y p)) ∧
      0 < inner ℝ (secondForm F p ((d i.succ).Y p) ((d i.succ).Y p)) (n p)}

variable [T2Space M]

/-- The compatible points form a neighbourhood of the first circle. -/
theorem collarGood_mem_nhds (h : PrimitiveData F n d P a) {p : M} (hp : p ∈ (d 0).circle) :
    collarGood F n d P ∈ 𝓝 p := by
  have hs := circle_source _ hp
  have hP : p ∉ P := fun hp' => Set.disjoint_left.1 (h.disjoint 0) hp' (circle_subset _ hp)
  have hA : ContinuousAt (hessAt F (d 0) 1 1) p := (contMDiffAt_hessAt h.imm hs 1 1).continuousAt
  have hn := continuousAt_normal h.finite h.normal hP
  have hself := secondForm_self h.imm hs
  have h0 : hessAt F (d 0) 1 1 p ≠ 0 := hself ▸ h.boundary.ne_zero 0 p ⟨hp, mem_univ _⟩
  have h1 : ‖hessAt F (d 0) 1 1 p‖⁻¹ • hessAt F (d 0) 1 1 p ≠ -n p :=
    hself ▸ h.boundary.ne_neg 0 p ⟨hp, mem_univ _⟩
  have hc : ∀ i : Fin N, ∀ᶠ q in 𝓝 p, q ∈ (d i.succ).circle →
      0 < inner ℝ (hessAt F (d 0) 1 1 q) (secondForm F q ((d i.succ).Y q) ((d i.succ).Y q)) ∧
      0 < inner ℝ (secondForm F q ((d i.succ).Y q) ((d i.succ).Y q)) (n q) := by
    intro i
    by_cases hi : p ∈ (d i.succ).circle
    · have hAi : ContinuousAt (fun q => secondForm F q ((d i.succ).Y q) ((d i.succ).Y q)) p :=
        (contMDiffAt_pure h.imm (circle_source _ hi)).continuousAt
      have h2 := h.boundary.cross 0 i.succ (Fin.succ_ne_zero i).symm p ⟨⟨hp, hi⟩, mem_univ _⟩
      have h3 := h.boundary.pos i.succ 0 (Fin.succ_ne_zero i) p ⟨⟨hi, hp⟩, mem_univ _⟩
      have h4 : 0 < inner ℝ (hessAt F (d 0) 1 1 p)
          (secondForm F p ((d i.succ).Y p) ((d i.succ).Y p)) := by
        rw [← hself]
        refine h2.trans_le ?_
        rw [crossTest]
        exact sub_le_self _ (sq_nonneg _)
      filter_upwards [(ContinuousAt.inner hA hAi).eventually_const_lt h4,
        (ContinuousAt.inner hAi hn).eventually_const_lt h3] with q h5 h6 _ using ⟨h5, h6⟩
    · filter_upwards [(isCompact_circle (d i.succ)).isClosed.isOpen_compl.mem_nhds hi] with q hq hq'
      exact absurd hq' hq
  have hdir : ContinuousAt (fun q => ‖hessAt F (d 0) 1 1 q‖⁻¹ • hessAt F (d 0) 1 1 q) p :=
    (hA.norm.inv₀ (norm_ne_zero_iff.2 h0)).smul hA
  filter_upwards [(d 0).coord.open_source.mem_nhds hs, h.finite.isClosed.isOpen_compl.mem_nhds hP,
    hA.eventually_ne h0, (hdir.add hn).eventually_ne (fun h2 => h1 (eq_neg_of_add_eq_zero_left h2)),
    eventually_all.2 hc] with q h2 h3 h4 h5 h6
  exact ⟨h2, h3, h4, fun h7 => h5 (by simp [h7]), h6⟩

variable [CompactSpace M] {c₀ K₀ B m : ℝ} {L : VelocityLoop F (d 0) a} {q : ℕ} {f : ℝ → M → E 4}

/-- The conditions on a closed collar for the new maps. -/
theorem Setup.collar (h : Setup F n d P a L q f c₀ K₀ B m) {Z : Set M} (hZ : IsClosed Z)
    (hZD : Z ⊆ (d 0).carrierᶜ) (hZG : Z ⊆ collarGood F n d P) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p ∈ Z, hessAt (f z) (d 0) 1 1 p ≠ 0 ∧
      (¬ ∃ s : ℝ, 0 ≤ s ∧ hessAt (f z) (d 0) 1 1 p = -(s • transport (f z) n p)) ∧
      ∀ i : Fin N, p ∈ (d i.succ).circle →
        0 < inner ℝ (hessAt (f z) (d 0) 1 1 p)
          (secondForm (f z) p ((d i.succ).Y p) ((d i.succ).Y p)) ∧
        0 < inner ℝ (secondForm (f z) p ((d i.succ).Y p) ((d i.succ).Y p)) (transport (f z) n p) := by
  refine eventually_forall_of_ultrafilter fun 𝒰 hle => ?_
  obtain ⟨p₀, hp₀, h1⟩ := h.exists_extLim hZD 𝒰 hle
  rw [hZ.closure_eq] at hp₀
  obtain ⟨hs, hP, h0, hne, hi⟩ := hZG hp₀
  obtain ⟨h2, h3⟩ := h1.tendsto_transport_of_notMem h.data.finite h.data.normal hP
  have hA := h1.tendsto_hessAt hs 1 1
  have h4 := not_opposite_of_tendsto hA h2 h3 h0 hne
  rw [← Ultrafilter.eventually_not] at h4
  refine (hA.eventually_ne h0).and (h4.and (eventually_all.2 fun i => ?_))
  by_cases hin : ∀ᶠ s in (𝒰 : Filter (ℝ × M)), s.2 ∈ (d i.succ).circle
  · have hc : p₀ ∈ (d i.succ).circle := (isCompact_circle _).isClosed.mem_of_tendsto h1.lim hin
    have hsi := circle_source _ hc
    have hAi := h1.tendsto_secondForm hsi hsi
    filter_upwards [(hA.inner hAi).eventually_const_lt (hi i hc).1,
      (hAi.inner h2).eventually_const_lt (hi i hc).2] with s h5 h6 _ using ⟨h5, h6⟩
  · filter_upwards [Ultrafilter.eventually_not.2 hin] with s hs h3 using absurd h3 hs

end Collar

end SurfaceEmbedding.CrossingControl
