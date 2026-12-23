-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.ClosedExtension
public import SurfaceEmbedding.Proofs.TensorBasics
public import SurfaceEmbedding.Proofs.ObliqueInjectivity
public import SurfaceEmbedding.Proofs.OpenStep.Step

@[expose] public section

/-!
# One correction on an open surface, with a cut-off
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

/-- The state before a step: an immersion with embedded lift, nowhere-zero second form and a unit normal
that satisfies the boundary conditions for the disks from `j` on. -/
structure OpenState {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] {k : ℕ} (w : M → E k)
    (d : ℕ → CoordDisk M) (j : ℕ) (F n : M → E 4) : Prop where
  lift : LiftEmb w F
  nonzero : NonzeroOn F univ
  normal : IsUnitNormalOn F n univ
  boundary : BoundaryOn F n (fun i => d (j + i)) univ

namespace OpenStep

/-- The step for the first disk of a sequence. -/
theorem exists_first_step {q : ℕ} (h22 : Lemma22At.{u} (max q 2)) (h25 : Lemma25.{u}) {M : Type u}
    [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] {k : ℕ} {w : M → E k} (hw : Smooth w) {d : ℕ → CoordDisk M}
    (hd : Position d) {F n : M → E 4} (hF : OpenState w d 0 F n) {a : M → ℝ}
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) (hpos : ∀ p ∈ (d 0).carrier, 0 < a p)
    (hzero : ∀ p ∉ (d 0).carrier, a p = 0) (hhess : ∀ p ∈ (d 0).closedDisk, 0 < (d 0).hess (gam F) p)
    {K : Set M} (hK : IsCompact K) (hdK : (d 0).closedDisk ⊆ K) (β : FineBound M)
    {η : M → ℝ} (hη : Continuous η) (hη0 : ∀ p, 0 < η p) {ε : ℝ} (hε : 0 < ε)
    {κ : Type} [Finite κ] (φ : κ → OpenPartialHomeomorph M (E 2)) (C : κ → Set (E 2))
    (hφ : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hC : ∀ i, IsCompact (C i) ∧ C i ⊆ (φ i).target) :
    ∃ (F' n' : M → E 4) (V K' : Set M), OpenState w (fun i => d (i + 1)) 0 F' n' ∧ IsCompact V ∧
      Disjoint V K ∧ IsCompact K' ∧ (∀ p ∉ K', F' p = F p ∧ n' p = n p) ∧
      (∀ p ∉ V, gam F' p = (gam F + (d 0).sq fun p => a p ^ 2) p) ∧
      β.TenClose (gam F + (d 0).sq fun p => a p ^ 2) (gam F') ∧ (∀ p, dist (F' p) (F p) < η p) ∧
      ∀ i, ∀ x ∈ C i, (φ i).symm x ∉ (d 0).carrier → ∀ m ≤ q,
        ‖iteratedFDeriv ℝ m (fun y => F' ((φ i).symm y) - F ((φ i).symm y)) x‖ < ε := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E 2) M
  have hbd : BoundaryOn F n d univ := by simpa only [zero_add] using hF.boundary
  -- the regions and the cutoff
  obtain ⟨K₁, hK₁, hKK₁⟩ := exists_compact_superset hK
  obtain ⟨K₂, hK₂, hK₁₂⟩ := exists_compact_superset hK₁
  obtain ⟨U₀, hU₀, hdU₀, hU₀K, -⟩ := exists_open_between_and_isCompact_closure
    (d 0).isCompact_closedDisk isOpen_interior (hdK.trans hKK₁)
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 2)
    (n := (⊤ : ℕ∞)) hK₁.isClosed hK₁₂
  -- the later disks that meet the support of the cutoff
  have hfin : {i : ℕ | ((d (i + 1)).closedDisk ∩ K₂).Nonempty}.Finite :=
    Set.Finite.preimage (f := fun i : ℕ => i + 1) (add_left_injective 1).injOn
      (hd.locallyFinite.finite_nonempty_inter_compact hK₂)
  obtain ⟨N, σ, hσ, hσJ⟩ := exists_list hfin
  -- the auxiliary surface
  have hdK₂ : (d 0).closedDisk ⊆ K₂ :=
    (hdK.trans (hKK₁.trans interior_subset)).trans (hK₁₂.trans interior_subset)
  -- the smallest allowed displacement on the support of the cutoff
  obtain ⟨p₀, -, hp₀⟩ := hK₂.exists_isMinOn
    ⟨_, hdK₂ (mem_image_of_mem _ (Metric.mem_closedBall_self (d 0).radius_pos.le))⟩ hη.continuousOn
  have hK₃ : IsCompact (K₂ ∪ ⋃ m, (d (consIndex σ m)).closedDisk) :=
    hK₂.union (isCompact_iUnion fun m => (d (consIndex σ m)).isCompact_closedDisk)
  have hne : (K₂ ∪ ⋃ m, (d (consIndex σ m)).closedDisk).Nonempty :=
    ⟨_, Or.inl (hdK₂ (mem_image_of_mem _ (Metric.mem_closedBall_self (d 0).radius_pos.le)))⟩
  obtain ⟨S, i1, i2, i3, i4, i5, i6, j, Φ, ν, hKj, hj, hΦ, hν, hΦn, hag⟩ :=
    exists_auxiliary h25 hF.lift.1 hF.normal hF.nonzero hK₃ hne
  have hds : ∀ m, (d (consIndex σ m)).closedDisk ⊆ j.source := fun m =>
    (subset_iUnion (fun m => (d (consIndex σ m)).closedDisk) m).trans (subset_union_right.trans hKj)
  have H : Setup j F n Φ ν χ K₁ K₂ U₀ d :=
    { patch := hj
      imm := hF.lift.1
      normal := hF.normal
      nonzero := hF.nonzero
      boundary := hbd
      locallyFinite := hd.locallyFinite
      imm' := hΦ
      agree := hag
      smooth := χ.contMDiff
      mem_Icc := hχI
      one := fun p hp => hχ1.self_of_nhdsSet p hp
      zero := hχ0
      isCompact := hK₂
      subset := hK₁₂.trans interior_subset
      subset_source := subset_union_left.trans hKj
      isOpen := hU₀
      disk_subset := hdU₀
      closure_subset := hU₀K }
  -- Lemma 2.2 on the auxiliary surface
  have hdata := H.primitiveData hν hΦn hd hσ hds ha hpos hzero hhess
  have hU₀j : U₀ ⊆ j.source := (subset_closure.trans hU₀K).trans H.interior_subset_source
  obtain ⟨f, μ, hf, hunif, hcq, hint⟩ := h22 S Φ ν N _ ∅ (extend j a) (j '' U₀) hdata
    (j.isOpen_image_of_subset_source hU₀ hU₀j) (by
      rw [push_closedDisk]
      exact image_mono hdU₀)
  have hfi : ∀ᶠ z in 𝓝[>] (0 : ℝ), Imm (f z) := hf.mono fun z hz => hz.1
  have hcq' := H.tendstoCq (hds 0) (hfi.mono fun z hz => hz.1) hcq
  have hcq2 : TendstoCq 2 (fun z => blend χ j F (f z)) F (d 0).carrierᶜ :=
    fun ψ hψ L hL hLc m hm => hcq' ψ hψ L hL hLc m (hm.trans (le_max_right _ _))
  have hGs : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (blend χ j F (f z)) :=
    hfi.mono fun z hz => H.smooth_blend hz.1
  have hlift := H.eventually_lift hw hF.lift hfi hunif hcq2 hint
  -- the conditions in the collar
  have hVc : IsCompact (K₂ \ interior K₁) := by
    rw [sdiff_eq]
    exact hK₂.inter_right isOpen_interior.isClosed_compl
  have hcond : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p ∈ K₂ \ interior K₁,
      (normalSpace (blend χ j F (f z)) p).starProjection (n p) ≠ 0 ∧
        (∃ v v', secondForm (blend χ j F (f z)) p v v' ≠ 0) ∧
          BoundaryOn (blend χ j F (f z)) (transport (blend χ j F (f z)) n) d {p} :=
    eventually_forall_compact hVc fun p hp =>
    eventually_conditions (hlift.mono fun z hz => hz.1) hF.lift.1 hcq2
      (H.carrier_compl_mem_nhds hp.2) hF.normal hF.nonzero hd.locallyFinite hbd
  have hfine := eventually_fine hGs hF.lift.1.1 hcq2 hVc
    (fun p hp => H.carrier_compl_mem_nhds hp.2) β
  have hder : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ i, ∀ m ∈ Iic q, ∀ x ∈ C i, (φ i).symm x ∉ (d 0).carrier →
      ‖iteratedFDeriv ℝ m (fun y => blend χ j F (f z) ((φ i).symm y) - F ((φ i).symm y)) x‖ < ε := by
    refine eventually_all.2 fun i => (eventually_all_finite (finite_Iic q)).2 fun m hm => ?_
    have h1 := Metric.tendstoUniformlyOn_iff.1 (hcq' (φ i) (hφ i) (C i) (hC i).2 (hC i).1 m
      ((show m ≤ q from hm).trans (le_max_left _ _))) ε hε
    filter_upwards [h1] with z hz x hx hxd
    simpa using hz x ⟨hx, hxd⟩
  obtain ⟨z, ⟨hz1, hz2, hz3, hz4, hz5, hz6⟩, hl, hc, hfi, hdi, hde⟩ :=
    (hf.and (hlift.and (hcond.and (hfine.and
      ((H.eventually_dist hunif (η p₀) (hη0 p₀)).and hder))))).exists
  have hdis : ∀ p, dist (blend χ j F (f z) p) (F p) < η p := fun p => by
    by_cases hp : p ∈ K₂
    · exact (hdi p).trans_le (hp₀ hp)
    · rw [blend_of_zero (H.zero p hp), dist_self]
      exact hη0 p
  have ht : ∀ s ∉ j '' U₀, μ z s = transport (f z) ν s := fun s hs => hz6 s hs (notMem_empty s)
  rw [compl_empty] at hz4
  have hoff : ∀ p ∉ K₂ \ interior K₁,
      gam (blend χ j F (f z)) p = (gam F + (d 0).sq fun p => a p ^ 2) p := fun p hp =>
    H.metric_blend (hds 0) (fun q hq => extend_apply a hq) hzero hz1.1 hz2 hp
  refine ⟨blend χ j F (f z), newNormal j K₁ (blend χ j F (f z)) n (μ z), K₂ \ interior K₁, K₂,
    ⟨hl, ?_, ?_, ?_⟩, hVc, ?_, hK₂, fun p hp => ⟨blend_of_zero (H.zero p hp), H.newNormal_outer hp⟩,
    hoff, ?_, hdis, fun i x hx hxd m hm => hde i m hm x hx hxd⟩
  · exact H.nonzero_blend hz1 hz3 hl.1 fun p hp => (hc p hp).2.1
  · exact H.isUnitNormalOn_newNormal hz1 hz4 ht hl.1 fun p hp => (hc p hp).1
  · have h1 := H.boundary_blend hz1 hl.1 (fun m => hds m.succ) (fun i hi => hσJ i hi) hz5
      fun p hp => (hc p hp).2.2
    simpa only [zero_add] using h1
  · rw [Set.disjoint_left]
    exact fun p hp hpK => hp.2 (hKK₁ hpK)
  · refine tenClose_of_collar hVc β (d 0) (fun p hp => ?_) hfi hoff
    filter_upwards [H.carrier_compl_mem_nhds hp.2] with q hq
    rw [hzero q hq, sq, zero_mul]

end OpenStep

/-- One step on an open surface. The disk `j` is corrected exactly up to an error tensor that is supported
in a compact set `V` off a given compact set `K` and is small in the fine `C¹` topology. The map changes
only on a compact set, at each point `p` by less than `η p`, for a given positive continuous function `η`
(which may tend to zero at infinity), and by less than `ε` in `C^q` on the part of finitely many given
compact chart sets off the disk. (The support of the cut-off is chosen before the small parameter, so the
minimum of `η` on the support is available.) -/
theorem exists_open_step (h22 : ∀ q, 2 ≤ q → Lemma22At.{u} q) (h25 : Lemma25.{u}) {M : Type u}
    [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] (hM : IsOpenSurface M) {k : ℕ} {w : M → E k} (hw : Smooth w)
    {d : ℕ → CoordDisk M} (hd : Position d) {j : ℕ} {F n : M → E 4} (hF : OpenState w d j F n)
    {a : M → ℝ} (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) (hpos : ∀ p ∈ (d j).carrier, 0 < a p)
    (hzero : ∀ p ∉ (d j).carrier, a p = 0) (hhess : ∀ p ∈ (d j).closedDisk, 0 < (d j).hess (gam F) p)
    {K : Set M} (hK : IsCompact K) (hdK : (d j).closedDisk ⊆ K) (β : FineBound M)
    {η : M → ℝ} (hη : Continuous η) (hη0 : ∀ p, 0 < η p) {ε : ℝ} (hε : 0 < ε)
    (q : ℕ) {κ : Type} [Finite κ] (φ : κ → OpenPartialHomeomorph M (E 2)) (C : κ → Set (E 2))
    (hφ : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hC : ∀ i, IsCompact (C i) ∧ C i ⊆ (φ i).target) :
    ∃ (F' n' : M → E 4) (V K' : Set M), OpenState w d (j + 1) F' n' ∧ IsCompact V ∧ Disjoint V K ∧
      IsCompact K' ∧ (∀ p ∉ K', F' p = F p ∧ n' p = n p) ∧
      (∀ p ∉ V, gam F' p = (gam F + (d j).sq fun p => a p ^ 2) p) ∧
      β.TenClose (gam F + (d j).sq fun p => a p ^ 2) (gam F') ∧ (∀ p, dist (F' p) (F p) < η p) ∧
      ∀ i, ∀ x ∈ C i, (φ i).symm x ∉ (d j).carrier → ∀ m ≤ q,
        ‖iteratedFDeriv ℝ m (fun y => F' ((φ i).symm y) - F ((φ i).symm y)) x‖ < ε := by
  have hF' : OpenState w (fun i => d (j + i)) 0 F n :=
    ⟨hF.lift, hF.nonzero, hF.normal, by simpa only [zero_add] using hF.boundary⟩
  have hadd : StrictMono fun i : ℕ => j + i := fun _ _ h => Nat.add_lt_add_left h j
  obtain ⟨F', n', V, K', h1, h2⟩ := OpenStep.exists_first_step (h22 (max q 2) (le_max_right _ _)) h25
    hw (PreparedList.position_comp hd hadd) hF' ha hpos hzero hhess hK hdK β hη hη0 hε φ C hφ hC
  refine ⟨F', n', V, K', ⟨h1.lift, h1.nonzero, h1.normal, ?_⟩, h2⟩
  have h3 := h1.boundary
  simp only [zero_add] at h3
  simpa only [Nat.add_assoc, Nat.add_comm 1] using h3

/-- The step with a constant bound for the displacement. -/
theorem exists_open_step_const (h22 : ∀ q, 2 ≤ q → Lemma22At.{u} q) (h25 : Lemma25.{u}) {M : Type u}
    [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] (hM : IsOpenSurface M) {k : ℕ} {w : M → E k} (hw : Smooth w)
    {d : ℕ → CoordDisk M} (hd : Position d) {j : ℕ} {F n : M → E 4} (hF : OpenState w d j F n)
    {a : M → ℝ} (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) (hpos : ∀ p ∈ (d j).carrier, 0 < a p)
    (hzero : ∀ p ∉ (d j).carrier, a p = 0) (hhess : ∀ p ∈ (d j).closedDisk, 0 < (d j).hess (gam F) p)
    {K : Set M} (hK : IsCompact K) (hdK : (d j).closedDisk ⊆ K) (β : FineBound M) {ε : ℝ} (hε : 0 < ε)
    (q : ℕ) {κ : Type} [Finite κ] (φ : κ → OpenPartialHomeomorph M (E 2)) (C : κ → Set (E 2))
    (hφ : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hC : ∀ i, IsCompact (C i) ∧ C i ⊆ (φ i).target) :
    ∃ (F' n' : M → E 4) (V K' : Set M), OpenState w d (j + 1) F' n' ∧ IsCompact V ∧ Disjoint V K ∧
      IsCompact K' ∧ (∀ p ∉ K', F' p = F p ∧ n' p = n p) ∧
      (∀ p ∉ V, gam F' p = (gam F + (d j).sq fun p => a p ^ 2) p) ∧
      β.TenClose (gam F + (d j).sq fun p => a p ^ 2) (gam F') ∧ (∀ p, dist (F' p) (F p) < ε) ∧
      ∀ i, ∀ x ∈ C i, (φ i).symm x ∉ (d j).carrier → ∀ m ≤ q,
        ‖iteratedFDeriv ℝ m (fun y => F' ((φ i).symm y) - F ((φ i).symm y)) x‖ < ε :=
  exists_open_step h22 h25 hM hw hd hF ha hpos hzero hhess hK hdK β (continuous_const (y := ε))
    (fun _ => hε) hε q φ C hφ hC

end SurfaceEmbedding
