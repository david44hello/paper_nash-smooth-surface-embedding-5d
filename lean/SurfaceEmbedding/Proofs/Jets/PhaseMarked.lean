-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Jets.Invariant
public import SurfaceEmbedding.Proofs.Jets.CrossTest

@[expose] public section

/-!
# The conditions at the marked points

At a marked point we add a large multiple of the squared distance along the normal, cut off on a small
ball. This gives all conditions at the point.
-/

namespace SurfaceEmbedding.Jets

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {κ ι : Type*} [LinearOrder ι] {N : Net M κ} {F n F' : M → E 4} {d : ι → CoordDisk M} {P O C : Set M}
  {β : FineBound M}

omit [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] in
/-- A cutoff in a chart near a compact set of the surface. -/
theorem exists_chart_cutoff {ψ : OpenPartialHomeomorph M (E 2)} {S W : Set M} (hS : IsCompact S)
    (hSψ : S ⊆ ψ.source) (hW : IsOpen W) (hSW : S ⊆ W) :
    ∃ (ζ : E 2 → ℝ) (K : Set (E 2)), ContDiff ℝ ∞ ζ ∧ IsCompact K ∧ K ⊆ ψ.target ∧
      (∀ x ∈ K, ψ.symm x ∈ W) ∧ (∀ x ∉ K, ζ x = 0) ∧ (∀ x, 0 ≤ ζ x) ∧
      ∀ p ∈ S, ζ =ᶠ[𝓝 (ψ p)] 1 := by
  obtain ⟨ζ, K, h1, h2, h3, h4, h5, h6⟩ := exists_cutoff (S := ψ '' S)
    (W := ψ.target ∩ ψ.symm ⁻¹' W) (hS.image_of_continuousOn (ψ.continuousOn.mono hSψ))
    (ψ.isOpen_inter_preimage_symm hW) (by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨ψ.map_source (hSψ hp), by rw [mem_preimage, ψ.left_inv (hSψ hp)]; exact hSW hp⟩)
  exact ⟨ζ, K, h1, h2, fun x hx => (h3 hx).1, fun x hx => (h3 hx).2, h4, h5,
    fun p hp => h6 _ (mem_image_of_mem ψ hp)⟩

omit [LinearOrder ι] in
/-- For a large constant all conditions hold at one point. -/
theorem exists_constant {S : Set ι} (hS : S.Finite) (B : E 2 → E 2 → E 4) (A : E 2 →L[ℝ] E 2)
    {Y : ι → E 2} (hY : ∀ i ∈ S, A (Y i) ≠ 0) {ν m : E 4} (hν : ‖ν‖ = 1) (hm : 0 < inner ℝ ν m) :
    ∃ c : ℝ, (∀ i ∈ S, 0 < inner ℝ (B (Y i) (Y i) + (inner ℝ (A (Y i)) (A (Y i)) * c) • ν) m) ∧
      ∀ i ∈ S, ∀ j ∈ S, 0 < cross3 (B (Y i) (Y i) + (inner ℝ (A (Y i)) (A (Y i)) * c) • ν)
        (B (Y j) (Y j) + (inner ℝ (A (Y j)) (A (Y j)) * c) • ν)
        (B (Y i) (Y j) + (inner ℝ (A (Y i)) (A (Y j)) * c) • ν) := by
  have hpos : ∀ i ∈ S, 0 < inner ℝ (A (Y i)) (A (Y i)) := fun i hi => real_inner_self_pos.2 (hY i hi)
  have h1 : ∀ᶠ c : ℝ in atTop, ∀ i ∈ S,
      0 < inner ℝ (B (Y i) (Y i) + (inner ℝ (A (Y i)) (A (Y i)) * c) • ν) m := by
    refine (eventually_all_finite hS).2 fun i hi => ?_
    filter_upwards [eventually_add_mul_pos (inner ℝ (B (Y i) (Y i)) m) (mul_pos (hpos i hi) hm)]
      with c hc
    rw [inner_add_left, real_inner_smul_left]
    linarith
  have h2 : ∀ᶠ c : ℝ in atTop, ∀ i ∈ S, ∀ j ∈ S,
      0 < cross3 (B (Y i) (Y i) + (inner ℝ (A (Y i)) (A (Y i)) * c) • ν)
        (B (Y j) (Y j) + (inner ℝ (A (Y j)) (A (Y j)) * c) • ν)
        (B (Y i) (Y j) + (inner ℝ (A (Y i)) (A (Y j)) * c) • ν) := by
    refine (eventually_all_finite hS).2 fun i hi => (eventually_all_finite hS).2 fun j hj => ?_
    filter_upwards [eventually_cross3_pos hν (hpos i hi) (hpos j hj) (inner ℝ (A (Y i)) (A (Y j)))
      (B (Y i) (Y i)) (B (Y j) (Y j)) (B (Y i) (Y j))] with c hc
    simpa only [mul_comm] using hc
  obtain ⟨c, h3, h4⟩ := (h1.and h2).exists
  exact ⟨c, h3, h4⟩

variable [T2Space M]

/-- The step at one marked point. -/
theorem marked_step (h : Ctx N F n d P O) (h' : Ok N β C F F') {p : M} (hp : p ∈ marked d) {W : Set M}
    (hW : IsOpen W) (hpW : p ∈ W) (hWP : Disjoint W P) (hWC : Disjoint W C) :
    ∃ F'', Ok N β C F F'' ∧ Good d n F'' p ∧ (∀ q ∉ W, F'' q = F' q) ∧
      ∀ q ∉ W, F'' =ᶠ[𝓝 q] F' := by
  have hpP := h.marked_notMem hp
  set ψ := chartAt (E 2) p with hψ'
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hps : p ∈ ψ.source := mem_chart_source (E 2) p
  have hF' := h.imm' h'
  obtain ⟨ζ, K, z1, z2, z3, z4, z5, z6, z7⟩ := exists_chart_cutoff (ψ := ψ) (S := {p}) (W := W)
    isCompact_singleton (by simpa using hps) hW (by simpa using hpW)
  have hζp := z7 p rfl
  have hpK : ψ p ∈ K := by
    by_contra hK
    have h1 := hζp.eq_of_nhds
    rw [z5 _ hK] at h1
    exact zero_ne_one h1
  -- the constant
  set S : Set ι := {i | p ∈ (d i).circle} with hS
  have hSf : S.Finite := (locallyFinite_circle h.position).point_finite p
  have hYn : ∀ i ∈ S, dch ψ p ((d i).Y p) ≠ 0 := fun i hi =>
    dch_Y_ne_zero hψ (closedDisk_subset_coord _ (circle_subset_closedDisk _ hi)) hps
  obtain ⟨c, c1, c2⟩ := exists_constant hSf (secondForm F' p) (dch ψ p) (Y := fun i => (d i).Y p) hYn
    ((h.unitNormal h').2 p hpP) (h.inner_pos h' hpP)
  -- the bump
  set σ : E 2 → E 2 := fun x => x - ψ p with hσ
  have hσs : ContDiff ℝ ∞ σ := contDiff_id.sub contDiff_const
  have hD : BumpData F' (transport F' n) ψ K σ (fun x => c * ζ x) :=
    h.bumpData h' hψ z2 z3 (fun x hx => disjoint_left.1 hWP (z4 x hx)) hσs (contDiff_const.mul z1)
      fun x hx => by rw [z5 x hx, mul_zero]
  have hdisj : Disjoint (ψ.symm '' K) C := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact disjoint_left.1 hWC (z4 x hx)
  have hev := (h'.eventually h.imm.1 hD.fam hdisj).and (eventually_mem_nhdsWithin (a := (0 : ℝ)))
  obtain ⟨r, hr, hr0⟩ := hev.exists
  have hoff : ∀ q ∉ W, q ∉ ψ.symm '' K := by
    rintro _ hq ⟨x, hx, rfl⟩
    exact hq (z4 x hx)
  refine ⟨_, hr, ?_, fun q hq => hD.fam.off r q (hoff q hq), fun q hq =>
    hD.fam.eventuallyEq (hoff q hq) r⟩
  have hF'' := h.imm' hr
  have hdσ : ∀ v, fderiv ℝ σ (ψ p) v = v := fun v => by
    rw [hσ, fderiv_sub_const, fderiv_fun_id]
    rfl
  have key : ∀ v w, secondForm (addChart F' ψ (bumpFun (transport F' n) ψ σ (fun x => c * ζ x) r)) p v w =
      secondForm F' p v w + (inner ℝ (dch ψ p v) (dch ψ p w) * c) • transport F' n p := by
    intro v w
    rw [secondForm_eq hF'' hψ hps, secondForm_eq hF' hψ hps,
      hD.sform_at_zero hpK (sub_self _) hr0, hdσ, hdσ, ψ.left_inv hps, hζp.eq_of_nhds]
    simp
  refine ⟨fun i hi => ?_, fun i j _ hi hj => ?_⟩
  · rw [pur, key]
    exact c1 i hi
  · rw [crossTest_eq, key, key, key]
    exact c2 i hi j hj

variable [SecondCountableTopology M]

/-- All marked points outside `O` can be treated, with locally finite small changes. -/
theorem exists_marked (h : Ctx N F n d P O) (hC : IsClosed C) (hCO : C ⊆ O) :
    ∃ F₁, Ok N β C F F₁ ∧ ∀ p ∈ marked d, Good d n F₁ p := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 2)
  set Z : Set M := marked d \ O with hZ
  have hZm : Z ⊆ marked d := sdiff_subset
  have hlf : LocallyFinite fun q : Z => ({(q : M)} : Set M) := locallyFinite_marked h.position hZm
  have : Countable Z := countable_univ_iff.1 (hlf.countable_univ fun q => singleton_nonempty _)
  obtain ⟨U, u1, u2, u3⟩ := exists_locallyFinite_nhds hlf
  have hW : ∀ q : Z, ∃ W : Set M, IsOpen W ∧ (q : M) ∈ W ∧ W ⊆ U q ∧ Disjoint W P ∧ Disjoint W C ∧
      ∀ q' ∈ marked d, q' ≠ q → q' ∉ W := by
    intro q
    refine ⟨U q ∩ Pᶜ ∩ Cᶜ ∩ (marked d \ {(q : M)})ᶜ, ?_, ⟨⟨⟨u2 q rfl, h.marked_notMem (hZm q.2)⟩,
      fun hqC => q.2.2 (hCO hqC)⟩, fun hq => hq.2 rfl⟩, fun x hx => hx.1.1.1, ?_, ?_, ?_⟩
    · exact (((u1 q).inter h.isClosed_P.isOpen_compl).inter hC.isOpen_compl).inter
        (isClosed_of_subset_marked h.position sdiff_subset).isOpen_compl
    · exact disjoint_left.2 fun x hx => hx.1.1.2
    · exact disjoint_left.2 fun x hx => hx.1.2
    · exact fun q' hq' hne hx => hx.2 ⟨hq', hne⟩
  choose W w1 w2 w3 w4 w5 w6 using hW
  obtain ⟨F₁, hF₁⟩ := exists_limit u3
    (fun F' => Ok N β C F F' ∧ ∀ p ∈ marked d, p ∈ O → Good d n F' p)
    (fun (q : Z) F' => Good d n F' q) (F₀ := F) ⟨Ok.refl h.imm.1, fun p _ hp => h.good p hp⟩ (by
      rintro q F' ⟨h1, h2⟩
      obtain ⟨F'', g1, g2, g3, g4⟩ := marked_step h h1 (hZm q.2) (w1 q) (w2 q) (w4 q) (w5 q)
      refine ⟨F'', ⟨g1, fun p hp hpO => ?_⟩, g2, fun p hp => g3 p fun hpW => hp (w3 q hpW),
        fun j hj => ?_⟩
      · exact (h2 p hp hpO).congr (g4 p (w6 q p hp fun he => q.2.2 (he ▸ hpO)))
      · by_cases hjq : j = q
        · rw [hjq]; exact g2
        · exact hj.congr (g4 j (w6 q j (hZm j.2) fun he => hjq (Subtype.ext he))))
  refine ⟨F₁, Ok.of_local fun p => ?_, fun p hp => ?_⟩
  · obtain ⟨F', h1, -, h2⟩ := hF₁ p ∅
    exact ⟨F', h1.1, h2⟩
  · by_cases hpO : p ∈ O
    · obtain ⟨F', h1, -, h2⟩ := hF₁ p ∅
      exact (h1.2 p hp hpO).congr h2
    · obtain ⟨F', -, h1, h2⟩ := hF₁ p {⟨p, hp, hpO⟩}
      exact (h1 _ (Finset.mem_singleton_self _)).congr h2

end SurfaceEmbedding.Jets
