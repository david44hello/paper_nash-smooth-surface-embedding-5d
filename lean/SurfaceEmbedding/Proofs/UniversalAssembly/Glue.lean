-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.UniversalAssembly.Components
public import SurfaceEmbedding.Proofs.Isotopy
public import SurfaceEmbedding.Proofs.LowerBound

@[expose] public section

/-!
# The connected components of a surface, and embeddings of all of them together
-/

namespace SurfaceEmbedding.UniversalAssembly

open Set Topology Manifold Filter TopologicalSpace
open scoped Manifold ContDiff

section Parts

variable {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M]

/-- A connected component, as an open set. -/
def part (c : ConnectedComponents M) : Opens M :=
  ⟨ConnectedComponents.mk ⁻¹' {c},
    (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe⟩

theorem mem_part (p : M) : p ∈ part (ConnectedComponents.mk p) := mem_singleton _

theorem eq_of_mem_part (c : ConnectedComponents M) (p : M) (hp : p ∈ part c) :
    ConnectedComponents.mk p = c := hp

theorem coe_part (p : M) :
    (part (ConnectedComponents.mk p) : Set M) = connectedComponent p :=
  connectedComponents_preimage_singleton

theorem connectedSpace_part (c : ConnectedComponents M) : ConnectedSpace (part c) := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  have h : IsConnected (part (ConnectedComponents.mk p) : Set M) := by
    rw [coe_part]
    exact isConnected_connectedComponent
  exact isConnected_iff_connectedSpace.mp h

theorem compactSpace_part [CompactSpace M] (c : ConnectedComponents M) : CompactSpace (part c) :=
  isCompact_iff_compactSpace.mp
    ((isClosed_discrete {c}).preimage ConnectedComponents.continuous_coe).isCompact

theorem countable_components [SecondCountableTopology M] : Countable (ConnectedComponents M) := by
  have : SeparableSpace (ConnectedComponents M) :=
    ConnectedComponents.isQuotientMap_coe.separableSpace
  exact separableSpace_iff_countable.mp inferInstance

/-- Points of different components keep a positive distance under an injective map. -/
theorem exists_separation [CompactSpace M] {X : Type*} [MetricSpace X] {Φ : M → X}
    (hΦ : Continuous Φ) (hinj : Function.Injective Φ) :
    ∃ δ > 0, ∀ p p' : M, ConnectedComponents.mk p ≠ ConnectedComponents.mk p' →
      δ ≤ dist (Φ p) (Φ p') := by
  have h1 : Continuous fun z : M × M => (ConnectedComponents.mk z.1, ConnectedComponents.mk z.2) :=
    (ConnectedComponents.continuous_coe.comp continuous_fst).prodMk
      (ConnectedComponents.continuous_coe.comp continuous_snd)
  have h2 : IsCompact {z : M × M | ConnectedComponents.mk z.1 ≠ ConnectedComponents.mk z.2} :=
    ((isClosed_discrete {w : ConnectedComponents M × ConnectedComponents M | w.1 ≠ w.2}).preimage
      h1).isCompact
  obtain ⟨δ, hδ, h3⟩ := h2.exists_forall_le' (f := fun z : M × M => dist (Φ z.1) (Φ z.2)) (a := 0)
    ((hΦ.comp continuous_fst).dist (hΦ.comp continuous_snd)).continuousOn
    fun z hz => dist_pos.mpr fun h => hz (congrArg _ (hinj h))
  exact ⟨δ, hδ, fun p p' h => h3 (p, p') h⟩

end Parts

/-- A continuous map that embeds the parts of an open partition into disjoint open sets, each of
which meets only the image of its own part, is an embedding. -/
theorem isEmbedding_of_parts {M X κ : Type*} [TopologicalSpace M] [TopologicalSpace X] {q : M → κ}
    {W : κ → Opens M} (hW : ∀ p, p ∈ W (q p)) {F : M → X} (hF : Continuous F) {V : κ → Set X}
    (hV : ∀ c, IsOpen (V c)) (hFV : ∀ p c, F p ∈ V c ↔ q p = c)
    (he : ∀ c, IsEmbedding fun x : W c => F x) : IsEmbedding F := by
  have hmem : ∀ p p', F p' ∈ V (q p) → p' ∈ W (q p) := fun p p' h => (hFV p' (q p)).mp h ▸ hW p'
  refine ⟨isInducing_iff_nhds.mpr fun p => le_antisymm hF.continuousAt.le_comap fun s hs => ?_,
    fun p p' h => ?_⟩
  · have h1 : (Subtype.val : W (q p) → M) ⁻¹' s ∈ 𝓝 (⟨p, hW p⟩ : W (q p)) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hs
    rw [(he (q p)).isInducing.nhds_eq_comap] at h1
    obtain ⟨t, ht, hts⟩ := mem_comap.mp h1
    refine mem_comap.mpr ⟨t ∩ V (q p), inter_mem ht ((hV _).mem_nhds ((hFV _ _).mpr rfl)), ?_⟩
    intro p' hp'
    exact hts (show (⟨p', hmem p p' hp'.2⟩ : W (q p)) ∈ _ from hp'.1)
  · have h1 : F p' ∈ V (q p) := h ▸ (hFV p (q p)).mpr rfl
    exact congrArg Subtype.val ((he (q p)).injective (a₁ := ⟨p, hW p⟩) (a₂ := ⟨p', hmem p p' h1⟩) h)

section Translate

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {n : ℕ}

theorem dmap_add_const {f : M → E n} (hf : Smooth f) (a : E n) (p : M) :
    dmap (fun p => f p + a) p = dmap f p := by
  have h1 := mfderiv_add (hf.mdifferentiableAt p)
    (mdifferentiableAt_const (I := 𝓡 2) (I' := 𝓡 n) (c := a) (x := p))
  rw [mfderiv_const] at h1
  exact h1.trans (add_zero _)

variable [IsManifold (𝓡 2) ∞ M]

theorem isoEmb_add_const {g : Met M} {f : M → E n} (hf : IsoEmb g f) (a : E n) :
    IsoEmb g fun p => f p + a := by
  refine ⟨⟨ContMDiff.add hf.1.1 contMDiff_const, fun p v w => ?_⟩,
    (Homeomorph.addRight a).isEmbedding.comp hf.2⟩
  rw [dmap_add_const hf.1.1]
  exact hf.1.2 p v w

theorem short_smul {g : Met M} {f : M → E n} (hf : Short g f) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    Short g fun p => c • f p := by
  refine ⟨hf.1.const_mul c, fun p v hv => ?_⟩
  rw [hf.1.dmap_const_mul]
  change inner ℝ (c • dmap f p v) (c • dmap f p v) < _
  rw [inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc]
  refine lt_of_le_of_lt ?_ (hf.2 p v hv)
  exact mul_le_of_le_one_left real_inner_self_nonneg (by nlinarith)

omit [IsManifold (𝓡 2) ∞ M] in
theorem smEmb_smul {f : M → E n} (hf : SmEmb f) {c : ℝ} (hc : 0 < c) :
    SmEmb fun p => c • f p := by
  obtain ⟨H, -, -, h1, h2⟩ := Isotopic.smul hf hc
  exact h1 ▸ h2 1 (right_mem_Icc.mpr zero_le_one)

end Translate

section Balls

/-- The centres of the balls that receive the components. -/
noncomputable def ctr (i : ℕ) : E 5 := (4 * (i : ℝ)) • EuclideanSpace.single 0 1

theorem dist_ctr (i j : ℕ) : dist (ctr i) (ctr j) = 4 * |(i : ℝ) - j| := by
  rw [dist_eq_norm, ctr, ctr, ← sub_smul, norm_smul, ← mul_sub, norm_mul]
  simp

theorem mem_ball_ctr {x : E 5} (hx : ‖x‖ < 1) (i j : ℕ) :
    x + ctr i ∈ Metric.ball (ctr j) 2 ↔ i = j := by
  have h1 : dist (x + ctr i) (ctr i) < 1 := by rwa [dist_eq_norm, add_sub_cancel_right]
  constructor
  · intro h
    have h2 := dist_triangle_left (ctr i) (ctr j) (x + ctr i)
    rw [dist_ctr] at h2
    have h3 : |(i : ℝ) - j| < 1 := by
      have := Metric.mem_ball.mp h
      linarith
    have h4 : |(i : ℤ) - j| < 1 := by exact_mod_cast h3
    have h5 := Int.abs_lt_one_iff.mp h4
    omega
  · rintro rfl
    exact Metric.mem_ball.mpr (h1.trans one_lt_two)

end Balls

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  [SecondCountableTopology M]

/-- Embeddings of all components into the unit ball give an embedding of the surface. -/
theorem exists_isoEmb_of_parts [LocallyConnectedSpace M] (g : Met M)
    (h : ∀ c : ConnectedComponents M, ∃ f : part c → E 5,
      IsoEmb (restrict g (part c)) f ∧ ∀ x, ‖f x‖ < 1) :
    ∃ f : M → E 5, IsoEmb g f := by
  choose f hf hn using h
  have := countable_components (M := M)
  obtain ⟨i, hi⟩ := exists_injective_nat (ConnectedComponents M)
  have h1 : ∀ c, IsoEmb (restrict g (part c)) fun x => f c x + ctr (i c) :=
    fun c => isoEmb_add_const (hf c) _
  have h2 : Iso g (glue mem_part fun c x => f c x + ctr (i c)) :=
    iso_glue eq_of_mem_part fun c => (h1 c).1
  refine ⟨_, h2, isEmbedding_of_parts mem_part h2.1.continuous
    (V := fun c => Metric.ball (ctr (i c)) 2) (fun _ => Metric.isOpen_ball) (fun p c => ?_)
    fun c => ?_⟩
  · exact (mem_ball_ctr (hn _ _) _ _).trans hi.eq_iff
  · rw [glue_val eq_of_mem_part]
    exact (h1 c).2

end SurfaceEmbedding.UniversalAssembly
