-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.OpenStep
public import SurfaceEmbedding.Proofs.ClosedAssembly
public import SurfaceEmbedding.Proofs.OpenLimit.Metric

@[expose] public section

/-!
# Proposition 2.1 for open surfaces, and in both cases

Lemma 2.4 gives a sequence of disks for the metric `γ(F)` and the residual tensor `g - γ(F)`.
Lemma 2.5 prepares the immersion on all circles. Then the disks are corrected one after the other.
The changes are so small that the maps converge smoothly on compact sets, that the lift of the
limit is an embedding, and that the limit is close to the given map.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

namespace OpenLimit

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- Before the first step no operator has occurred. -/
lemma metric_zero (T : Ten M) (A : ℕ → Ten M) : T = T + ∑ i ∈ Finset.Iio 0, A i := by
  have h : (Finset.Iio 0 : Finset ℕ) = ∅ := rfl
  funext p
  rw [h, Finset.sum_empty]
  exact (add_zero (T p)).symm

omit [ChartedSpace (E 2) M] in
lemma exists_lower_bound {η : M → ℝ} (hη : Continuous η) (h0 : ∀ p, 0 < η p) {C : Set M}
    (hC : IsCompact C) : ∃ ε > 0, ∀ p ∈ C, ε ≤ η p := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun p hp => absurd hp (notMem_empty p)⟩
  · obtain ⟨p, -, hp⟩ := hC.exists_isMinOn hne hη.continuousOn
    exact ⟨η p, h0 p, fun q hq => hp hq⟩

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M]

/-- The immersion is prepared by Lemma 2.5, with the strict inequalities of Lemma 2.4 preserved. -/
lemma exists_preparation (h25 : Lemma25.{u}) {S : Ten M} (hS : IsSmoothSym S) {F n : M → E 4}
    {k : ℕ} {w : M → E k} (hw : Smooth w) (hF : LiftEmb w F) (hn : IsUnitNormalOn F n univ)
    {d : ℕ → CoordDisk M} {b : ℕ → M → ℝ} {lam : ℕ → E 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hD : IsDecomposition (gam F) (S - gam F) (S - gam F) d b lam)
    (hcov : ∀ p, ∃ i, p ∈ (d i).carrier) {η : M → ℝ} (hη : Continuous η) (h0 : ∀ p, 0 < η p) :
    ∃ F' n' : M → E 4, OpenState w d 0 F' n' ∧ Good d b lam S (gam F') ∧
      ∀ p, dist (F' p) (F p) < η p / 2 := by
  obtain ⟨δ, hδ, hgood⟩ := exists_good_tolerance hD hS (isSmoothSym_gam hF.1.1)
    ⟨hD.ell_pos, hD.hess_pos⟩
  choose ε hε hle using fun i => exists_lower_bound hη h0 (d i).isCompact_closedDisk
  have hpos : ∀ i, 0 < min (ε i / 2) (δ i) := fun i => lt_min (half_pos (hε i)) (hδ i)
  obtain ⟨F', n', hF', hnz, hn', hb', hmc, htc, -, -⟩ := h25 M F n k w ℕ d ∅ ∅ ∅ hw hF
    finite_empty (empty_subset _) isClosed_empty isOpen_empty (empty_subset _)
    (by rwa [compl_empty]) hD.position (fun i => empty_disjoint _)
    (fun p hp => hp.elim) (ClosedAssembly.boundaryOn_empty F n d) (fun i p hp => hp.2.elim)
    (diskBound d hD.position.locallyFinite _ hpos)
  refine ⟨F', n', ⟨hF', hnz, by rwa [compl_empty] at hn', by simpa only [zero_add] using hb'⟩,
    hgood _ (isSmoothSym_gam hF'.1.1) fun i => (closeOn_of_tenClose htc i).mono (min_le_right _ _),
    fun p => ?_⟩
  obtain ⟨i, hi⟩ := hcov p
  have hi' := (d i).carrier_subset hi
  have h1 : ‖F' ((d i).coord.symm ((d i).coord p)) - F ((d i).coord.symm ((d i).coord p))‖ <
      min (ε i / 2) (δ i) := (hmc i ((d i).coord p) (mem_image_of_mem _ hi')).1
  rw [(d i).coord.left_inv ((d i).image_subset hi')] at h1
  rw [dist_eq_norm]
  have h2 := h1.trans_le (min_le_left _ _)
  have h3 := hle i p hi'
  linarith

end OpenLimit

open OpenLimit

/-- Proposition 2.1 for open surfaces, as a limit of the steps. -/
theorem proposition21_open (h22 : ∀ q, 2 ≤ q → Lemma22At.{u} q) (h24 : Lemma24.{u})
    (h25 : Lemma25.{u}) (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] (hM : IsOpenSurface M) (g : Met M)
    (F n : M → E 4) (k : ℕ) (w : M → E k) (hw : Smooth w) (hF : LiftEmb w F) (hs : Short g F)
    (hn : IsUnitNormalOn F n univ) {η : M → ℝ} (hη : Continuous η) (h0 : ∀ p, 0 < η p) :
    ∃ f : M → E 4, LiftEmb w f ∧ Iso g f ∧ ∀ p, dist (f p) (F p) < η p := by
  rcases isEmpty_or_nonempty M with hE | hE
  · exact ⟨F, hF, ⟨hF.1.1, fun p => isEmptyElim p⟩, fun p => isEmptyElim p⟩
  let S : Ten M := fun p => g.inner p
  have hS : IsSmoothSym S := isSmoothSym_met g
  have hγ : IsSmoothSym (gam F) := isSmoothSym_gam hF.1.1
  obtain ⟨d, b, lam, hD, -⟩ := (h24 M (gam F) (S - gam F) {univ} hγ hF.1.isPos_gam (hS.sub hγ)
    (short_iff.1 hs).2 (by simp) (by simp)).2 hM hE
  have hcov := exists_mem_carrier_nat hD hγ hF.1.isPos_gam
  obtain ⟨F₀, n₀, hst, hg, hclose⟩ := exists_preparation h25 hS hw hF hn hD hcov hη h0
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E 2) M
  let : MetricSpace M := hF.2.comapMetricSpace _
  let K : CompactExhaustion M := default
  have hsep : ∀ (F : M → E 4) (j : ℕ), LiftEmb w F → ∃ c > 0, ∀ p ∈ K j, ∀ q,
      1 / ((j : ℝ) + 1) ≤ dist p q → c ≤ dist (F p, w p) (F q, w q) := fun F j hL =>
    exists_separation hL.2 (K.isCompact j) (by positivity)
  obtain ⟨c, hc, hc'⟩ := hsep F₀ 0 hst.lift
  obtain ⟨x, hx0, hB, hR⟩ := exists_sequence_of_step
    (P := Before w d b lam S (fun p q => dist p q) fun j => K j) (R := Change d η)
    (exists_change h22 h25 hM hw hD hS hsep hη h0) (x₀ := ⟨F₀, n₀, gam F₀, c⟩)
    ⟨hst, isSmoothSym_gam hst.lift.1.1, hg, metric_zero _ _, hc, hc'⟩
  obtain ⟨f, hf⟩ := exists_limit_point hR
  have hfs := smooth_limit hB hD.position.locallyFinite hcov hR hf
  have hfg := gam_limit hB hD hS hcov hR hf
  have hiso : Iso g f := iso_iff.2 ⟨hfs, hfg⟩
  refine ⟨f, ⟨⟨hfs, hiso.injective_dmap⟩, ?_⟩, hiso, fun p => ?_⟩
  · refine isEmbedding_limit (L := fun j p => ((x j).F p, w p)) (K := fun j => K j)
      (c := fun j => (x j).c) ((ContMDiff.continuous hfs).prodMk (ContMDiff.continuous hw))
      (fun p => ?_) (fun j => (hB j).c_pos) (fun j => (hB j).separation) fun j p => ?_
    · obtain ⟨i, hi⟩ := K.exists_mem p
      exact ⟨i, fun j hj => K.subset hj hi⟩
    · rw [Prod.dist_eq, dist_self]
      exact max_le (dist_limit_c hR hf j p) (by have := (hB j).c_pos; positivity)
  · have h1 := dist_limit_eta hR hf p
    rw [hx0, dist_comm] at h1
    have h2 := dist_triangle (f p) (F₀ p) (F p)
    have h3 := hclose p
    linarith

/-- Proposition 2.1. -/
theorem proposition21 (h22 : ∀ q, 2 ≤ q → Lemma22At.{u} q) (h24 : Lemma24.{u}) (h25 : Lemma25.{u}) :
    Proposition21.{u} := by
  intro M _ _ _ _ _ hM g F n k w hw hF hs hn η hη h0
  by_cases hc : CompactSpace M
  · have h1 : ∃ ε > 0, ∀ p, ε ≤ η p := by
      rcases isEmpty_or_nonempty M with hM | hM
      · exact ⟨1, one_pos, fun p => isEmptyElim p⟩
      · obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hη.continuousOn
        exact ⟨η p, h0 p, fun q => hp (mem_univ q)⟩
    obtain ⟨ε, hε, hle⟩ := h1
    obtain ⟨f, h2, h3, h4, h5⟩ := proposition21_closed (lemma23 (h22 2 le_rfl)) h24 h25 M g F n k w hw
      hF hs hn hε
    exact ⟨f, h2, h3, fun p => (h4 p).trans_le (hle p), fun _ => h5⟩
  · obtain ⟨f, h2, h3, h4⟩ := proposition21_open h22 h24 h25 M (hM.resolve_left hc) g F n k w hw hF hs
      hn hη h0
    exact ⟨f, h2, h3, h4, fun h => absurd h hc⟩

end SurfaceEmbedding
