-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Assembly
public import SurfaceEmbedding.Proofs.Decomposition.System

@[expose] public section

/-!
# Lemma 2.4: the decomposition of a positive tensor

The system of all blocks satisfies the conditions at the parameter zero. Small generic parameters keep
the conditions and give the position conditions. The disks are then numbered in their order.
-/

namespace SurfaceEmbedding.Decomposition

open Set Topology Filter Metric Manifold Paper
open scoped ContDiff Manifold

universe u

section Transfer

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The position conditions for a renumbered family. -/
lemma position_comp {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {d : ι → CoordDisk M}
    (h : Position d) (e : κ ≃o ι) : Position (d ∘ e) where
  locallyFinite := h.locallyFinite.comp_injective e.injective
  transverse _ _ hij := h.transverse _ _ (e.injective.ne hij)
  no_triple _ _ _ hij hjk := h.no_triple _ _ _ (e.lt_iff_lt.2 hij) (e.lt_iff_lt.2 hjk)
  critical _ _ hij := h.critical _ _ (e.lt_iff_lt.2 hij)
  crossing _ _ _ hij hik hjk := h.crossing _ _ _ (e.lt_iff_lt.2 hij) (e.lt_iff_lt.2 hik)
    (e.injective.ne hjk)
  tangency _ := h.tangency _

/-- A decomposition stays a decomposition when its members are renumbered in the same order. -/
theorem isDecomposition_comp {ι κ : Type} [LinearOrder ι] [LocallyFiniteOrderBot ι] [LinearOrder κ]
    [LocallyFiniteOrderBot κ] {γ h h' : Ten M} {d : ι → CoordDisk M} {b : ι → M → ℝ}
    {lam : ι → E 2 → Matrix (Fin 2) (Fin 2) ℝ} (H : IsDecomposition γ h h' d b lam) (e : κ ≃o ι) :
    IsDecomposition γ h h' (d ∘ e) (b ∘ e) (lam ∘ e) where
  position := position_comp H.position e
  smooth_b i := H.smooth_b _
  pos_b i := H.pos_b _
  zero_b i := H.zero_b _
  smooth_lam i := H.smooth_lam _
  sum_eq T hT p := by
    rw [H.sum_eq T hT p]
    exact (finsum_comp_equiv e.toEquiv (f := fun i => diskOp (d i) (b i) (lam i) T p)).symm
  ell_pos i := H.ell_pos _
  hess_pos i := by
    have h1 : ∑ j ∈ Finset.Iio i, diskOp (d (e j)) (b (e j)) (lam (e j)) h' =
        ∑ j ∈ Finset.Iio (e i), diskOp (d j) (b j) (lam j) h' := by
      refine Finset.sum_bij (fun j _ => e j) (fun j hj => ?_) (fun j _ k _ hjk => e.injective hjk)
        (fun j hj => ?_) fun j _ => rfl
      · exact Finset.mem_Iio.2 (e.lt_iff_lt.2 (Finset.mem_Iio.1 hj))
      · refine ⟨e.symm j, Finset.mem_Iio.2 ?_, e.apply_symm_apply j⟩
        rw [← e.lt_iff_lt, e.apply_symm_apply]
        exact Finset.mem_Iio.1 hj
    simp only [Function.comp_apply, h1]
    exact H.hess_pos _

end Transfer

/-- Lemma 2.4 with an index set in lexicographic order. -/
theorem exists_decomposition {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] {γ h : Ten M}
    (hγ : IsSmoothSym γ) (hγpos : IsPos γ) (hh : IsSmoothSym h) (hhpos : IsPos h) {ψ : M → ℝ}
    (hψ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ψ) (hψ0 : ∀ p, 0 ≤ ψ p) {𝒰 : Set (Set M)}
    (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) (hcov : ⋃₀ 𝒰 = univ) :
    ∃ (N m : ℕ → ℕ) (K : Idx N m → Set M) (d : Idx N m → CoordDisk M) (b : Idx N m → M → ℝ)
      (lam : Idx N m → E 2 → Matrix (Fin 2) (Fin 2) ℝ),
      IsDecomposition γ h (fun p => ψ p • h p) d b lam ∧ (∀ i, ∃ U ∈ 𝒰, (d i).closedDisk ⊆ U) ∧
      (∀ i, (K i).Nonempty ∧ IsCompact (K i)) ∧ LocallyFinite K ∧ ∀ p, ∃ i, p ∈ K i := by
  obtain ⟨N, m, S, hcover, hsub, hgood⟩ := exists_system hγ hγpos hh hhpos hψ hψ0 h𝒰 hcov
  have hh' : IsSmoothSym (fun p => ψ p • h p : Ten M) := isSmoothSym_smul hh hψ
  obtain ⟨ε, hε, hε'⟩ := Sys.exists_perturb hγ hh hh' hgood
  obtain ⟨θ, hθ, hpos⟩ := S.exists_position hε
  have h0 : ∀ i, 0 < (θ i).1 := fun i => (hθ i).1
  have h1 : ∀ i, (θ i).1 < (S.tri i).δ := fun i => (hθ i).2.1.trans_le (hε i).2
  have h2 : ∀ i, ‖(θ i).2‖ < (S.tri i).δ := fun i => (hθ i).2.2.trans_le (hε i).2
  refine ⟨N, m, fun i => (S.tri i).big, _, _, _, S.isDecomposition hγ hh' h0 h1 h2 hcover
    (hε' θ fun i => ⟨by rw [abs_of_pos (h0 i)]; exact (hθ i).2.1, (hθ i).2.2⟩)
    (hpos h0 h1 h2), fun i => ?_, fun i => ⟨?_, (S.tri i).isCompact_big⟩, S.lf, hcover⟩
  · obtain ⟨U, hU, hU'⟩ := hsub i
    exact ⟨U, hU, Tri.closedDisk_subset_big.trans hU'⟩
  · refine ⟨_, (S.tri i).c, mem_closedBall_self ?_, rfl⟩
    linarith [(S.tri i).R_pos, (S.tri i).δ_pos]

end SurfaceEmbedding.Decomposition

namespace SurfaceEmbedding

open Set Topology Filter Manifold Decomposition
open scoped ContDiff Manifold

universe u

/-- Lemma 2.4. -/
theorem lemma24 : Paper.Lemma24.{u} := by
  intro M _ _ _ _ _ γ h 𝒰 hγ hγpos hh hhpos h𝒰 hcov
  constructor
  · intro _ ψ hψ hψ0
    obtain ⟨N, m, K, d, b, lam, hd, hsub, hK, hlf, -⟩ :=
      exists_decomposition hγ hγpos hh hhpos hψ hψ0 h𝒰 hcov
    have hfin : Finite (Idx N m) := by
      refine Set.finite_univ_iff.1 (hlf.finite_nonempty_of_compact.subset fun i _ => (hK i).1)
    have : Fintype (Idx N m) := Fintype.ofFinite _
    let e : Fin (Fintype.card (Idx N m)) ≃o Idx N m := Fintype.orderIsoFinOfCardEq _ rfl
    exact ⟨_, _, _, _, isDecomposition_comp hd e, fun i => hsub (e i)⟩
  · intro hopen hne
    obtain ⟨N, m, K, d, b, lam, hd, hsub, hK, -, hcover⟩ :=
      exists_decomposition (ψ := fun _ => 1) hγ hγpos hh hhpos contMDiff_const
        (fun _ => zero_le_one) h𝒰 hcov
    have h1 : (fun p => (1 : ℝ) • h p : Ten M) = h := funext fun p => one_smul ℝ (h p)
    rw [h1] at hd
    have hinf : Infinite (Idx N m) := by
      by_contra hf
      rw [not_infinite_iff_finite] at hf
      have hc : CompactSpace M := by
        refine ⟨?_⟩
        have h2 : (univ : Set M) = ⋃ i, K i := (eq_univ_of_forall fun p => mem_iUnion.2 (hcover p)).symm
        rw [h2]
        exact isCompact_iUnion fun i => (hK i).2
      obtain ⟨p⟩ := hne
      exact hopen p isClosed_connectedComponent.isCompact
    obtain ⟨e⟩ := exists_orderIso_nat (ι := Idx N m)
    exact ⟨_, _, _, isDecomposition_comp hd e, fun i => hsub (e i)⟩

end SurfaceEmbedding
