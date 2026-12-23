-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CoreJoin.Joint

@[expose] public section

/-!
# The regions and the second list

The closure of `{ψ ≠ 0}` lies in the open set `{ψ ≠ 0} ∪ U`. Between them there are two open sets, a small
one for the new disks and a larger one that also contains all points where the boundary conditions are not
known. The new disks that do not meet the closure of `{ψ ≠ 0}` are omitted.
-/

namespace SurfaceEmbedding.CoreJoin

open Set Topology Manifold Filter Paper ClosedAssembly
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

/-- The two open sets and the cutoff function. -/
lemma exists_regions [T2Space M] [SecondCountableTopology M] [CompactSpace M] {g : Met M}
    {F n : M → E 4} {P : Set M} {ι : Type} [Fintype ι] [LinearOrder ι] {d : ι → CoordDisk M}
    {b : ι → M → ℝ} {ψ : M → ℝ} {h : Ten M} {U O : Set M} (hC : IsCore g F n P d b ψ h U O) :
    ∃ (W V : Set M) (ζ : M → ℝ), IsOpen W ∧ closure {q | ψ q ≠ 0} ⊆ W ∧ closure W ⊆ V ∧ Oᶜ ⊆ V ∧
      IsOpen V ∧ Disjoint P V ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ζ ∧ (∀ p, 0 ≤ ζ p) ∧
      (∀ p ∈ V, ψ p = 0 → ζ p = 1) ∧ closure {p | ζ p ≠ 0} ⊆ U := by
  have hψ : Continuous ψ := hC.smooth_ψ.continuous
  have hΩ : IsOpen ({q | ψ q ≠ 0} ∪ U) := (isOpen_ne_fun hψ continuous_const).union hC.isOpen_U
  obtain ⟨W, hW, hZW, hWΩ⟩ := normal_exists_closure_subset isClosed_closure hΩ hC.overlap
  have hOΩ : Oᶜ ⊆ {q | ψ q ≠ 0} ∪ U := fun q hq => by
    by_contra h1
    rw [mem_union, not_or] at h1
    exact hq (hC.cover q (not_not.1 h1.1) h1.2)
  obtain ⟨V, hV, hWV, hVΩ⟩ := normal_exists_closure_subset
    (isClosed_closure.union hC.isOpen_O.isClosed_compl) hΩ (union_subset hWΩ hOΩ)
  have hcl : IsClosed (closure V ∩ {q | ψ q = 0}) :=
    isClosed_closure.inter (isClosed_eq hψ continuous_const)
  obtain ⟨ζ, h0, h1, h2⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 2) (n := (⊤ : ℕ∞))
    hC.isOpen_U.isClosed_compl hcl (disjoint_left.2 fun q hq hq' =>
      (hVΩ hq'.1).elim (fun h3 => h3 hq'.2) hq)
  refine ⟨W, V, ζ, hW, hZW, subset_union_left.trans hWV, subset_union_right.trans hWV, hV, ?_,
    ζ.contMDiff, fun p => (h2 p).1, fun p hp hp' =>
      h1.self_of_nhdsSet p ⟨subset_closure hp, hp'⟩, fun p hp => ?_⟩
  · refine disjoint_left.2 fun p hp hpV => (hVΩ (subset_closure hpV)).elim ?_ (hC.centers_U p hp)
    exact fun h3 => h3 (hC.centers_ψ p hp)
  · by_contra hpU
    have h3 : ∀ᶠ q in 𝓝 p, ζ q = 0 := eventually_nhdsSet_iff_forall.1 h0 p hpU
    obtain ⟨q, hq, hq'⟩ := (mem_closure_iff_frequently.1 hp).and_eventually h3 |>.exists
    exact hq hq'

section Second

variable {γ h : Ten M} {ψ : M → ℝ} {N : ℕ} {d' : Fin N → CoordDisk M} {b' : Fin N → M → ℝ}
  {lam' : Fin N → E 2 → Matrix (Fin 2) (Fin 2) ℝ}

/-- The disk meets the closure of `{ψ ≠ 0}`. -/
def Meets (ψ : M → ℝ) (d' : Fin N → CoordDisk M) (j : Fin N) : Prop :=
  ¬ Disjoint (d' j).closedDisk (closure {q | ψ q ≠ 0})

variable (hD : IsDecomposition γ h (fun p => ψ p • h p) d' b' lam')
include hD

omit [IsManifold (𝓡 2) ∞ M] in
/-- The operator of an omitted disk vanishes on tensors that vanish where `ψ = 0`. -/
lemma diskOp_omitted {T : Ten M} (h0 : ∀ p, ψ p = 0 → T p = 0) (j : Fin N) (hj : ¬ Meets ψ d' j) :
    diskOp (d' j) (b' j) (lam' j) T = 0 := by
  funext p
  refine diskOp_apply_zero (d' j) (lam' j) (hD.zero_b j) fun hp => h0 p ?_
  by_contra hψ
  exact disjoint_left.1 (not_not.1 hj) ((d' j).carrier_subset hp) (subset_closure hψ)

set_option synthInstance.maxHeartbeats 100000 in
omit [IsManifold (𝓡 2) ∞ M] in
/-- The kept disks give the identity on tensors that vanish where `ψ = 0`. -/
lemma sum_kept [Fintype {j // Meets ψ d' j}] {T : Ten M} (hT : ∀ p v w, T p v w = T p w v)
    (h0 : ∀ p, ψ p = 0 → T p = 0) :
    ∑ j : {j // Meets ψ d' j}, diskOp (d' j) (b' j) (lam' j) T = T := by
  rw [sum_part (Meets ψ d') (fun j => diskOp (d' j) (b' j) (lam' j) T) (diskOp_omitted hD h0)]
  funext p
  rw [Finset.sum_apply, ← finsum_eq_sum_of_fintype]
  exact (hD.sum_eq T hT p).symm

set_option synthInstance.maxHeartbeats 100000 in
omit [IsManifold (𝓡 2) ∞ M] in
lemma hess_kept [Fintype {j // Meets ψ d' j}] (j : {j // Meets ψ d' j}) :
    ∀ p ∈ (d' j).closedDisk, 0 < (d' j).hess (γ + ∑ l : {j // Meets ψ d' j} with l < j,
      diskOp (d' l) (b' l) (lam' l) (smulT ψ h)) p := by
  rw [sum_part_lt (Meets ψ d') (fun j => diskOp (d' j) (b' j) (lam' j) (smulT ψ h))
    (diskOp_omitted hD fun p hp => smulT_eq_zero h hp) j, Finset.filter_gt_eq_Iio]
  exact hD.hess_pos j.1

end Second

omit [IsManifold (𝓡 2) ∞ M] in
/-- The metric of the map with the fixed terms is positive definite. -/
lemma isPos_add_sum {ι : Type*} [Fintype ι] {F : M → E 4} (hF : Imm F) (d : ι → CoordDisk M)
    (b : ι → M → ℝ) : IsPos (gam F + ∑ i, (d i).sq fun q => b i q ^ 2) := by
  intro p v hv
  have h1 : 0 ≤ (∑ i, (d i).sq fun q => b i q ^ 2) p v v := by
    rw [Finset.sum_apply, sum_apply, sum_apply]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg (b i p))
      (mul_self_nonneg ((d i).dxL p v))
  exact add_pos_of_pos_of_nonneg (hF.isPos_gam p v hv) h1

/-- The operators of the fixed list with the cutoff. -/
lemma exists_fixed_forms (hfix : FixedInverse.{u}) [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] {ι : Type} [Fintype ι] [LinearOrder ι] {d : ι → CoordDisk M} {b : ι → M → ℝ}
    {U : Set M} (hL : FixedList d b U) (hU : IsOpen U) {ζ : M → ℝ}
    (hζ : closure {p | ζ p ≠ 0} ⊆ U) : ∃ μ : ι → E 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i, ∃ O : Set (E 2), IsOpen O ∧ (d i).coord '' (d i).closedDisk ⊆ O ∧
        ∀ j k, ContDiffOn ℝ ∞ (fun x => μ i x j k) O) ∧
      ∀ T : Ten M, (∀ p v w, T p v w = T p w v) → (∀ p, ζ p = 0 → T p = 0) →
        ∑ i, diskOp (d i) (b i) (μ i) T = T := by
  obtain ⟨μ, h1, h2⟩ := hfix M ι d b U _ hL hU isClosed_closure.isCompact hζ
  refine ⟨μ, h1, fun T hT h0 => funext fun p => ?_⟩
  by_cases hp : p ∈ closure {p | ζ p ≠ 0}
  · exact (h2 T hT p hp).symm
  · have h3 : T p = 0 := h0 p (not_not.1 fun h4 => hp (subset_closure h4))
    rw [h3, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => diskOp_apply_zero (d i) (μ i) (hL.zero_b i) fun _ => h3

end SurfaceEmbedding.CoreJoin
