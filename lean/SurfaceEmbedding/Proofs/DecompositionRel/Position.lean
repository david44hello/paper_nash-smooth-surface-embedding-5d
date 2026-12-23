-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.DecompositionRel.Concat
public import SurfaceEmbedding.Proofs.DecompositionRel.Old
public import SurfaceEmbedding.Proofs.DecompositionRel.Radii

@[expose] public section

/-!
# The position conditions after a given list

The centres of the new disks are good for all coordinates of the given list. Then small generic radii and
linear parts give the position conditions for both lists together.
-/

namespace SurfaceEmbedding.DecompositionRel

open Set Topology Filter Metric Manifold MeasureTheory Decomposition Paper
open scoped ContDiff Manifold

universe u

section Covectors

/-- Two covectors that are not parallel have no common kernel. -/
lemma eq_zero_of_cross {ξ η : Cov} (h : cross ξ η ≠ 0) {y : E 2} (h1 : ∑ k, ξ k * y k = 0)
    (h2 : ∑ k, η k * y k = 0) : y = 0 := by
  rw [Fin.sum_univ_two] at h1 h2
  have e0 : cross ξ η * y 0 = 0 := by
    rw [cross]
    linear_combination η 1 * h1 - ξ 1 * h2
  have e1 : cross ξ η * y 1 = 0 := by
    rw [cross]
    linear_combination ξ 0 * h2 - η 0 * h1
  ext l
  fin_cases l
  · exact (mul_eq_zero.1 e0).resolve_left h
  · exact (mul_eq_zero.1 e1).resolve_left h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The differential of the first coordinate of a disk as a covector. -/
noncomputable def dxC (D : CoordDisk M) (p : M) : Cov := fun k => (D.dxL p : E 2 →L[ℝ] ℝ) (e k)

lemma dxC_apply (D : CoordDisk M) (p : M) (v : E 2) :
    (D.dxL p : E 2 →L[ℝ] ℝ) v = ∑ k, dxC D p k * v k :=
  (cov_apply (D.dxL p) v).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

lemma dxC_ne_zero [IsManifold (𝓡 2) ∞ M] {D : CoordDisk M} {p : M} (hp : p ∈ D.coord.source) :
    dxC D p ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := exists_dxL_ne hp
  exact hv ((dxC_apply D p v).trans (by simp [h]))

end Covectors

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  [T2Space M] {ι κ : Type}

section Exceptional

variable [LinearOrder ι]

/-- The crossings of the given circles and the points of `FieldsFinite`. -/
def excSet (d : ι → CoordDisk M) : Set M :=
  (⋃ q ∈ {q : ι × ι | q.1 < q.2}, (d q.1).circle ∩ (d q.2).circle) ∪
    ⋃ q ∈ {q : ι × ι | q.1 < q.2},
      {p ∈ (d q.2).circle ∩ (d q.1).closedDisk | (d q.1).dxL p ((d q.2).Y p) = 0}

lemma countable_excSet [Countable ι] {d : ι → CoordDisk M} (hd : Position d) (hf : FieldsFinite d) :
    (excSet d).Countable := by
  refine ((to_countable _).biUnion fun q hq => ?_).union ((to_countable _).biUnion fun q hq => ?_)
  · exact (finite_crossings _ _ (hd.transverse q.1 q.2 (ne_of_lt hq))).countable
  · exact (hf q.1 q.2 hq).countable

end Exceptional

/-- The relations between the given disks and the new circles for generic radii. -/
structure OldNew (d : ι → CoordDisk M) (S : Sys M κ) (σ : κ → ℝ) (Y : Set M) : Prop where
  pairs : ∀ i, ∀ j j', j ≠ j' → (d i).circle ∩ S.ci σ j ∩ S.ci σ j' = ∅
  finite : ∀ i j, ((d i).circle ∩ S.ci σ j).Finite
  transverse : ∀ i j, ∀ p ∈ (d i).circle ∩ S.ci σ j, ∀ v : E 2, (d i).dρ p v = 0 →
    inner ℝ ((S.tri j).φ p - (S.tri j).c) (mfderiv (𝓡 2) (𝓡 2) (S.tri j).φ p v : E 2) = 0 → v = 0
  critical : ∀ i j, {p ∈ S.ci σ j ∩ (d i).closedDisk | ∃ v : E 2, v ≠ 0 ∧
    inner ℝ ((S.tri j).φ p - (S.tri j).c) (mfderiv (𝓡 2) (𝓡 2) (S.tri j).φ p v : E 2) = 0 ∧
      ((d i).dxL p : E 2 →L[ℝ] ℝ) v = 0}.Finite
  avoid : ∀ p ∈ Y, ∀ j, p ∉ S.ci σ j

/-- Generic radii after a given list. -/
theorem exists_radii_rel [Countable ι] [Countable κ] (d : ι → CoordDisk M) (S : Sys M κ)
    (hc : ∀ i j, volume (badR (nf (d i) (S.tri j).φ) (dom (d i) (S.tri j).φ) (S.tri j).c) = 0)
    {ε : κ → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ (S.tri i).δ) {Y : Set M} (hY : Y.Countable) :
    ∃ σ : κ → ℝ, (∀ i, 0 < σ i ∧ σ i < ε i) ∧ OldNew d S σ Y ∧
      (∀ i j, i ≠ j → (S.tri i).Reg (S.rad σ i) (S.tri j) (S.rad σ j) ∨
        (S.tri j).Reg (S.rad σ j) (S.tri i) (S.rad σ i)) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → S.ci σ i ∩ S.ci σ j ∩ S.ci σ k = ∅ := by
  choose T hT1 hT2 hT3 using fun i => exists_oldTri (d i)
  let B : κ → Set ℝ := fun j => (⋃ i, (T i).critVals (S.tri j) (d i).radius) ∪
    ((⋃ i, badR (nf (d i) (S.tri j).φ) (dom (d i) (S.tri j).φ) (S.tri j).c) ∪
      (fun p => ‖(S.tri j).φ p - (S.tri j).c‖ ^ 2) '' Y)
  have hB : ∀ j, volume (B j) = 0 := fun j =>
    measure_union_null (measure_iUnion_null fun i =>
      Tri.volume_critVals (d i).radius_pos.le (hT3 i).ge)
      (measure_union_null (measure_iUnion_null fun i => hc i j) ((hY.image _).measure_zero _))
  have hregO : ∀ i j ρ, ρ ≤ (S.tri j).R + (S.tri j).δ → ρ ^ 2 ∉ B j →
      (T i).Reg (d i).radius (S.tri j) ρ := fun i j ρ h1 h2 =>
    Tri.reg_of_notMem h1 fun h => h2 (Or.inl (mem_iUnion.2 ⟨i, h⟩))
  have hfinO : ∀ i j ρ, ρ ≤ (S.tri j).R + (S.tri j).δ → ρ ^ 2 ∉ B j →
      ((d i).circle ∩ (S.tri j).circ ρ).Finite := by
    intro i j ρ h1 h2
    rw [circle_eq (hT1 i) (hT2 i)]
    exact (hregO i j ρ h1 h2).finite (d i).radius_pos (hT3 i).ge h1
  obtain ⟨σ, hσ, hσB, hreg, htriple, hOσ⟩ := exists_radii S hε hB (O := ⋃ i, (d i).circle) (by
    intro j x _ hx1 hx
    rw [iUnion_inter]
    exact countable_iUnion fun i =>
      (hfinO i j _ (add_le_add_right (hx1.le.trans (hε j).2) _) hx).countable)
  have hρ : ∀ i, 0 < S.rad σ i ∧ S.rad σ i ≤ (S.tri i).R + (S.tri i).δ := fun i =>
    ⟨add_pos (S.tri i).R_pos (hσ i).1, add_le_add_right ((hσ i).2.le.trans (hε i).2) _⟩
  refine ⟨σ, hσ, ⟨?_, ?_, ?_, ?_, ?_⟩, hreg, htriple⟩
  · intro i j j' hj
    refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
    exact (hOσ j j' hj).subset ⟨⟨mem_iUnion.2 ⟨i, hp.1.1⟩, hp.1.2⟩, hp.2⟩
  · exact fun i j => hfinO i j _ (hρ j).2 (hσB j)
  · rintro i j p ⟨hi, hj⟩ v hvi hvj
    rw [circle_eq (hT1 i) (hT2 i)] at hi
    exact (hregO i j _ (hρ j).2 (hσB j)).eq_zero (v := v) (d i).radius_pos (hT3 i).ge (hρ j).2 hi hj
      ((dρ_iff (hT1 i) (hT2 i) p v).1 hvi) hvj
  · intro i j
    exact finite_critical_old (D := d i) (hρ j).1 (hρ j).2 fun h =>
      hσB j (Or.inr (Or.inl (mem_iUnion.2 ⟨i, h⟩)))
  · exact fun p hp j hj =>
      hσB j (Or.inr (Or.inr ⟨p, hp, congrArg (· ^ 2) ((Tri.mem_circ (hρ j).2).1 hj).2⟩))

section New

variable [LinearOrder κ] {S : Sys M κ} {σ : κ → ℝ} {a : κ → E 2}
  {h0 : ∀ i, 0 < σ i} {h1 : ∀ i, σ i < (S.tri i).δ} {h2 : ∀ i, ‖a i‖ < (S.tri i).δ}

omit [T2Space M] [LinearOrder κ] in
/-- The kernel of the differential of the first coordinate of a new disk. -/
lemma cross_Y {i : κ} {p : M} {ξ : Cov} (hξ : cross ξ (S.pc i (a i) p) ≠ 0)
    (hp : p ∈ ((S.tri i).disk (S.dir i) (σ i) (a i) (h0 i) (h1 i) (h2 i)).closedDisk) :
    ∑ k, ξ k * ((S.tri i).disk (S.dir i) (σ i) (a i) (h0 i) (h1 i) (h2 i)).Y p k ≠ 0 := by
  intro h
  set D := (S.tri i).disk (S.dir i) (σ i) (a i) (h0 i) (h1 i) (h2 i) with hD
  have hs : p ∈ ((S.tri i).phaseChart (S.dir i) (a i) (h2 i)).source := D.image_subset hp
  have h4 := CoordDisk.dxL_Y D hs
  exact h4.2 (eq_zero_of_cross hξ h ((Tri.dxL_apply hs (D.Y p)).symm.trans h4.1))

/-- The position conditions for the new disks. -/
theorem position_new (hreg : ∀ i j, i ≠ j → (S.tri i).Reg (S.rad σ i) (S.tri j) (S.rad σ j) ∨
      (S.tri j).Reg (S.rad σ j) (S.tri i) (S.rad σ i))
    (htriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → S.ci σ i ∩ S.ci σ j ∩ S.ci σ k = ∅)
    (hbad : ∀ i j, a i ∉ (S.tri j).badLin (S.tri i) (S.rad σ j) ((S.tri i).α (S.dir i)))
    (hcross : ∀ i j k, i ≠ j → j ≠ k → ∀ p ∈ S.ci σ j ∩ S.ci σ k, p ∈ (S.tri i).big →
      p ∈ (S.tri j).big → cross (S.pc i (a i) p) (S.pc j (a j) p) ≠ 0) :
    Position fun i => (S.tri i).disk (S.dir i) (σ i) (a i) (h0 i) (h1 i) (h2 i) := by
  set d' := fun i => (S.tri i).disk (S.dir i) (σ i) (a i) (h0 i) (h1 i) (h2 i) with hd'
  have hρ : ∀ i, 0 < S.rad σ i ∧ S.rad σ i ≤ (S.tri i).R + (S.tri i).δ := fun i =>
    ⟨add_pos (S.tri i).R_pos (h0 i), add_le_add_right (h1 i).le _⟩
  have hbig : ∀ i, (d' i).closedDisk ⊆ (S.tri i).big := fun i => Tri.closedDisk_subset_big
  have hsrc : ∀ i, ∀ p ∈ (d' i).closedDisk,
      p ∈ ((S.tri i).phaseChart (S.dir i) (a i) (h2 i)).source := fun i p hp => (d' i).image_subset hp
  have hcirc : ∀ i, (d' i).circle ⊆ (d' i).closedDisk := fun i => image_mono sphere_subset_closedBall
  have hcrit : ∀ i j, {p ∈ (d' j).circle ∩ (d' i).closedDisk | ∃ v : E 2, v ≠ 0 ∧
      (d' j).dρ p v = 0 ∧ (d' i).dxL p v = 0}.Finite := by
    intro i j
    refine (Tri.finite_critical_disk (hρ j).1 (hρ j).2 (hbad i j)).subset ?_
    rintro p ⟨⟨hp, hp'⟩, v, hv, hv1, hv2⟩
    exact ⟨⟨hp, hbig i hp'⟩, v, hv, (dρ_eq (d' j) p v).1 hv1,
      (Tri.dxL_apply (hsrc i p hp') v).symm.trans hv2⟩
  refine ⟨S.lf.subset hbig, ?_, ?_, fun i j _ => hcrit i j, ?_, ?_⟩
  · rintro i j hij p ⟨hi, hj⟩ v hvi hvj
    have hvi' := (dρ_eq (d' i) p v).1 hvi
    have hvj' := (dρ_eq (d' j) p v).1 hvj
    rcases hreg i j hij with h | h
    · exact h.eq_zero (v := v) (hρ i).1 (hρ i).2 (hρ j).2 hi hj hvi' hvj'
    · exact h.eq_zero (v := v) (hρ j).1 (hρ j).2 (hρ i).2 hj hi hvj' hvi'
  · intro i j k hij hjk
    exact htriple i j k hij.ne (hij.trans hjk).ne hjk.ne
  · rintro i j k hij _ hjk p ⟨⟨hj, hk⟩, hi⟩ hzero
    exact cross_Y (hcross i j k hij.ne hjk p ⟨hj, hk⟩ (hbig i hi) (hbig j (hcirc j hj))) (hcirc j hj)
      ((Tri.dxL_apply (hsrc i p hi) ((d' j).Y p)).symm.trans hzero)
  · intro i
    refine (hcrit i i).subset ?_
    rintro p ⟨hp, hp'⟩
    have h4 := CoordDisk.dxL_Y (d' i) (hsrc i p (hcirc i hp))
    exact ⟨⟨hp, hcirc i hp⟩, _, h4.2, hp', h4.1⟩

end New

/-- The linear parts of a new disk for which its phase is parallel to a given coordinate at a point
of `X`. -/
def oldBad (d : ι → CoordDisk M) (S : Sys M κ) (X : Set M) (j : κ) : Set (E 2) :=
  ⋃ i, ⋃ p ∈ {p ∈ X | p ∈ (d i).closedDisk ∧ p ∈ (S.tri j).big},
    {a : E 2 | cross (dxC (d i) p) (S.pc j a p) = 0}

omit [T2Space M] in
lemma volume_oldBad [Countable ι] (d : ι → CoordDisk M) (S : Sys M κ) {X : Set M}
    (hX : X.Countable) (j : κ) : volume (oldBad d S X j) = 0 := by
  refine measure_iUnion_null fun i => ?_
  refine (measure_biUnion_null_iff (hX.mono fun p hp => hp.1)).2 fun p hp => ?_
  exact Tri.volume_parallel ((S.tri j).α (S.dir j)) ((S.tri j).big_subset hp.2.2)
    (dxC_ne_zero ((d i).image_subset hp.2.1))

omit [T2Space M] [IsManifold (𝓡 2) ∞ M] in
lemma cross_ne_of_notMem_oldBad {d : ι → CoordDisk M} {S : Sys M κ} {X : Set M} {j : κ} {a : E 2}
    (ha : a ∉ oldBad d S X j) {i : ι} {p : M} (hp : p ∈ X) (hi : p ∈ (d i).closedDisk)
    (hj : p ∈ (S.tri j).big) : cross (dxC (d i) p) (S.pc j a p) ≠ 0 := fun h =>
  ha (mem_iUnion.2 ⟨i, mem_biUnion (x := p) ⟨hp, hi, hj⟩ h⟩)

/-- The crossings of the new circles with each other and with the given circles. -/
def crossSet (d : ι → CoordDisk M) (S : Sys M κ) (σ : κ → ℝ) : Set M :=
  {p | (∃ j k, j ≠ k ∧ p ∈ S.ci σ j ∩ S.ci σ k) ∨ ∃ i j, p ∈ (d i).circle ∩ S.ci σ j}

omit [T2Space M] [IsManifold (𝓡 2) ∞ M] in
lemma countable_crossSet [Countable ι] [Countable κ] {d : ι → CoordDisk M} {S : Sys M κ} {σ : κ → ℝ}
    (h : ∀ i j, i ≠ j → (S.ci σ i ∩ S.ci σ j).Finite)
    (h' : ∀ i j, ((d i).circle ∩ S.ci σ j).Finite) : (crossSet d S σ).Countable := by
  have h1 : (⋃ j, ⋃ k, ⋃ _ : j ≠ k, S.ci σ j ∩ S.ci σ k).Countable :=
    countable_iUnion fun j => countable_iUnion fun k => countable_iUnion fun hjk =>
      (h j k hjk).countable
  have h2 : (⋃ i, ⋃ j, (d i).circle ∩ S.ci σ j).Countable :=
    countable_iUnion fun i => countable_iUnion fun j => (h' i j).countable
  refine (h1.union h2).mono ?_
  rintro p (⟨j, k, hjk, hp⟩ | ⟨i, j, hp⟩)
  · exact Or.inl (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hjk, hp⟩⟩⟩)
  · exact Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, hp⟩⟩)

/-- Generic linear parts after a given list: at the crossings of the new circles with each other and with the
given circles the new phases are not parallel to each other or to the given coordinates. -/
theorem exists_linear_rel [Countable ι] [Countable κ] {d : ι → CoordDisk M} {S : Sys M κ} {ε : κ → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ (S.tri i).δ) {σ : κ → ℝ} (hσ : ∀ i, 0 < σ i ∧ σ i < ε i) {Y : Set M}
    (hON : OldNew d S σ Y) (hreg : ∀ i j, i ≠ j →
      (S.tri i).Reg (S.rad σ i) (S.tri j) (S.rad σ j) ∨
        (S.tri j).Reg (S.rad σ j) (S.tri i) (S.rad σ i)) :
    ∃ a : κ → E 2, (∀ i, ‖a i‖ < ε i) ∧
      (∀ i j, a i ∉ (S.tri j).badLin (S.tri i) (S.rad σ j) ((S.tri i).α (S.dir i))) ∧
      (∀ i j k, i ≠ j → j ≠ k → ∀ p ∈ S.ci σ j ∩ S.ci σ k, p ∈ (S.tri i).big →
        p ∈ (S.tri j).big → cross (S.pc i (a i) p) (S.pc j (a j) p) ≠ 0) ∧
      ∀ i j, ∀ p, ((∃ k, j ≠ k ∧ p ∈ S.ci σ k) ∨ ∃ i', p ∈ (d i').circle) → p ∈ S.ci σ j →
        p ∈ (d i).closedDisk → p ∈ (S.tri j).big → cross (dxC (d i) p) (S.pc j (a j) p) ≠ 0 := by
  have hρ : ∀ i, 0 < S.rad σ i ∧ S.rad σ i ≤ (S.tri i).R + (S.tri i).δ := fun i =>
    ⟨add_pos (S.tri i).R_pos (hσ i).1, add_le_add_right ((hσ i).2.le.trans (hε i).2) _⟩
  have hfin : ∀ i j, i ≠ j → (S.ci σ i ∩ S.ci σ j).Finite := by
    intro i j hij
    rcases hreg i j hij with h | h
    · exact h.finite (hρ i).1 (hρ i).2 (hρ j).2
    · rw [inter_comm]
      exact h.finite (hρ j).1 (hρ j).2 (hρ i).2
  have hX : (crossSet d S σ).Countable := countable_crossSet hfin hON.finite
  obtain ⟨a, ha, haB, hbad, hcross⟩ := exists_linear_parts S hε hρ hX (volume_oldBad d S hX)
  refine ⟨a, ha, hbad, ?_, ?_⟩
  · intro i j k hij hjk p hp hi hj
    have hpX : p ∈ crossSet d S σ := Or.inl ⟨j, k, hjk, hp⟩
    exact hcross i j hij p hpX hi hj
  · intro i j p hp hj hi hj'
    have hpX : p ∈ crossSet d S σ := by
      rcases hp with ⟨k, hjk, hk⟩ | ⟨i', hi'⟩
      · exact Or.inl ⟨j, k, hjk, hj, hk⟩
      · exact Or.inr ⟨i', j, hi', hj⟩
    exact cross_ne_of_notMem_oldBad (haB j) hpX hi hj'

variable [LinearOrder ι] [LinearOrder κ] [Finite ι] [Finite κ]

/-- Arbitrarily small parameters satisfy the position conditions together with a given list. -/
theorem exists_position {d : ι → CoordDisk M} (hd : Position d) (hf : FieldsFinite d) (S : Sys M κ)
    (hc : ∀ i j, volume (badR (nf (d i) (S.tri j).φ) (dom (d i) (S.tri j).φ) (S.tri j).c) = 0)
    {ε : κ → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ (S.tri i).δ) :
    ∃ θ : κ → ℝ × E 2, (∀ i, 0 < (θ i).1 ∧ (θ i).1 < ε i ∧ ‖(θ i).2‖ < ε i) ∧
      ∀ (h0 : ∀ i, 0 < (θ i).1) (h1 : ∀ i, (θ i).1 < (S.tri i).δ)
        (h2 : ∀ i, ‖(θ i).2‖ < (S.tri i).δ),
        Position (fun i => (S.tri i).disk (S.dir i) (θ i).1 (θ i).2 (h0 i) (h1 i) (h2 i)) ∧
        Position (concat d fun i =>
          (S.tri i).disk (S.dir i) (θ i).1 (θ i).2 (h0 i) (h1 i) (h2 i)) := by
  obtain ⟨σ, hσ, hON, hreg, htriple⟩ := exists_radii_rel d S hc hε (countable_excSet hd hf)
  obtain ⟨a, ha, hbad, hcross, hold⟩ := exists_linear_rel hε hσ hON hreg
  refine ⟨fun i => (σ i, a i), fun i => ⟨(hσ i).1, (hσ i).2, ha i⟩, fun h0 h1 h2 => ?_⟩
  set d' := fun i => (S.tri i).disk (S.dir i) (σ i) (a i) (h0 i) (h1 i) (h2 i) with hd'
  have hnew : Position d' := position_new hreg htriple hbad hcross
  have hcirc : ∀ i, (d' i).circle ⊆ (d' i).closedDisk := fun i => image_mono sphere_subset_closedBall
  have hkey : ∀ i j p, ((∃ k, j ≠ k ∧ p ∈ S.ci σ k) ∨ ∃ i', p ∈ (d i').circle) → p ∈ (d' j).circle →
      p ∈ (d i).closedDisk → (d i).dxL p ((d' j).Y p) ≠ 0 := by
    intro i j p hp hj hi hzero
    have h3 := hold i j p hp hj hi (Tri.closedDisk_subset_big (hcirc j hj))
    exact cross_Y (h0 := h0) (h1 := h1) (h2 := h2) h3 (hcirc j hj)
      ((dxC_apply (d i) p ((d' j).Y p)).symm.trans hzero)
  refine ⟨hnew, position_concat hd hnew ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun i j p hp v hvi hvj => hON.transverse i j p hp v hvi ((dρ_eq (d' j) p v).1 hvj)
  · intro i i' j hi
    refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
    exact hON.avoid p (Or.inl (mem_biUnion (x := (i, i')) hi hp.1)) j hp.2
  · exact fun i j j' hj => hON.pairs i j j' hj.ne
  · intro i j
    refine (hON.critical i j).subset ?_
    rintro p ⟨hp, v, hv, hv1, hv2⟩
    exact ⟨hp, v, hv, (dρ_eq (d' j) p v).1 hv1, hv2⟩
  · rintro i i' j hi p ⟨⟨hp, hj⟩, hp'⟩
    refine ⟨fun h => ?_, hkey i j p (Or.inr ⟨i', hp⟩) hj hp'⟩
    exact hON.avoid p (Or.inr (mem_biUnion (x := (i, i')) hi ⟨⟨hp, hp'⟩, h⟩)) j hj
  · rintro i j k hjk p ⟨⟨hj, hk⟩, hp⟩
    exact hkey i j p (Or.inl ⟨k, hjk, hk⟩) hj hp

end SurfaceEmbedding.DecompositionRel
