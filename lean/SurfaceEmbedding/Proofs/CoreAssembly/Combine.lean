-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CoreAssembly.Congr
public import SurfaceEmbedding.Proofs.CoreAssembly.Centres

@[expose] public section

/-!
# The situations at all centres together

The data around the centres have disjoint supports. The lists of fixed disks are put one after the other, in
the lexicographic order. The functions `ψ` and the tensors `h` are glued.
-/

namespace SurfaceEmbedding.CoreAssembly

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

section Tensors

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The tensor of a disk vanishes where its coefficient vanishes. -/
lemma sq_eq_zero (d : CoordDisk M) {a : M → ℝ} {q : M} (h : a q = 0) : d.sq a q = 0 := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  change a q * (d.dxL q v * d.dxL q w) = 0
  rw [h, zero_mul]

/-- The deficit solves the equation for the metric where `T` vanishes. -/
lemma eq_sub_of_metric {A B T C : E 2 →L[ℝ] E 2 →L[ℝ] ℝ} {t : ℝ} (h : A = B + T + t • C) (hT : T = 0)
    (ht : t = 1) : C = A - B := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have h1 : A v w = B v w + T v w + t * C v w := congrArg (fun X : E 2 →L[ℝ] E 2 →L[ℝ] ℝ => X v w) h
  have h2 : T v w = 0 := congrArg (fun X : E 2 →L[ℝ] E 2 →L[ℝ] ℝ => X v w) hT
  change C v w = A v w - B v w
  rw [h1, h2, ht]
  ring

lemma metric_of_deficit (A B : E 2 →L[ℝ] E 2 →L[ℝ] ℝ) : A = B + 0 + (1 : ℝ) • (A - B) := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  change A v w = B v w + 0 + 1 * (A v w - B v w)
  ring

lemma zero_smul_form (A : E 2 →L[ℝ] E 2 →L[ℝ] ℝ) : (0 : ℝ) • A = 0 := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  change 0 * A v w = 0
  ring

lemma isSmoothSym_zero : IsSmoothSym (0 : Ten M) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => contDiffOn_const (c := (0 : ℝ))⟩

open Classical in
/-- A smooth tensor that vanishes near the edge of an open set, extended by zero. -/
lemma isSmoothSym_ite {T : Ten M} (hT : IsSmoothSym T) {W C : Set M} (hW : IsOpen W) (hC : IsClosed C)
    (hCW : C ⊆ W) (h0 : ∀ q ∈ W, q ∉ C → T q = 0) :
    IsSmoothSym (fun q => if q ∈ W then T q else 0 : Ten M) := by
  refine ⟨fun q v w => ?_, fun φ hφ i j x hx => ContDiffAt.contDiffWithinAt ?_⟩
  · by_cases hq : q ∈ W
    · simpa only [hq, ite_true] using hT.1 q v w
    · simp only [hq, ite_false]
      rfl
  · have hs := φ.continuousAt_symm hx
    by_cases hq : φ.symm x ∈ W
    · refine ((hT.2 φ hφ i j).contDiffAt (φ.open_target.mem_nhds hx)).congr_of_eventuallyEq ?_
      filter_upwards [hs.eventually (hW.mem_nhds hq)] with y hy
      have hy' : φ.symm y ∈ W := hy
      simp only [tenMat, hy', ite_true]
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hs.eventually (hC.isOpen_compl.mem_nhds fun h => hq (hCW h))] with y hy
      have hy' : (if φ.symm y ∈ W then T (φ.symm y) else 0) = 0 := by
        by_cases hyW : φ.symm y ∈ W
        · rw [ite_eq_left hyW, h0 _ hyW hy]
        · rw [ite_eq_right hyW]
      simp only [tenMat, hy']
      rfl

variable [IsManifold (𝓡 2) ∞ M]

lemma isSmoothSym_sum {ι : Type*} (S : Finset ι) {T : ι → Ten M} (hT : ∀ i, IsSmoothSym (T i)) :
    IsSmoothSym (∑ i ∈ S, T i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isSmoothSym_zero
  | insert i S hi ih => simpa only [Finset.sum_insert hi] using (hT i).add ih

end Tensors

section Sums

variable {m : ℕ} {N : Fin m → ℕ}

/-- The index set of all lists, in the lexicographic order. -/
abbrev Idx (N : Fin m → ℕ) : Type := Σₗ i : Fin m, Fin (N i)

/-- A sum over all lists in which only the terms of the list `i` count. -/
lemma sum_idx {A : Type*} [AddCommMonoid A] (i : Fin m) (f : Idx N → A)
    (hf : ∀ j, j ≠ i → ∀ x : Fin (N j), f (toLex ⟨j, x⟩) = 0) :
    ∑ x, f x = ∑ x : Fin (N i), f (toLex ⟨i, x⟩) := by
  rw [← (toLex : (Σ i : Fin m, Fin (N i)) ≃ Idx N).sum_comp f, Fintype.sum_sigma]
  refine Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun x _ => hf j hj x) fun h => ?_
  exact absurd (Finset.mem_univ i) h

/-- Coefficients for the list `i`, extended by zero to all lists. -/
lemma exists_extend (i : Fin m) (a : Fin (N i) → ℝ) : ∃ a' : Idx N → ℝ,
    (∀ x, a' (toLex ⟨i, x⟩) = a x) ∧ ∀ j, j ≠ i → ∀ x : Fin (N j), a' (toLex ⟨j, x⟩) = 0 := by
  refine ⟨fun x => if hx : (ofLex x).1 = i then a (hx ▸ (ofLex x).2) else 0, fun x => ?_,
    fun j hj x => ?_⟩
  · simp
  · simp [hj]

lemma lt_idx {i : Fin m} {x y : Fin (N i)} :
    (toLex ⟨i, x⟩ : Idx N) < toLex ⟨i, y⟩ ↔ x < y := by
  rw [Sigma.Lex.lt_def]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact absurd h (lt_irrefl _)
    · exact h'
  · exact fun h => Or.inr ⟨rfl, h⟩

end Sums

/-- The hypotheses for the union of the situations at the centres `c i`. -/
structure Family {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
    (g : Met M) (F : M → E 4) (s : ℝ) {m : ℕ} (c : Fin m → M) (W : Fin m → Set M)
    (D : Fin m → CoordDisk M) (N : Fin m → ℕ) (d : ∀ i, Fin (N i) → CoordDisk M)
    (b : ∀ i, Fin (N i) → M → ℝ) (ψ : Fin m → M → ℝ) (h : Fin m → Ten M) (U V : Fin m → Set M)
    (τ : Fin m → M → E 4) : Prop where
  open_W : ∀ i, IsOpen (W i)
  disj : ∀ i j, i ≠ j → Disjoint (W i) (W j)
  core : ∀ i, CoreAt g F s (c i) (W i) (D i) (d i) (b i) (ψ i) (h i) (U i) (V i) (τ i)
  smooth : Smooth F
  short : ∀ q, (∀ i, q ∉ W i) → ∀ v : TangentSpace (𝓡 2) q, v ≠ 0 → gam F q v v < g.inner q v v

namespace Family

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {g : Met M} {F : M → E 4} {s : ℝ} {m : ℕ} {c : Fin m → M} {W : Fin m → Set M}
  {D : Fin m → CoordDisk M} {N : Fin m → ℕ} {d : ∀ i, Fin (N i) → CoordDisk M}
  {b : ∀ i, Fin (N i) → M → ℝ} {ψ : Fin m → M → ℝ} {h : Fin m → Ten M} {U V : Fin m → Set M}
  {τ : Fin m → M → E 4}

/-- All disks, in the lexicographic order. -/
def disks (d : ∀ i, Fin (N i) → CoordDisk M) (x : Idx N) : CoordDisk M := d (ofLex x).1 (ofLex x).2

/-- All bump functions. -/
def bumps (b : ∀ i, Fin (N i) → M → ℝ) (x : Idx N) : M → ℝ := b (ofLex x).1 (ofLex x).2

/-- The glued cut-off function. -/
noncomputable def psi (ψ : Fin m → M → ℝ) (q : M) : ℝ := 1 + ∑ i, (ψ i q - 1)

/-- The deficit of the metric. -/
noncomputable def deficit (g : Met M) (F : M → E 4) : Ten M := (fun q => g.inner q : Ten M) - gam F

open Classical in
/-- The glued tensor. -/
noncomputable def glueTen (g : Met M) (F : M → E 4) (W : Fin m → Set M) (h : Fin m → Ten M) : Ten M :=
  deficit g F + ∑ i, (fun q => if q ∈ W i then (h i - deficit g F) q else 0 : Ten M)

variable (H : Family g F s c W D N d b ψ h U V τ)
include H

lemma eq_of_mem {i j : Fin m} {q : M} (hi : q ∈ W i) (hj : q ∈ W j) : i = j := by
  by_contra hij
  exact disjoint_left.1 (H.disj i j hij) hi hj

lemma carrier_W (i : Fin m) : (D i).carrier ⊆ W i :=
  (carrier_subset _).trans (H.core i).disk_subset

lemma list_W (i : Fin m) (x : Fin (N i)) : (d i x).closedDisk ⊆ W i :=
  ((H.core i).list_subset x).trans (H.carrier_W i)

lemma center_W (i : Fin m) : c i ∈ W i := H.carrier_W i (H.core i).center

/-- The tensor of a fixed disk vanishes off its list. -/
lemma sq_zero {i j : Fin m} (hij : j ≠ i) {q : M} (hq : q ∈ W i) (x : Fin (N j)) :
    (d j x).sq (fun q => b j x q ^ 2) q = 0 := by
  have h1 : q ∉ (d j x).carrier := fun h1 => hij (H.eq_of_mem (H.list_W j x (carrier_subset _ h1)) hq)
  refine sq_eq_zero _ ?_
  rw [(H.core j).list.zero_b x q h1, zero_pow two_ne_zero]

lemma psi_eq {i : Fin m} {q : M} (hq : q ∈ W i) : psi ψ q = ψ i q := by
  rw [psi, Finset.sum_eq_single i, add_sub_cancel]
  · intro j _ hj
    rw [(H.core j).one_ψ q fun h1 => hj (H.eq_of_mem (H.carrier_W j h1) hq), sub_self]
  · exact fun h1 => absurd (Finset.mem_univ i) h1

lemma psi_one {q : M} (hq : ∀ i, q ∉ W i) : psi ψ q = 1 := by
  rw [psi, Finset.sum_eq_zero, add_zero]
  intro j _
  rw [(H.core j).one_ψ q fun h1 => hq j (H.carrier_W j h1), sub_self]

lemma glueTen_eq {i : Fin m} {q : M} (hq : q ∈ W i) : glueTen g F W h q = h i q := by
  classical
  rw [glueTen, Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [ite_eq_left hq]
    exact add_sub_cancel (deficit g F q : E 2 →L[ℝ] E 2 →L[ℝ] ℝ) (h i q)
  · intro j _ hj
    rw [ite_eq_right fun h1 => hj (H.eq_of_mem h1 hq)]
  · exact fun h1 => absurd (Finset.mem_univ i) h1

omit H in
lemma glueTen_off {q : M} (hq : ∀ i, q ∉ W i) : glueTen g F W h q = deficit g F q := by
  classical
  rw [glueTen, Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero, add_zero]
  intro j _
  rw [ite_eq_right (hq j)]

/-- Off the disk `D` the tensor `h` at a centre is the deficit. -/
lemma h_eq_deficit (i : Fin m) {q : M} (hq : q ∈ W i) (hD : q ∉ (D i).carrier) :
    h i q = deficit g F q := by
  have h1 := (H.core i).metric q hq
  have h2 : (∑ x, (d i x).sq fun q => b i x q ^ 2) q = 0 := by
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h3 : q ∉ (d i x).carrier := fun h3 =>
      hD ((H.core i).list_subset x (carrier_subset _ h3))
    refine sq_eq_zero _ ?_
    rw [(H.core i).list.zero_b x q h3, zero_pow two_ne_zero]
  exact eq_sub_of_metric h1 h2 ((H.core i).one_ψ q hD)

lemma smooth_glueTen [T2Space M] : IsSmoothSym (glueTen g F W h) := by
  classical
  have h1 : IsSmoothSym (deficit g F) := (isSmoothSym_met g).sub (isSmoothSym_gam H.smooth)
  refine h1.add (isSmoothSym_sum _ fun i => ?_)
  refine isSmoothSym_ite ((H.core i).smooth_h.sub h1) (H.open_W i)
    (D i).isCompact_closedDisk.isClosed (H.core i).disk_subset fun q hq hD => ?_
  rw [Pi.sub_apply, H.h_eq_deficit i hq fun h2 => hD (carrier_subset _ h2)]
  exact sub_self (deficit g F q : E 2 →L[ℝ] E 2 →L[ℝ] ℝ)

lemma pos_glueTen : IsPos (glueTen g F W h) := by
  intro q v hv
  by_cases hq : ∃ i, q ∈ W i
  · obtain ⟨i, hi⟩ := hq
    rw [H.glueTen_eq hi]
    exact (H.core i).pos_h q hi v hv
  · push Not at hq
    rw [glueTen_off hq]
    exact sub_pos.2 (H.short q hq v hv)

/-- Two disks with a common point belong to one list. -/
lemma block {x y : Idx N} {q : M} (hx : q ∈ (disks d x).closedDisk) (hy : q ∈ (disks d y).closedDisk) :
    (ofLex x).1 = (ofLex y).1 :=
  H.eq_of_mem (H.list_W _ _ hx) (H.list_W _ _ hy)

lemma position : Position (disks d) where
  locallyFinite := locallyFinite_of_finite _
  transverse := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hxy p hp
    obtain rfl : i = j := H.block (x := ⟨i, x⟩) (y := ⟨j, y⟩) (circle_subset _ hp.1) (circle_subset _ hp.2)
    exact (H.core i).list.position.transverse x y (fun h1 => hxy (by rw [h1])) p hp
  no_triple := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ hxy hyz
    refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
    obtain rfl : i = j := H.block (x := ⟨i, x⟩) (y := ⟨j, y⟩) (circle_subset _ hp.1.1)
      (circle_subset _ hp.1.2)
    obtain rfl : i = k := H.block (x := ⟨i, x⟩) (y := ⟨k, z⟩) (circle_subset _ hp.1.1)
      (circle_subset _ hp.2)
    have h1 := (H.core i).list.position.no_triple x y z (lt_idx.1 hxy) (lt_idx.1 hyz)
    exact (h1 ▸ hp : p ∈ (∅ : Set M))
  critical := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    by_cases hij : i = j
    · subst hij
      exact (H.core i).list.position.critical x y (lt_idx.1 hxy)
    · refine finite_empty.subset fun p hp => hij ?_
      exact H.block (x := ⟨i, x⟩) (y := ⟨j, y⟩) hp.1.2 (circle_subset _ hp.1.1)
  crossing := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ hxy hxz hyz p hp
    obtain rfl : i = j := H.block (x := ⟨i, x⟩) (y := ⟨j, y⟩) hp.2 (circle_subset _ hp.1.1)
    obtain rfl : i = k := H.block (x := ⟨i, x⟩) (y := ⟨k, z⟩) hp.2 (circle_subset _ hp.1.2)
    exact (H.core i).list.position.crossing x y z (lt_idx.1 hxy) (lt_idx.1 hxz)
      (fun h1 => hyz (by rw [h1])) p hp
  tangency := fun ⟨i, x⟩ => (H.core i).list.position.tangency x

lemma fields : FieldsFinite (disks d) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ hxy
  by_cases hij : i = j
  · subst hij
    exact (H.core i).list.fields x y (lt_idx.1 hxy)
  · refine finite_empty.subset fun p hp => hij ?_
    exact H.block (x := ⟨i, x⟩) (y := ⟨j, y⟩) hp.1.2 (circle_subset _ hp.1.1)

lemma fixedList : FixedList (disks d) (bumps b) (⋃ i, U i) where
  position := H.position
  fields := H.fields
  smooth_b := fun ⟨i, x⟩ => (H.core i).list.smooth_b x
  pos_b := fun ⟨i, x⟩ => (H.core i).list.pos_b x
  zero_b := fun ⟨i, x⟩ => (H.core i).list.zero_b x
  spanning := by
    intro p hp T hT
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨a, ha, hTa⟩ := (H.core i).list.spanning p hi T hT
    obtain ⟨a', h1, h2⟩ := exists_extend i a
    refine ⟨a', ?_, ?_⟩
    · rintro ⟨j, x⟩ hx
      by_cases hj : j = i
      · subst hj
        exact (h1 x).trans (ha x hx)
      · exact h2 j hj x
    · rw [hTa, sum_idx i]
      · exact Finset.sum_congr rfl fun x _ => by rw [h1 x]; rfl
      · intro j hj x
        rw [h2 j hj x]
        exact zero_smul_form _

/-- The sum of all fixed tensors at a point of `W i`. -/
lemma sum_eq {i : Fin m} {q : M} (hq : q ∈ W i) :
    (∑ x, (disks d x).sq fun q => bumps b x q ^ 2) q = (∑ x, (d i x).sq fun q => b i x q ^ 2) q := by
  rw [Finset.sum_apply, Finset.sum_apply, sum_idx i]
  · rfl
  · exact fun j hj x => H.sq_zero hj hq x

/-- The partial sum of the fixed tensors at a point of `W i`. -/
lemma sum_lt_eq {i : Fin m} (x : Fin (N i)) {q : M} (hq : q ∈ W i) :
    (∑ y with y < (toLex ⟨i, x⟩ : Idx N), (disks d y).sq fun q => bumps b y q ^ 2) q =
      (∑ y with y < x, (d i y).sq fun q => b i y q ^ 2) q := by
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_filter, Finset.sum_filter, sum_idx i]
  · refine Finset.sum_congr rfl fun y _ => ?_
    simp only [lt_idx]
    rfl
  · intro j hj y
    split_ifs
    · exact H.sq_zero hj hq y
    · rfl

/-- The conditions of the whole surface, for a unit normal that has the directions of the given fields on the
disks. -/
theorem isCore [T2Space M] {n : M → E 4} (hn : IsUnitNormalOn F n (range c)ᶜ)
    (hnτ : ∀ i, ∀ q ∈ (D i).closedDisk, q ≠ c i → n q = ‖τ i q‖⁻¹ • τ i q) :
    IsCore g F n (range c) (disks d) (bumps b) (psi ψ) (glueTen g F W h) (⋃ i, U i)
      (⋃ i, (D i).carrier) := by
  have hdis : ∀ x : Idx N, ∀ j, c j ∉ (disks d x).closedDisk := by
    rintro ⟨i, x⟩ j hj
    obtain rfl : i = j := H.eq_of_mem (H.list_W i x hj) (H.center_W j)
    exact (H.core i).center_list x hj
  -- the normal on the circles of the fixed disks
  have hcirc : ∀ x : Idx N, ∀ q ∈ (disks d x).circle, ∃ t : ℝ, 0 < t ∧ n q = t • τ (ofLex x).1 q ∧
      0 < inner ℝ (secondForm F q ((disks d x).Y q) ((disks d x).Y q)) (τ (ofLex x).1 q) := by
    rintro ⟨i, x⟩ q hq
    have h1 := circle_subset _ hq
    have h2 : q ≠ c i := fun h2 => hdis ⟨i, x⟩ i (h2 ▸ h1)
    have h3 := carrier_subset _ ((H.core i).list_subset x h1)
    exact ⟨‖τ i q‖⁻¹, inv_pos.2 (norm_pos_iff.2 ((H.core i).ne_zero q ((H.core i).disk_subset_V h3) h2)),
      hnτ i q h3 h2, (H.core i).pairing x q hq⟩
  have hpair : ∀ x : Idx N, ∀ q ∈ (disks d x).circle,
      0 < inner ℝ (secondForm F q ((disks d x).Y q) ((disks d x).Y q)) (n q) := by
    intro x q hq
    obtain ⟨t, ht, h1, h2⟩ := hcirc x q hq
    rw [h1, inner_smul_right]
    exact mul_pos ht h2
  refine
    { finite := finite_range c
      list := H.fixedList
      disjoint := fun x => disjoint_left.2 ?_
      isOpen_U := isOpen_iUnion fun i => (H.core i).isOpen_U
      smooth_ψ := ?_
      nonneg_ψ := fun q => ?_
      overlap := fun q hq => ?_
      centers_ψ := ?_
      centers_U := ?_
      smooth_h := H.smooth_glueTen
      pos_h := H.pos_glueTen
      metric := fun q => ?_
      hess := ?_
      normal := hn
      isOpen_O := isOpen_iUnion fun i => isOpen_carrier _
      cover := fun q hq _ => ?_
      nonzero := fun q hq => ?_
      boundary := ⟨fun x q hq h0 => ?_, fun x q hq h0 => ?_, fun x y _ q hq => hpair x q hq.1.1, ?_⟩
      pairing := fun x q hq => hpair x q hq.1 }
  · rintro _ ⟨j, rfl⟩
    exact hdis x j
  · exact contMDiff_const.add (contMDiff_finsetSum fun i _ => (H.core i).smooth_ψ.sub contMDiff_const)
  · by_cases hq : ∃ i, q ∈ W i
    · obtain ⟨i, hi⟩ := hq
      exact H.psi_eq hi ▸ (H.core i).nonneg_ψ q
    · push Not at hq
      exact H.psi_one hq ▸ zero_le_one
  · by_cases hW : ∃ i, q ∈ W i
    · obtain ⟨i, hi⟩ := hW
      have h1 : q ∈ closure {q | ψ i q ≠ 0} := by
        rw [mem_closure_iff_nhds] at hq ⊢
        intro t ht
        obtain ⟨y, ⟨hy, hyW⟩, hy0⟩ := hq _ (inter_mem ht ((H.open_W i).mem_nhds hi))
        exact ⟨y, hy, by rwa [mem_ofPred_eq, H.psi_eq hyW] at hy0⟩
      rcases (H.core i).overlap h1 with h2 | h2
      · exact Or.inl (by rwa [mem_ofPred_eq, H.psi_eq hi])
      · exact Or.inr (mem_iUnion.2 ⟨i, h2⟩)
    · push Not at hW
      exact Or.inl (by rw [mem_ofPred_eq, H.psi_one hW]; exact one_ne_zero)
  · rintro _ ⟨i, rfl⟩
    rw [H.psi_eq (H.center_W i)]
    exact (H.core i).center_ψ
  · rintro _ ⟨i, rfl⟩ hU
    obtain ⟨j, hj⟩ := mem_iUnion.1 hU
    obtain rfl : i = j := H.eq_of_mem (H.center_W i) (H.carrier_W j ((H.core j).U_subset hj))
    exact (H.core i).center_U hj
  · by_cases hq : ∃ i, q ∈ W i
    · obtain ⟨i, hi⟩ := hq
      rw [H.psi_eq hi, H.glueTen_eq hi, Pi.add_apply, H.sum_eq hi]
      exact (H.core i).metric q hi
    · push Not at hq
      have h1 : (∑ x, (disks d x).sq fun q => bumps b x q ^ 2) q = 0 := by
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        have h2 : q ∉ (disks d x).carrier := fun h2 => hq _ (H.list_W _ _ (carrier_subset _ h2))
        have h3 : bumps b x q = 0 := H.fixedList.zero_b x q h2
        refine sq_eq_zero _ ?_
        rw [h3, zero_pow two_ne_zero]
      rw [H.psi_one hq, glueTen_off hq, Pi.add_apply, h1]
      exact metric_of_deficit _ _
  · rintro ⟨i, x⟩ q hq
    have hqW : q ∈ W i := H.list_W i x hq
    rw [hess_congr (disks d ⟨i, x⟩) (T' := gam F + ∑ j with j < x, (d i j).sq fun q => b i j q ^ 2) ?_
      ((d i x).image_subset hq)]
    · exact (H.core i).hess x q hq
    · filter_upwards [(H.open_W i).mem_nhds hqW] with y hy
      rw [Pi.add_apply, Pi.add_apply]
      exact congrArg _ (H.sum_lt_eq x hy)
  · by_cases hW : ∃ i, q ∈ W i
    · obtain ⟨i, hi⟩ := hW
      refine mem_iUnion.2 ⟨i, ?_⟩
      by_contra h1
      rw [H.psi_eq hi, (H.core i).one_ψ q h1] at hq
      exact one_ne_zero hq
    · push Not at hW
      rw [H.psi_one hW] at hq
      exact absurd hq one_ne_zero
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    exact (H.core i).nonzero q hi
  · obtain ⟨t, ht, h1, h2⟩ := hcirc x q hq.1
    rw [h0, inner_zero_left] at h2
    exact lt_irrefl _ h2
  · obtain ⟨t, ht, h1, h2⟩ := hcirc x q hq.1
    have h3 := congrArg (fun y => inner ℝ y (τ (ofLex x).1 q)) h0
    simp only [h1, inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq] at h3
    have h4 : 0 ≤ ‖secondForm F q ((disks d x).Y q) ((disks d x).Y q)‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
    have h5 := mul_nonneg h4 h2.le
    have h6 : 0 < ‖τ (ofLex x).1 q‖ := norm_pos_iff.2 fun h6 => by
      rw [h6, inner_zero_right] at h2
      exact lt_irrefl _ h2
    have h7 : 0 < t * ‖τ (ofLex x).1 q‖ ^ 2 := by positivity
    simp only [RCLike.conj_to_real] at h3
    linarith
  · rintro ⟨i, x⟩ ⟨j, y⟩ hxy q hq
    obtain rfl : i = j := H.block (x := ⟨i, x⟩) (y := ⟨j, y⟩) (circle_subset _ hq.1.1)
      (circle_subset _ hq.1.2)
    exact (H.core i).cross x y (fun h1 => hxy (by rw [h1])) q hq.1

end Family

end SurfaceEmbedding.CoreAssembly
