-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Decomposition
public import SurfaceEmbedding.Proofs.TensorBasics

@[expose] public section

/-!
# The operators of a disk list in a chart

The operator `T H = b² ℓ(H) dx²` acts on the matrices in a chart by smooth coefficients.
-/

namespace SurfaceEmbedding.ClosedAssembly

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- An operator on tensors that acts on the matrices in the chart `φ` by smooth coefficients. -/
def ActsBy (A : Ten M → Ten M) (φ : OpenPartialHomeomorph M (E 2)) : Prop :=
  ∃ c : Fin 2 → Fin 2 → Fin 2 → Fin 2 → E 2 → ℝ, (∀ a b k l, ContDiffOn ℝ ∞ (c a b k l) φ.target) ∧
    ∀ H : Ten M, ∀ x ∈ φ.target, ∀ a b,
      tenMat (A H) φ x a b = ∑ k, ∑ l, c a b k l x * tenMat H φ x k l

lemma actsBy_zero (φ : OpenPartialHomeomorph M (E 2)) : ActsBy (fun _ => (0 : Ten M)) φ :=
  ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ => contDiffOn_const, fun H x _ a b => by
    simp only [zero_mul, Finset.sum_const_zero]
    rfl⟩

lemma ActsBy.add {A B : Ten M → Ten M} {φ : OpenPartialHomeomorph M (E 2)} (hA : ActsBy A φ)
    (hB : ActsBy B φ) : ActsBy (fun H => A H + B H) φ := by
  obtain ⟨c, hc, h⟩ := hA
  obtain ⟨c', hc', h'⟩ := hB
  refine ⟨fun a b k l x => c a b k l x + c' a b k l x, fun a b k l => (hc a b k l).add (hc' a b k l),
    fun H x hx a b => ?_⟩
  rw [tenMat_add, Matrix.add_apply, h H x hx, h' H x hx]
  simp only [add_mul, Finset.sum_add_distrib]

lemma ActsBy.sum {ι : Type*} (s : Finset ι) {A : ι → Ten M → Ten M}
    {φ : OpenPartialHomeomorph M (E 2)} (hA : ∀ i, ActsBy (A i) φ) :
    ActsBy (fun H => ∑ i ∈ s, A i H) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using actsBy_zero φ
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hA i).add ih

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

omit [IsManifold (𝓡 2) ∞ M] in
/-- Off the closed disk a function that vanishes off the disk is zero near the point. -/
lemma eventually_zero_of_notMem (d : CoordDisk M) {b : M → ℝ} (h0 : ∀ p ∉ d.carrier, b p = 0) {p : M}
    (hp : p ∉ d.closedDisk) : ∀ᶠ q in 𝓝 p, b q = 0 := by
  filter_upwards [d.isCompact_closedDisk.isClosed.isOpen_compl.mem_nhds hp] with q hq
  exact h0 q fun h => hq (d.carrier_subset h)

/-- The operator of a disk acts by smooth coefficients in every chart. -/
lemma actsBy_diskOp (d : CoordDisk M) {b : M → ℝ} (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ b)
    (h0 : ∀ p ∉ d.carrier, b p = 0) {lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {O : Set (E 2)}
    (hO : IsOpen O) (hdO : d.coord '' d.closedDisk ⊆ O)
    (hlam : ∀ j k, ContDiffOn ℝ ∞ (fun x => lam x j k) O) {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) : ActsBy (diskOp d b lam) φ := by
  let J : E 2 → Matrix (Fin 2) (Fin 2) ℝ := fun x =>
    jac (φ ∘ d.coord.symm) (d.coord (φ.symm x))
  let D : Fin 2 → E 2 → ℝ := fun i x => d.dxL (φ.symm x) (coordVec φ i x)
  refine ⟨fun a a' k l x => b (φ.symm x) ^ 2 *
    (∑ m, ∑ n, lam (d.coord (φ.symm x)) m n * (J x k m * J x l n)) * (D a x * D a' x),
    fun a a' k l x hx => ContDiffAt.contDiffWithinAt ?_, fun H x hx a a' => ?_⟩
  · by_cases hp : φ.symm x ∈ d.closedDisk
    · have hs : φ.symm x ∈ d.coord.source := d.image_subset hp
      have hy := d.coord.map_source hs
      have hy' : d.coord.symm (d.coord (φ.symm x)) ∈ φ.source := by
        rw [d.coord.left_inv hs]
        exact φ.map_target hx
      have hc : ContDiffAt ℝ ∞ (d.coord ∘ φ.symm) x := contDiffAt_chart_change d.coord_mem hφ hx hs
      have h1 : ContDiffAt ℝ ∞ (fun z => b (φ.symm z)) x :=
        (contDiffOn_read_real hb hφ).contDiffAt (φ.open_target.mem_nhds hx)
      have h2 : ∀ m n, ContDiffAt ℝ ∞ (fun z => lam (d.coord (φ.symm z)) m n) x := fun m n =>
        ContDiffAt.comp (g := fun y => lam y m n) (f := d.coord ∘ φ.symm) x
          ((hlam m n).contDiffAt (hO.mem_nhds (hdO (mem_image_of_mem _ hp)))) hc
      have h3 : ∀ m n, ContDiffAt ℝ ∞ (fun z => J z m n) x := fun m n =>
        ContDiffAt.comp (g := fun y => jac (φ ∘ d.coord.symm) y m n) (f := d.coord ∘ φ.symm) x
          ((EuclideanSpace.proj (𝕜 := ℝ) m).contDiff.contDiffAt.comp _
            (contDiffAt_pdv (contDiffAt_chart_change hφ d.coord_mem hy hy') n)) hc
      refine ((h1.pow 2).mul ?_).mul
        ((d.contDiffAt_dxL hφ hx hs a).mul (d.contDiffAt_dxL hφ hx hs a'))
      exact ContDiffAt.sum fun m _ => ContDiffAt.sum fun n _ => (h2 m n).mul ((h3 k m).mul (h3 l n))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(φ.continuousAt_symm hx).eventually (eventually_zero_of_notMem d h0 hp)]
        with y hy
      rw [hy]
      ring
  · have h1 : tenMat (diskOp d b lam H) φ x a a' =
        b (φ.symm x) ^ 2 * ell d lam H (φ.symm x) * (D a x * D a' x) := rfl
    rw [h1]
    by_cases hs : φ.symm x ∈ d.coord.source
    · have hy := d.coord.map_source hs
      have hy' : d.coord.symm (d.coord (φ.symm x)) ∈ φ.source := by
        rw [d.coord.left_inv hs]
        exact φ.map_target hx
      have hx' : φ (d.coord.symm (d.coord (φ.symm x))) = x := by
        rw [d.coord.left_inv hs, φ.right_inv hx]
      have h2 := tenMat_change H hφ d.coord_mem hy hy'
      rw [hx'] at h2
      simp only [ell, h2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, J]
      ring
    · have hb0 : b (φ.symm x) = 0 := h0 _ fun h => hs (d.image_subset (d.carrier_subset h))
      simp [hb0]

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
/-- The linear form of a disk on a smooth tensor, in the coordinates of the disk. -/
lemma contDiffAt_ell (d : CoordDisk M) {lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {O : Set (E 2)}
    (hO : IsOpen O) (hlam : ∀ j k, ContDiffOn ℝ ∞ (fun x => lam x j k) O) {H : Ten M}
    (hH : IsSmoothSym H) {x : E 2} (hx : x ∈ O) (hx' : x ∈ d.coord.target) :
    ContDiffAt ℝ ∞ (fun y => ∑ i, ∑ j, lam y i j * tenMat H d.coord y i j) x :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((hlam i j).contDiffAt (hO.mem_nhds hx)).mul
      ((hH.2 d.coord d.coord_mem i j).contDiffAt (d.coord.open_target.mem_nhds hx'))

omit [IsManifold (𝓡 2) ∞ M] in
/-- The amplitude `b √ℓ(H)` is smooth. -/
lemma contMDiff_amplitude (d : CoordDisk M) {b : M → ℝ} (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ b)
    (h0 : ∀ p ∉ d.carrier, b p = 0) {lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {O : Set (E 2)}
    (hO : IsOpen O) (hdO : d.coord '' d.closedDisk ⊆ O)
    (hlam : ∀ j k, ContDiffOn ℝ ∞ (fun x => lam x j k) O) {H : Ten M} (hH : IsSmoothSym H)
    (hpos : ∀ p ∈ d.closedDisk, 0 < ell d lam H p) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun p => b p * √(ell d lam H p) := by
  intro p
  by_cases hp : p ∈ d.closedDisk
  · have hs : p ∈ d.coord.source := d.image_subset hp
    have h1 := (contDiffAt_ell d hO hlam hH (hdO (mem_image_of_mem _ hp))
      (d.coord.map_source hs)).sqrt (hpos p hp).ne'
    have h2 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p => √(ell d lam H p)) p :=
      ContMDiffAt.comp (g := fun y => √(∑ i, ∑ j, lam y i j * tenMat H d.coord y i j))
        (f := d.coord) p h1.contMDiffAt (contMDiffAt_of_mem_maximalAtlas d.coord_mem hs)
    exact (hb p).mul h2
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_zero_of_notMem d h0 hp] with q hq
    rw [hq, zero_mul]

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
/-- The square of the amplitude gives back the operator of the disk. -/
lemma sq_amplitude (d : CoordDisk M) {b : M → ℝ} (h0 : ∀ p ∉ d.carrier, b p = 0)
    {lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {H : Ten M}
    (hpos : ∀ p ∈ d.closedDisk, 0 < ell d lam H p) :
    (d.sq fun p => (b p * √(ell d lam H p)) ^ 2) = diskOp d b lam H := by
  refine congrArg d.sq (funext fun p => ?_)
  by_cases hp : p ∈ d.carrier
  · rw [mul_pow, Real.sq_sqrt (hpos p (d.carrier_subset hp)).le]
  · simp [h0 p hp]

end SurfaceEmbedding.ClosedAssembly
