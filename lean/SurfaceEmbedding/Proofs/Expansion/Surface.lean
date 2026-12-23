-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Expansion.Planar
public import SurfaceEmbedding.Proofs.RealizationCq.Global

@[expose] public section

/-!
# The fast map on the surface

The operators vanish at the positions off the open disk, so near a point of the closed disk the extension by zero
is given by the operator itself. The fast map is smooth, and its metric can be read in the coordinates of
the disk.
-/

namespace SurfaceEmbedding.Expansion

open Set Topology Filter Manifold
open scoped ContDiff Manifold
open RealizationCq (osc frequently_off contDiffAt_read exists_box Box smooth_cut cut ext_phase)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F : M → E 4} {d : CoordDisk M}
  {a : M → ℝ}

section Positions

/-- Every position off the open disk is a limit of positions off the closed disk. -/
theorem thick_offDisk [T2Space M] {N : Set PosJet} (hN : ∀ j ∈ N, j.1 ∈ d.coord.target) :
    Coef.Thick N (offDisk d) := by
  intro j hj hx
  have hxt := hN j hj
  have hxs := d.coord.map_target hxt
  have hc : IsClosed d.closedDisk := (Oblique.isCompact_closedDisk d).isClosed
  have h0 : d.coord.target ∩ d.coord.symm ⁻¹' d.closedDiskᶜ ⊆ interior (offDisk d) := by
    refine interior_maximal (fun y hy hy' => hy.2 (Oblique.carrier_subset d hy')) ?_
    exact d.coord.isOpen_inter_preimage_symm hc.isOpen_compl
  have h2 := (frequently_off d hx).and_eventually (d.coord.open_source.mem_nhds hxs)
  have h3 : ContinuousAt d.coord (d.coord.symm j.1) := d.coord.continuousAt hxs
  rw [ContinuousAt, d.coord.right_inv hxt] at h3
  refine mem_closure_iff_frequently.2 (h3.frequently (h2.mono fun q hq => h0 ?_))
  refine ⟨d.coord.map_source hq.2, ?_⟩
  rw [mem_preimage, d.coord.left_inv hq.2]
  exact hq.1

variable [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
theorem good_read {N : Set PosJet} {G : M → E 4} (hG : Smooth G) {x : E 2} (hx : x ∈ d.coord.target)
    (h : (x, jet (d.read G) x) ∈ N) : Good N (d.read G) x :=
  ⟨by filter_upwards [d.coord.open_target.mem_nhds hx] with y hy using
    contDiffAt_read hG d.coord_mem hy, h⟩

end Positions

section Extension

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {N : Set PosJet} {A : JetOp d N X}
  {f : Qty X}

/-- The extension by zero of an operator, at a point of the disk. -/
theorem ext_apply {G : M → E 4} {θ : M → ℝ} {x : E 2} (hx : x ∈ d.coord.target)
    (hp : d.coord.symm x ∈ d.closedDisk) :
    A.ext G θ (d.coord.symm x) = A.eval (d.read G) x (θ (d.coord.symm x)) := by
  rw [JetOp.ext, ite_eq_left hp, d.coord.right_inv hx]

theorem ext_apply_out {G : M → E 4} {θ : M → ℝ} {p : M} (hp : p ∉ d.closedDisk) : A.ext G θ p = 0 :=
  ite_eq_right hp

/-- The extension by zero is given by the operator near the closed disk. -/
theorem ext_read (hf : IsOp N (offDisk d) f) (hA : ∀ G x θ, Good N G x → A.eval G x θ = f G x θ)
    {G : M → E 4} {x : E 2} (hx : x ∈ d.coord.target) (hG : Good N (d.read G) x) (z : ℝ) :
    A.ext G (d.phase z) (d.coord.symm x) = f (d.read G) x (x 0 / z) := by
  by_cases hp : d.coord.symm x ∈ d.closedDisk
  · rw [ext_apply hx hp, hA _ _ _ hG, CoordDisk.phase, d.coord.right_inv hx]
  · rw [ext_apply_out hp, hf.vanish hG fun h => hp (Oblique.carrier_subset d h)]

end Extension

section Fast

variable {N : Set PosJet} {U : ℕ → JetOp d N (E 4)} {u : ℕ → Qty (E 4)} {n : ℕ} {G : M → E 4}

/-- A sum over `1, …, n` with a shifted index. -/
theorem sum_Icc_shift {X : Type*} [AddCommMonoid X] (c : ℕ → X) :
    ∑ j ∈ Finset.Icc 1 n, c j = ∑ i ∈ Finset.range n, c (i + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' c 0 n 1]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

variable [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
/-- The fast map in the coordinates of the disk. -/
theorem read_fastMap (hN : IsOpen N) (hu : ∀ i, IsOp N (offDisk d) (u i))
    (hU : ∀ i G x θ, Good N G x → (U (i + 1)).eval G x θ = u i G x θ) {x : E 2}
    (hx : x ∈ d.coord.target) (hG : Good N (d.read G) x) (z : ℝ) :
    ∀ᶠ y in 𝓝 x, d.read (fastMap U n z G) y =
      d.read G y + ∑ i ∈ Finset.range n, z ^ (i + 1) • u i (d.read G) y (y 0 / z) := by
  filter_upwards [d.coord.open_target.mem_nhds hx, hG.eventually hN] with y hy hy'
  change G _ + ∑ j ∈ Finset.Icc 1 n, z ^ j • (U j).ext G (d.phase z) (d.coord.symm y) = _
  rw [sum_Icc_shift]
  refine congrArg (G (d.coord.symm y) + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [ext_read (hu i) (hU i) hy hy']

omit [IsManifold (𝓡 2) ∞ M] in
theorem smooth_fast [T2Space M] (hN : IsOpen N) (hu : ∀ i, IsOp N (offDisk d) (u i))
    (hU : ∀ i G x θ, Good N G x → (U (i + 1)).eval G x θ = u i G x θ) (hG : Smooth G)
    (h : ∀ p ∈ d.closedDisk, (d.coord p, jet (d.read G) (d.coord p)) ∈ N) (z : ℝ) :
    Smooth (fastMap U n z G) := by
  obtain ⟨B⟩ := exists_box hG hN h
  have hB : ∀ x ∈ B.K, Good N (d.read G) x := fun x hx => good_read hG (B.K_subset hx)
    (B.Q_subset (B.near x hx _ (by rw [sub_self, norm_zero]; exact B.δ_pos.le)))
  have h1 : ∀ i, Smooth (cut d fun x => (U (i + 1)).eval (d.read G) x (x 0 / z) : M → E 4) := by
    intro i
    refine smooth_cut B (fun x hx => ?_) fun x hx hxd => ?_
    · have h2 : ContDiffAt ℝ ∞ (fun y : E 2 => u i (d.read G) y (y 0 / z)) x :=
        ContDiffAt.comp (f := fun y : E 2 => (y, y 0 / z))
          (g := fun w : E 2 × ℝ => u i (d.read G) w.1 w.2) x ((hu i).contDiffAt hN (hB x hx) _)
          (contDiffAt_id.prodMk
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.div_const z))
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(hB x hx).eventually hN] with y hy using hU i _ y _ hy
    · rw [hU i _ x _ (hB x hx)]
      exact (hu i).vanish (hB x hx) hxd _
  have h3 : fastMap U n z G = fun p => G p + ∑ i ∈ Finset.range n,
      z ^ (i + 1) • cut d (fun x => (U (i + 1)).eval (d.read G) x (x 0 / z)) p := by
    funext p
    change G p + ∑ j ∈ Finset.Icc 1 n, z ^ j • (U j).ext G (d.phase z) p = _
    rw [sum_Icc_shift]
    rfl
  rw [h3]
  exact ContMDiff.add hG (contMDiff_finsetSum fun i _ => (contDiff_const_smul _).contMDiff.comp (h1 i))

end Fast

section Tensors

theorem tenMat_sum {ι : Type*} (s : Finset ι) (T : ι → Ten M) (φ : OpenPartialHomeomorph M (E 2))
    (x : E 2) (i j : Fin 2) : tenMat (∑ r ∈ s, T r) φ x i j = ∑ r ∈ s, tenMat (T r) φ x i j := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert r s hr ih => rw [Finset.sum_insert hr, Finset.sum_insert hr, ← ih]; rfl

theorem tenMat_const_smul (c : ℝ) (T : Ten M) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2)
    (i j : Fin 2) : tenMat (c • T) φ x i j = c * tenMat T φ x i j := rfl

variable [IsManifold (𝓡 2) ∞ M]

theorem dL_coordVec_self {x : E 2} (hx : x ∈ d.coord.target) (k i : Fin 2) :
    d.dL k (d.coord.symm x) (coordVec d.coord i x) = e i k := by
  rw [RealizationCq.dL_coordVec d.coord_mem hx (d.coord.map_target hx)]
  have h1 : d.coord ∘ d.coord.symm =ᶠ[𝓝 x] id := by
    filter_upwards [d.coord.open_target.mem_nhds hx] with y hy using d.coord.right_inv hy
  rw [pdv, h1.fderiv_eq, fderiv_id]
  rfl

theorem tenMat_toTen_self (w : M → Fin 2 → Fin 2 → ℝ) {x : E 2} (hx : x ∈ d.coord.target)
    (i j : Fin 2) : tenMat (d.toTen w) d.coord x i j = w (d.coord.symm x) i j := by
  rw [RealizationCq.tenMat_toTen]
  simp only [dL_coordVec_self hx, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [e]

theorem tenMat_sq_self (c : M → ℝ) {x : E 2} (hx : x ∈ d.coord.target) (i j : Fin 2) :
    tenMat (d.sq c) d.coord x i j = symMat (c (d.coord.symm x)) 0 0 i j := by
  rw [tenMat_sq]
  have h1 : ∀ i, d.dxL (d.coord.symm x) (coordVec d.coord i x) = e i 0 := dL_coordVec_self hx 0
  rw [h1, h1]
  fin_cases i <;> fin_cases j <;> simp [e, symMat]

omit [IsManifold (𝓡 2) ∞ M] in
theorem toTen_eq_zero {w : M → Fin 2 → Fin 2 → ℝ} {p : M} (h : w p = 0) : d.toTen w p = 0 := by
  simp only [CoordDisk.toTen, h, Fin.sum_univ_two]
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun v' => ?_
  change (0 : ℝ) * _ + 0 * _ + (0 * _ + 0 * _) = 0
  ring

omit [IsManifold (𝓡 2) ∞ M] in
theorem sq_apply_zero {c : M → ℝ} {p : M} (h : c p = 0) : d.sq c p = 0 := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun v' => ?_
  change c p * _ = 0
  rw [h, zero_mul]

end Tensors

end SurfaceEmbedding.Expansion
