-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CoreJoin.Terms

@[expose] public section

/-!
# Tolerances for the coefficients and for the Hessians

The Hessian condition and the positivity of the coefficients are stable for a small change of the metric, and
for a small multiple of a fixed smooth tensor.
-/

namespace SurfaceEmbedding.CoreJoin

open Set Topology Manifold Filter Paper ClosedAssembly
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

section Bounds

/-- A family of continuous functions on a compact set has a common bound. -/
lemma exists_common_bound {X ι : Type*} [TopologicalSpace X] [Finite ι] {K : Set X} (hK : IsCompact K)
    {f : ι → X → ℝ} (hf : ∀ i, ContinuousOn (f i) K) : ∃ C > 0, ∀ i, ∀ x ∈ K, |f i x| ≤ C := by
  choose C hC using fun i => hK.exists_bound_of_continuousOn (hf i)
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  exact ⟨max B 1, by positivity, fun i x hx =>
    (hC i x hx).trans ((hB (mem_range_self i)).trans (le_max_left _ _))⟩

/-- A product with a small positive number is small. -/
lemma eventually_mul_lt {C δ : ℝ} (hδ : 0 < δ) : ∀ᶠ η in 𝓝[>] (0 : ℝ), η * C < δ := by
  have h1 : Tendsto (fun η : ℝ => η * C) (𝓝 0) (𝓝 0) :=
    (continuous_id.mul continuous_const).tendsto' _ _ (zero_mul C)
  exact (h1.eventually (gt_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds

end Bounds

section Entries

lemma differentiableAt_entry {T : Ten M} (hT : IsSmoothSym T) {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target) (i j : Fin 2) :
    DifferentiableAt ℝ (fun y => tenMat T φ y i j) x :=
  ((hT.2 φ hφ i j).contDiffAt (φ.open_target.mem_nhds hx)).differentiableAt (by simp)

lemma fderiv_entry_add {S T : Ten M} (hS : IsSmoothSym S) (hT : IsSmoothSym T)
    {φ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) (i j : Fin 2) : fderiv ℝ (fun y => tenMat (S + T) φ y i j) x =
      fderiv ℝ (fun y => tenMat S φ y i j) x + fderiv ℝ (fun y => tenMat T φ y i j) x :=
  fderiv_fun_add (differentiableAt_entry hS hφ hx i j) (differentiableAt_entry hT hφ hx i j)

lemma fderiv_entry_smul {T : Ten M} (hT : IsSmoothSym T) (r : ℝ)
    {φ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) (i j : Fin 2) : fderiv ℝ (fun y => tenMat (r • T) φ y i j) x =
      r • fderiv ℝ (fun y => tenMat T φ y i j) x :=
  fderiv_fun_const_smul (differentiableAt_entry hT hφ hx i j) r

/-- The distance of two tensors does not change if the same tensor is added to both. -/
lemma CloseOn.add_right {d : CoordDisk M} {δ : ℝ} {γ γ' B : Ten M} (h : CloseOn d δ γ γ')
    (hγ : IsSmoothSym γ) (hγ' : IsSmoothSym γ') (hB : IsSmoothSym B) :
    CloseOn d δ (γ + B) (γ' + B) := fun x hx i j => by
  have hx' := coord_image_subset d hx
  rw [fderiv_entry_add hγ hB d.coord_mem hx', fderiv_entry_add hγ' hB d.coord_mem hx',
    add_sub_add_right_eq_sub, tenMat_add, tenMat_add, Matrix.add_apply, Matrix.add_apply,
    add_sub_add_right_eq_sub]
  exact h x hx i j

/-- A small multiple of a smooth tensor is a small change on a closed disk. -/
lemma eventually_closeOn [IsManifold (𝓡 2) ∞ M] (d : CoordDisk M) {P Q : Ten M} (hP : IsSmoothSym P) (hQ : IsSmoothSym Q)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ η in 𝓝[>] (0 : ℝ), CloseOn d δ P (P + η • Q) := by
  have hKU := coord_image_subset d
  have hK := isCompact_coord_image d
  obtain ⟨C₁, -, h1⟩ := exists_common_bound (ι := Fin 2 × Fin 2) hK
    (f := fun a x => tenMat Q d.coord x a.1 a.2)
    fun a => (hQ.2 d.coord d.coord_mem a.1 a.2).continuousOn.mono hKU
  obtain ⟨C₂, -, h2⟩ := exists_common_bound (ι := Fin 2 × Fin 2) hK
    (f := fun a x => ‖fderiv ℝ (fun y => tenMat Q d.coord y a.1 a.2) x‖)
    fun a => (((hQ.2 d.coord d.coord_mem a.1 a.2).fderiv_of_isOpen (m := ∞) d.coord.open_target
      (by simp)).continuousOn.mono hKU).norm
  filter_upwards [eventually_mul_lt (C := C₁) hδ, eventually_mul_lt (C := C₂) hδ,
    self_mem_nhdsWithin] with η h3 h4 h5 x hx i j
  have hη : 0 < η := h5
  constructor
  · rw [tenMat_add, Matrix.add_apply, add_sub_cancel_left]
    change |η * tenMat Q d.coord x i j| < δ
    rw [abs_mul, abs_of_pos hη]
    exact (mul_le_mul_of_nonneg_left (h1 (i, j) x hx) hη.le).trans_lt h3
  · rw [fderiv_entry_add hP (isSmoothSym_const_smul hQ η) d.coord_mem (hKU hx),
      add_sub_cancel_left, fderiv_entry_smul hQ η d.coord_mem (hKU hx), norm_smul,
      Real.norm_of_nonneg hη.le]
    have h6 := h2 (i, j) x hx
    rw [abs_of_nonneg (norm_nonneg _)] at h6
    exact (mul_le_mul_of_nonneg_left h6 hη.le).trans_lt h4

end Entries

section Hessian

variable [IsManifold (𝓡 2) ∞ M] (d : CoordDisk M)

/-- The Hessian condition for a metric with a fixed additional tensor and an operator on the change. -/
lemma exists_hess_tolerance_add {γ B : Ten M} (hγ : IsSmoothSym γ) (hB : IsSmoothSym B)
    {A : Ten M → Ten M} (hA : ActsBy A d.coord) (hA0 : A 0 = 0)
    (hpos : ∀ p ∈ d.closedDisk, 0 < d.hess (γ + B) p) :
    ∃ δ > 0, ∀ γ' : Ten M, IsSmoothSym γ' → CloseOn d δ γ γ' →
      ∀ p ∈ d.closedDisk, 0 < d.hess (γ' + B + A (γ - γ')) p := by
  obtain ⟨δ, hδ, h1⟩ := exists_hess_tolerance d (S := γ + B) (γ := γ + B) (hγ.add hB) (hγ.add hB) hA
    (by rwa [ten_sub_self, hA0, ten_add_zero])
  refine ⟨δ, hδ, fun γ' hγ' hcl p hp => ?_⟩
  have h2 := h1 (γ' + B) (hγ'.add hB) (CloseOn.add_right hcl hγ hγ' hB) p hp
  rwa [ten_add_sub_add] at h2

/-- The Hessian condition remains true if a small multiple of a fixed tensor is added. -/
lemma eventually_hess {P Q : Ten M} (hP : IsSmoothSym P) (hQ : IsSmoothSym Q)
    (hpos : ∀ p ∈ d.closedDisk, 0 < d.hess P p) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ d.closedDisk, 0 < d.hess (P + η • Q) p := by
  obtain ⟨δ, hδ, h1⟩ := exists_hess_tolerance d (S := P) (γ := P) hP hP (actsBy_zero d.coord)
    (by rwa [ten_add_zero])
  filter_upwards [eventually_closeOn d hP hQ hδ] with η h2
  have h3 := h1 _ (hP.add (isSmoothSym_const_smul hQ η)) h2
  rwa [ten_add_zero] at h3

end Hessian

section Coefficients

variable (d : CoordDisk M)

/-- A positive coefficient remains positive for a small change of the metric. -/
lemma exists_coef_tolerance {γ : Ten M} {c : M → ℝ} (hc : ContinuousOn c d.closedDisk)
    (hpos : ∀ p ∈ d.closedDisk, 0 < c p) {lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hlam : ∀ j k, ContinuousOn (fun x => lam x j k) (d.coord '' d.closedDisk)) :
    ∃ δ > 0, ∀ γ' : Ten M, CloseOn d δ γ γ' →
      ∀ p ∈ d.closedDisk, 0 < c p + ell d lam (γ - γ') p := by
  obtain ⟨m, hm, h1⟩ := d.isCompact_closedDisk.exists_forall_le' hc hpos
  obtain ⟨C, hC, h2⟩ := exists_common_bound (ι := Fin 2 × Fin 2) (isCompact_coord_image d)
    (f := fun a x => lam x a.1 a.2) fun a => hlam a.1 a.2
  refine ⟨m / (4 * C), by positivity, fun γ' hcl p hp => ?_⟩
  have hx := mem_image_of_mem d.coord hp
  have h3 : ∀ i j, |lam (d.coord p) i j * tenMat (γ - γ') d.coord (d.coord p) i j| < m / 4 :=
    fun i j => by
      have h4 := (hcl _ hx i j).1
      rw [abs_sub_comm] at h4
      rw [abs_mul]
      calc _ ≤ C * |tenMat (γ - γ') d.coord (d.coord p) i j| :=
            mul_le_mul_of_nonneg_right (h2 (i, j) _ hx) (abs_nonneg _)
        _ < C * (m / (4 * C)) := mul_lt_mul_of_pos_left h4 hC
        _ = m / 4 := by field_simp
  have h5 := h1 p hp
  simp only [ell, Fin.sum_univ_two]
  linarith [(abs_lt.1 (h3 0 0)).1, (abs_lt.1 (h3 0 1)).1, (abs_lt.1 (h3 1 0)).1,
    (abs_lt.1 (h3 1 1)).1]

/-- One plus a small multiple of a continuous function is positive on a closed disk. -/
lemma eventually_coef_pos {f : M → ℝ} (hf : ContinuousOn f d.closedDisk) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ d.closedDisk, 0 < 1 - η * f p := by
  obtain ⟨C, -, h1⟩ := d.isCompact_closedDisk.exists_bound_of_continuousOn hf |>.imp
    fun C hC => (⟨trivial, hC⟩ : True ∧ _)
  filter_upwards [eventually_mul_lt (C := C) one_pos, self_mem_nhdsWithin] with η h2 h3 p hp
  have hη : 0 < η := h3
  have h4 : f p ≤ C := (le_abs_self _).trans (h1 p hp)
  have h5 := mul_le_mul_of_nonneg_left h4 hη.le
  linarith

end Coefficients

section FineBounds

variable [IsManifold (𝓡 2) ∞ M]

/-- A finite family of charts with compact sets and tolerances is part of a fine bound. -/
lemma exists_fineBound_fintype [Nonempty M] {κ : Type*} [Fintype κ]
    (φ : κ → OpenPartialHomeomorph M (E 2)) (hφ : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (K : κ → Set (E 2)) (hK : ∀ i, IsCompact (K i)) (hs : ∀ i, K i ⊆ (φ i).target)
    (δ : κ → ℝ) (hδ : ∀ i, 0 < δ i) :
    ∃ β : FineBound M, ∀ i, ∃ k, β.chart k = φ i ∧ β.K k = K i ∧ β.bound k = δ i := by
  let s := Fintype.equivFin κ
  obtain ⟨β, hβ⟩ := exists_fineBound (fun i => φ (s.symm i)) (fun i => hφ _) (fun i => K (s.symm i))
    (fun i => hK _) (fun i => hs _) (fun i => δ (s.symm i)) fun i => hδ _
  refine ⟨β, fun i => ⟨s i, ?_⟩⟩
  have h1 := hβ (s i)
  simp only [s.symm_apply_apply] at h1
  exact h1

/-- A closed surface is covered by finitely many compact sets in charts. -/
lemma exists_compact_cover {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [CompactSpace M] : ∃ (t : Finset M) (K : M → Set (E 2)),
    (∀ q, IsCompact (K q) ∧ K q ⊆ (chartAt (E 2) q).target) ∧
      ∀ p, ∃ q ∈ t, p ∈ (chartAt (E 2) q).source ∧ chartAt (E 2) q p ∈ K q := by
  have h1 : ∀ q : M, ∃ r > 0, Metric.closedBall (chartAt (E 2) q q) r ⊆ (chartAt (E 2) q).target :=
    fun q => Metric.nhds_basis_closedBall.mem_iff.1
      ((chartAt (E 2) q).open_target.mem_nhds (mem_chart_target (E 2) q))
  choose r hr h2 using h1
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun q : M => (chartAt (E 2) q).source ∩
    chartAt (E 2) q ⁻¹' Metric.closedBall (chartAt (E 2) q q) (r q)) fun q _ =>
      inter_mem (chart_source_mem_nhds (E 2) q) (((chartAt (E 2) q).continuousAt
        (mem_chart_source (E 2) q)).preimage_mem_nhds (Metric.closedBall_mem_nhds _ (hr q)))
  refine ⟨t, fun q => Metric.closedBall (chartAt (E 2) q q) (r q),
    fun q => ⟨isCompact_closedBall _ _, h2 q⟩, fun p => ?_⟩
  obtain ⟨q, hq, h3⟩ := mem_iUnion₂.1 (ht (mem_univ p))
  exact ⟨q, hq, h3⟩

/-- One fine bound for tolerances on finitely many closed disks and for the distance. -/
lemma exists_joint_bound [Nonempty M] [CompactSpace M] {κ : Type*} [Fintype κ] (d : κ → CoordDisk M)
    {δ : κ → ℝ} (hδ : ∀ i, 0 < δ i) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : FineBound M, (∀ F F' : M → E 4, β.MapClose F F' → ∀ p, dist (F' p) (F p) < ε) ∧
      ∀ T T' : Ten M, β.TenClose T T' → ∀ i, CloseOn (d i) (δ i) T T' := by
  obtain ⟨t, K, hK, ht⟩ := exists_compact_cover (M := M)
  obtain ⟨β, hβ⟩ := exists_fineBound_fintype (κ := κ ⊕ t)
    (Sum.elim (fun i => (d i).coord) fun q => chartAt (E 2) q.1)
    (by
      rintro (i | q)
      · exact (d i).coord_mem
      · exact IsManifold.chart_mem_maximalAtlas _)
    (Sum.elim (fun i => (d i).coord '' (d i).closedDisk) fun q => K q.1)
    (by
      rintro (i | q)
      · exact isCompact_coord_image (d i)
      · exact (hK q.1).1)
    (by
      rintro (i | q)
      · exact coord_image_subset (d i)
      · exact (hK q.1).2)
    (Sum.elim δ fun _ => ε)
    (by
      rintro (i | q)
      · exact hδ i
      · exact hε)
  refine ⟨β, fun F F' h p => ?_, fun T T' h i x hx j k => ?_⟩
  · obtain ⟨q, hq, h1, h2⟩ := ht p
    obtain ⟨k, h3, h4, h5⟩ := hβ (Sum.inr ⟨q, hq⟩)
    have h6 := (h k (chartAt (E 2) q p) (by rw [h4]; exact h2)).1
    rw [h3, h5] at h6
    simp only [Sum.elim_inr, (chartAt (E 2) q).left_inv h1] at h6
    rwa [dist_eq_norm]
  · obtain ⟨l, h3, h4, h5⟩ := hβ (Sum.inl i)
    have h6 := h l x (by rw [h4]; exact hx) j k
    rwa [h3, h5] at h6

end FineBounds

end SurfaceEmbedding.CoreJoin
