-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.RealizationCq.Operators

@[expose] public section

/-!
# From the coordinates of a disk to all charts

A function in the coordinates of a disk that vanishes off the disk is extended by zero to the surface. Its
derivative bounds hold in every chart, for maps and for tensors.
-/

namespace SurfaceEmbedding.RealizationCq

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace ℝ X]

section Families

/-- A family of maps with the weights `b` in all charts, smooth for small `z`. -/
def MFam {n : ℕ} (m : ℕ∞) (b : ℕ → ℝ → ℝ) (f : ℝ → M → E n) : Prop :=
  ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, ∀ K ⊆ φ.target, IsCompact K →
    Fam m b K fun z x => f z (φ.symm x)

/-- A family of tensors with the weights `b` in all charts, smooth for small `z`. -/
def TFam (m : ℕ∞) (b : ℕ → ℝ → ℝ) (T : ℝ → Ten M) : Prop :=
  ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, ∀ K ⊆ φ.target, IsCompact K → ∀ i j,
    Fam m b K fun z x => tenMat (T z) φ x i j

variable {m : ℕ∞} {b : ℕ → ℝ → ℝ}

theorem contDiffAt_read {n : ℕ} {f : M → E n} (hf : Smooth f) {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target) :
    ContDiffAt ℝ ∞ (fun x => f (φ.symm x)) x :=
  (Oblique.contDiffOn_read hf hφ).contDiffAt (φ.open_target.mem_nhds hx)

theorem mfam_of_bound {n : ℕ} {f : ℝ → M → E n} (hs : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (f z))
    (h : MapBound m b f) : MFam m b f := fun φ hφ K hK hKc =>
  ⟨hs.mono fun _ hz _ hx => contDiffAt_read hz hφ (hK hx), h φ hφ K hK hKc⟩

theorem MFam.bound {n : ℕ} {f : ℝ → M → E n} (h : MFam m b f) : MapBound m b f :=
  fun φ hφ K hK hKc => (h φ hφ K hK hKc).bound

theorem tfam_of_bound {T : ℝ → Ten M} (hs : ∀ᶠ z in 𝓝[>] (0 : ℝ), IsSmoothSym (T z))
    (h : TenBound m b T) : TFam m b T := fun φ hφ K hK hKc i j =>
  ⟨hs.mono fun _ hz _ hx => (hz.2 φ hφ i j).contDiffAt (φ.open_target.mem_nhds (hK hx)),
    h φ hφ K hK hKc i j⟩

theorem TFam.bound {T : ℝ → Ten M} (h : TFam m b T) : TenBound m b T :=
  fun φ hφ K hK hKc i j => (h φ hφ K hK hKc i j).bound

end Families

section Box

/-- A compact neighbourhood `K` of the closed disk in its coordinates and a compact set `Q` of 2-jets in `N`
that contains the jets near those of `F` over `K`. -/
structure Box (d : CoordDisk M) (N : Set PosJet) (F : M → E 4) where
  K : Set (E 2)
  Q : Set PosJet
  δ : ℝ
  isCompact_K : IsCompact K
  subset_interior : d.coord '' d.closedDisk ⊆ interior K
  K_subset : K ⊆ d.coord.target
  isCompact_Q : IsCompact Q
  Q_subset : Q ⊆ N
  δ_pos : 0 < δ
  near : ∀ x ∈ K, ∀ w : Fin 5 → E 4, ‖w - jet (d.read F) x‖ ≤ δ → (x, w) ∈ Q

theorem exists_box {d : CoordDisk M} {N : Set PosJet} {F : M → E 4} (hF : Smooth F) (hN : IsOpen N)
    (h : ∀ p ∈ d.closedDisk, (d.coord p, jet (d.read F) (d.coord p)) ∈ N) : Nonempty (Box d N F) := by
  have h1 : ContinuousOn (fun x => ((x, jet (d.read F) x) : PosJet)) d.coord.target :=
    continuousOn_id.prodMk (Oblique.continuousOn_jet d.coord.open_target
      (Oblique.contDiffOn_read hF d.coord_mem))
  obtain ⟨K, hK, hK1, hK2⟩ := exists_compact_between (Oblique.isCompact_coord_image d)
    (h1.isOpen_inter_preimage d.coord.open_target hN) (by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨d.coord.map_source (d.image_subset hp), h p hp⟩)
  have h2 := hK.image_of_continuousOn (h1.mono (hK2.trans inter_subset_left))
  obtain ⟨δ, hδ, hδN⟩ := h2.exists_cthickening_subset_open hN (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hK2 hx).2)
  refine ⟨⟨K, _, δ, hK, hK1, hK2.trans inter_subset_left, h2.cthickening, hδN, hδ, fun x hx w hw => ?_⟩⟩
  refine Metric.mem_cthickening_of_dist_le _ _ δ _ (mem_image_of_mem _ hx) ?_
  rw [Prod.dist_eq, dist_self, dist_eq_norm]
  exact max_le hδ.le hw

variable {d : CoordDisk M} {N : Set PosJet} {F : M → E 4}

theorem Box.nhds (B : Box d N F) {p : M} (hp : p ∈ d.closedDisk) : B.K ∈ 𝓝 (d.coord p) :=
  mem_interior_iff_mem_nhds.1 (B.subset_interior (mem_image_of_mem _ hp))

theorem Box.mem (B : Box d N F) {p : M} (hp : p ∈ d.closedDisk) : d.coord p ∈ B.K :=
  mem_of_mem_nhds (B.nhds hp)

end Box

section Cut

variable (d : CoordDisk M)

open Classical in
/-- A function in the coordinates of a disk, extended by zero. -/
noncomputable def cut (u : E 2 → X) (p : M) : X := if p ∈ d.closedDisk then u (d.coord p) else 0

theorem ext_phase {N : Set PosJet} (A : JetOp d N X) (G : M → E 4) (z : ℝ) :
    A.ext G (d.phase z) = cut d fun x => A.eval (d.read G) x (x 0 / z) := rfl

theorem ext_zero {N : Set PosJet} (A : JetOp d N X) (G : M → E 4) :
    (A.ext G fun _ => 0) = cut d fun x => A.eval (d.read G) x 0 := rfl

variable {d} {N : Set PosJet} {F : M → E 4}

omit [NormedSpace ℝ X] in
theorem cut_eq_in (B : Box d N F) {u : E 2 → X} (h0 : ∀ x ∈ B.K, d.coord.symm x ∉ d.carrier → u x = 0)
    {p : M} (hp : p ∈ d.closedDisk) : cut d u =ᶠ[𝓝 p] fun q => u (d.coord q) := by
  have hs := d.image_subset hp
  filter_upwards [d.coord.open_source.mem_nhds hs, (d.coord.continuousAt hs).preimage_mem_nhds
    (B.nhds hp)] with q hq hqK
  rw [cut]
  split_ifs with h
  · rfl
  · refine (h0 _ hqK ?_).symm
    rw [d.coord.left_inv hq]
    exact fun hc => h (Oblique.carrier_subset d hc)

omit [NormedSpace ℝ X] in
theorem cut_eq_out [T2Space M] {u : E 2 → X} {p : M} (hp : p ∉ d.closedDisk) :
    cut d u =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [(Oblique.isCompact_closedDisk d).isClosed.isOpen_compl.mem_nhds hp] with q hq
  exact ite_eq_right hq

variable {φ : OpenPartialHomeomorph M (E 2)} {m : ℕ∞} {b : ℕ → ℝ → ℝ}

theorem isCompact_part [T2Space M] (d : CoordDisk M) {K : Set (E 2)} (hK : K ⊆ φ.target)
    (hKc : IsCompact K) : IsCompact (K ∩ φ.symm ⁻¹' d.closedDisk) :=
  hKc.of_isClosed_subset ((φ.continuousOn_symm.mono hK).preimage_isClosed_of_isClosed hKc.isClosed
    (Oblique.isCompact_closedDisk d).isClosed) inter_subset_left

/-- A family that agrees locally with a family with weights or with zero. -/
theorem fam_local {K K₁ : Set (E 2)} {T v : ℝ → E 2 → X}
    (hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ k, 0 ≤ b k z) (hv : Fam m b K₁ v)
    (h1 : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ K₁, T z =ᶠ[𝓝 x] v z)
    (h0 : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ K, x ∉ K₁ → T z =ᶠ[𝓝 x] fun _ => 0) : Fam m b K T := by
  have h2 := hv.congr h1
  have h3 := (Fam.zero (X := X) (m := m) (K := K \ K₁) hb).congr (v := T)
    (h0.mono fun z hz x hx => hz x hx.1 hx.2)
  refine ⟨?_, fun k hk => ?_⟩
  · filter_upwards [h2.smooth, h3.smooth] with z h4 h5 x hx
    by_cases hx1 : x ∈ K₁
    · exact h4 x hx1
    · exact h5 x ⟨hx, hx1⟩
  · obtain ⟨C, hC⟩ := h2.bound k hk
    obtain ⟨D, hD⟩ := h3.bound k hk
    refine ⟨max C D, ?_⟩
    filter_upwards [hC, hD, hb] with z h4 h5 h6 x hx
    by_cases hx1 : x ∈ K₁
    · exact (h4 x hx1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h6 k))
    · exact (h5 x ⟨hx, hx1⟩).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (h6 k))

theorem change_mem (B : Box d N F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {K : Set (E 2)}
    (hK : K ⊆ φ.target) : ∀ x ∈ K ∩ φ.symm ⁻¹' d.closedDisk,
      ContDiffAt ℝ ∞ (d.coord ∘ φ.symm) x ∧ (d.coord ∘ φ.symm) x ∈ B.K := fun _ hx =>
  ⟨contDiffAt_chart_change d.coord_mem hφ (hK hx.1) (d.image_subset hx.2), B.mem hx.2⟩

/-- The extension by zero of a family of functions, read in any chart. -/
theorem fam_cut [T2Space M] (B : Box d N F) {u : ℝ → E 2 → X} (hb : Mono b) (hu : Fam m b B.K u)
    (h0 : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ B.K, d.coord.symm x ∉ d.carrier → u z x = 0)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {K : Set (E 2)} (hK : K ⊆ φ.target)
    (hKc : IsCompact K) : Fam m b K fun z x => cut d (u z) (φ.symm x) := by
  have h1 := hu.comp_const hb (isCompact_part d hK hKc) (change_mem B hφ hK)
  refine fam_local (hb.mono fun _ hz => hz.1) h1 ?_ (.of_forall fun z x hx hx1 => ?_)
  · filter_upwards [h0] with z hz x hx
    exact (φ.continuousAt_symm (hK hx.1)).eventually (cut_eq_in B hz hx.2)
  · exact (φ.continuousAt_symm (hK hx)).eventually (cut_eq_out fun h => hx1 ⟨hx, h⟩)

theorem mfam_cut [T2Space M] {n : ℕ} (B : Box d N F) {u : ℝ → E 2 → E n} (hb : Mono b)
    (hu : Fam m b B.K u)
    (h0 : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ B.K, d.coord.symm x ∉ d.carrier → u z x = 0) :
    MFam m b fun z => (cut d (u z) : M → E n) := fun _ hφ _ hK hKc => fam_cut B hb hu h0 hφ hK hKc

theorem smooth_cut [T2Space M] {n : ℕ} (B : Box d N F) {u : E 2 → E n}
    (hu : ∀ x ∈ B.K, ContDiffAt ℝ ∞ u x) (h0 : ∀ x ∈ B.K, d.coord.symm x ∉ d.carrier → u x = 0) :
    Smooth (cut d u) := by
  intro p
  by_cases hp : p ∈ d.closedDisk
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ (cut_eq_in B h0 hp)
    exact (contMDiffAt_iff_contDiffAt.2 (hu _ (B.mem hp))).comp p
      (contMDiffAt_of_mem_maximalAtlas d.coord_mem (d.image_subset hp))
  · exact contMDiffAt_const.congr_of_eventuallyEq (cut_eq_out hp)

end Cut

section CutTensor

variable [IsManifold (𝓡 2) ∞ M] {d : CoordDisk M} {N : Set PosJet} {F : M → E 4}
  {φ : OpenPartialHomeomorph M (E 2)} {m : ℕ∞} {b : ℕ → ℝ → ℝ}

/-- An entry of a matrix, as a linear function. -/
noncomputable def entry (k l : Fin 2) : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) l).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℝ) k)

omit [IsManifold (𝓡 2) ∞ M] in
theorem tenMat_toTen(w : M → Fin 2 → Fin 2 → ℝ) (x : E 2) (i j : Fin 2) :
    tenMat (d.toTen w) φ x i j = ∑ k, ∑ l, w (φ.symm x) k l *
      (d.dL k (φ.symm x) (coordVec φ i x) * d.dL l (φ.symm x) (coordVec φ j x)) := by
  simp only [tenMat_apply, CoordDisk.toTen, Fin.sum_univ_two]
  rfl

/-- The differentials of the coordinates on the coordinate vectors of another chart. -/
theorem dL_coordVec (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target)
    (hp : φ.symm x ∈ d.coord.source) (k i : Fin 2) :
    d.dL k (φ.symm x) (coordVec φ i x) = pdv i (d.coord ∘ φ.symm) x k := by
  have h3 := mfderiv_comp x ((mdifferentiable_of_mem d.coord_mem).mdifferentiableAt hp)
    ((mdifferentiable_of_mem hφ).mdifferentiableAt_symm hx)
  have h4 := congrArg (fun L => L (e i)) h3
  rw [mfderiv_eq_fderiv] at h4
  exact (congrArg (fun v : E 2 => v k) h4).symm

/-- The tensor with the matrix `u` in the coordinates of the disk, extended by zero, read in any chart. -/
theorem fam_cutTen [T2Space M] (B : Box d N F) {u : ℝ → E 2 → Fin 2 → Fin 2 → ℝ} (hb : Mono b)
    (hu : Fam m b B.K u)
    (h0 : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ B.K, d.coord.symm x ∉ d.carrier → u z x = 0)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {K : Set (E 2)} (hK : K ⊆ φ.target)
    (hKc : IsCompact K) (i j : Fin 2) :
    Fam m b K fun z x => tenMat (d.toTen (cut d (u z))) φ x i j := by
  have hb0 := hb.mono fun _ hz => hz.1
  have hP := isCompact_part d hK hKc
  have h1 := hu.comp_const hb hP (change_mem B hφ hK)
  have h2 : ∀ k l : Fin 2, Fam m one (K ∩ φ.symm ⁻¹' d.closedDisk) fun _ x =>
      pdv i (d.coord ∘ φ.symm) x k * pdv j (d.coord ∘ φ.symm) x l := fun k l =>
    fam_const hP fun x hx => by
      have h3 := (change_mem B hφ hK x hx).1
      exact ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x (contDiffAt_pdv h3 i)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.contDiffAt.comp x (contDiffAt_pdv h3 j))
  have h3 : Fam m b (K ∩ φ.symm ⁻¹' d.closedDisk) fun z x => ∑ k, ∑ l,
      u z ((d.coord ∘ φ.symm) x) k l *
        (pdv i (d.coord ∘ φ.symm) x k * pdv j (d.coord ∘ φ.symm) x l) := by
    refine Fam.sum hb0 fun k _ => Fam.sum hb0 fun l _ => ?_
    have h4 : Fam m b (K ∩ φ.symm ⁻¹' d.closedDisk) fun z x => u z ((d.coord ∘ φ.symm) x) k l :=
      h1.clm (entry k l)
    exact h4.bilinear (ContinuousLinearMap.mul ℝ ℝ) (h2 k l) hb0 (.of_forall fun _ _ => zero_le_one)
      (hb.mono fun z hz k l => by rw [one, mul_one]; exact hz.2 _ _ (Nat.le_add_right _ _))
  refine fam_local hb0 h3 ?_ (.of_forall fun z x hx hx1 => ?_)
  · filter_upwards [h0] with z hz x hx
    have hs := d.image_subset hx.2
    filter_upwards [(φ.continuousAt_symm (hK hx.1)).eventually (cut_eq_in B hz hx.2),
      φ.open_target.mem_nhds (hK hx.1), (φ.continuousAt_symm (hK hx.1)).eventually
        (d.coord.open_source.mem_nhds hs)] with y hy hy1 hy2
    simp only [tenMat_toTen, dL_coordVec hφ hy1 hy2, hy, Function.comp_apply]
  · filter_upwards [(φ.continuousAt_symm (hK hx)).eventually
      (cut_eq_out (u := u z) fun h => hx1 ⟨hx, h⟩)] with y hy
    simp [tenMat_toTen, hy]

theorem tfam_cut [T2Space M] (B : Box d N F) {u : ℝ → E 2 → Fin 2 → Fin 2 → ℝ} (hb : Mono b)
    (hu : Fam m b B.K u)
    (h0 : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ B.K, d.coord.symm x ∉ d.carrier → u z x = 0) :
    TFam m b fun z => d.toTen (cut d (u z)) := fun _ hφ _ hK hKc i j =>
  fam_cutTen B hb hu h0 hφ hK hKc i j

theorem isSmoothSym_cut [T2Space M] (B : Box d N F) {u : E 2 → Fin 2 → Fin 2 → ℝ}
    (hu : ∀ x ∈ B.K, ContDiffAt ℝ ∞ u x) (h0 : ∀ x ∈ B.K, d.coord.symm x ∉ d.carrier → u x = 0)
    (hsym : ∀ x ∈ B.K, ∀ i j, u x i j = u x j i) : IsSmoothSym (d.toTen (cut d u)) := by
  refine isSmoothSym_of_charts (fun p v w => ?_) fun p => ⟨chartAt (E 2) p,
    IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p, fun i j => ?_⟩
  · have h1 : cut d u p 0 1 = cut d u p 1 0 := by
      by_cases hp : p ∈ d.closedDisk
      · simp only [cut, ite_eq_left hp]
        exact hsym _ (B.mem hp) 0 1
      · simp [cut, hp]
    simp only [CoordDisk.toTen, Fin.sum_univ_two, h1]
    change _ * (d.dL 0 p v * d.dL 0 p w) + _ * (d.dL 0 p v * d.dL 1 p w) +
        (_ * (d.dL 1 p v * d.dL 0 p w) + _ * (d.dL 1 p v * d.dL 1 p w)) =
      _ * (d.dL 0 p w * d.dL 0 p v) + _ * (d.dL 0 p w * d.dL 1 p v) +
        (_ * (d.dL 1 p w * d.dL 0 p v) + _ * (d.dL 1 p w * d.dL 1 p v))
    ring
  · have h1 := fam_cutTen (m := ⊤) (φ := chartAt (E 2) p) B mono_one
      (fam_const B.isCompact_K hu) (.of_forall fun _ => h0) (IsManifold.chart_mem_maximalAtlas p)
      (singleton_subset_iff.2 (mem_chart_target (E 2) p)) isCompact_singleton i j
    obtain ⟨z, hz⟩ := h1.smooth.exists
    exact hz _ rfl

end CutTensor

end SurfaceEmbedding.RealizationCq
