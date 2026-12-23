-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Jets.Limit
public import SurfaceEmbedding.Proofs.Jets.Bump
public import SurfaceEmbedding.Proofs.Jets.Marked

@[expose] public section

/-!
# The conditions that are kept during the changes
-/

namespace SurfaceEmbedding.Jets

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

section Congr

variable {F F' : M → E 4} {χ : OpenPartialHomeomorph M (E 2)} {x : E 2}

omit [ChartedSpace (E 2) M] in
theorem read_congr (hx : x ∈ χ.target) (h : F =ᶠ[𝓝 (χ.symm x)] F') :
    F ∘ χ.symm =ᶠ[𝓝 x] F' ∘ χ.symm := (χ.continuousAt_symm hx).eventually h

theorem tenMat_gam_congr (hx : x ∈ χ.target) (h : F =ᶠ[𝓝 (χ.symm x)] F') (i j : Fin 2) :
    (fun y => tenMat (gam F) χ y i j) =ᶠ[𝓝 x] fun y => tenMat (gam F') χ y i j := by
  filter_upwards [(χ.continuousAt_symm hx).eventually h.eventuallyEq_nhds] with y hy
  rw [tenMat_apply, tenMat_apply, gam_congr hy]

end Congr

/-- The changed map is smooth and close to `F`, with a close metric, and equals `F` near `C`. -/
structure Ok {κ : Type*} (N : Net M κ) (β : FineBound M) (C : Set M) (F F' : M → E 4) : Prop where
  smooth : Smooth F'
  close : N.Close F F'
  mapClose : β.MapClose F F'
  tenClose : β.TenClose (gam F) (gam F')
  eq : ∀ p ∈ C, F' =ᶠ[𝓝 p] F

namespace Ok

variable {κ : Type*} {N : Net M κ} {β : FineBound M} {C : Set M} {F F' : M → E 4}

theorem refl (hF : Smooth F) : Ok N β C F F := by
  refine ⟨hF, fun k x _ => ?_, fun k x _ => ?_, fun k x _ i j => ?_, fun p _ => EventuallyEq.rfl⟩
  · simpa using N.bound_pos k
  · simpa using β.bound_pos k
  · simpa using β.bound_pos k

theorem mono (h : Ok N β C F F') {C' : Set M} (hC : C' ⊆ C) : Ok N β C' F F' :=
  ⟨h.smooth, h.close, h.mapClose, h.tenClose, fun p hp => h.eq p (hC hp)⟩

/-- The conditions are local. -/
theorem of_local {F₁ : M → E 4} (h : ∀ p, ∃ F', Ok N β C F F' ∧ F₁ =ᶠ[𝓝 p] F') : Ok N β C F F₁ := by
  refine ⟨fun p => ?_, fun k x hx => ?_, fun k x hx => ?_, fun k x hx i j => ?_, fun p hp => ?_⟩
  · obtain ⟨F', h1, h2⟩ := h p
    exact (h1.smooth p).congr_of_eventuallyEq h2
  · obtain ⟨F', h1, h2⟩ := h ((N.chart k).symm x)
    rw [h2.eq_of_nhds, (read_congr (N.K_subset k hx) h2).fderiv_eq]
    exact h1.close k x hx
  · obtain ⟨F', h1, h2⟩ := h ((β.chart k).symm x)
    rw [h2.eq_of_nhds, (read_congr (β.K_subset k hx) h2).fderiv_eq]
    exact h1.mapClose k x hx
  · obtain ⟨F', h1, h2⟩ := h ((β.chart k).symm x)
    have h3 := tenMat_gam_congr (β.K_subset k hx) h2 i j
    rw [h3.eq_of_nhds, h3.fderiv_eq]
    exact h1.tenClose k x hx i j
  · obtain ⟨F', h1, h2⟩ := h p
    exact h2.trans (h1.eq p hp)

variable [IsManifold (𝓡 2) ∞ M]

/-- The conditions persist for the small members of a family. -/
theorem eventually [T2Space M] (h : Ok N β C F F') (hF : Smooth F) {τ : Type*} {l : Filter τ}
    {ψ : OpenPartialHomeomorph M (E 2)} {K : Set (E 2)} {f : τ → M → E 4} (hf : Fam l F' ψ K f)
    (hC : Disjoint (ψ.symm '' K) C) : ∀ᶠ r in l, Ok N β C F (f r) := by
  filter_upwards [hf.eventually_close N hF h.close, hf.eventually_close (ofFine β) hF h.mapClose,
    hf.eventually_tenClose β hF h.tenClose] with r h1 h2 h3
  exact ⟨hf.smooth r, h1, h2, h3, fun p hp =>
    (hf.eventuallyEq (disjoint_right.1 hC hp) r).trans (h.eq p hp)⟩

end Ok

section Conditions

variable {ι : Type*} (d : ι → CoordDisk M) (n : M → E 4)

/-- The pairing of the pure vector of the field `Yᵢ` with `n`. -/
noncomputable def pur (F : M → E 4) (i : ι) (p : M) : ℝ :=
  inner ℝ (secondForm F p ((d i).Y p) ((d i).Y p)) (n p)

/-- The conditions at a point for the circles that contain it. -/
def Good (F : M → E 4) (p : M) : Prop :=
  (∀ i, p ∈ (d i).circle → 0 < pur d n F i p) ∧ ∀ i j, i ≠ j → p ∈ (d i).circle → p ∈ (d j).circle →
    0 < crossTest F p ((d i).Y p) ((d j).Y p)

variable {d n} {F F' : M → E 4} {p : M}

theorem pur_congr (h : F =ᶠ[𝓝 p] F') (i : ι) : pur d n F i p = pur d n F' i p := by
  rw [pur, pur, secondForm_congr h]

theorem crossTest_congr (h : F =ᶠ[𝓝 p] F') (v w : E 2) : crossTest F p v w = crossTest F' p v w := by
  simp only [crossTest, secondForm_congr h]

theorem Good.congr (h : F =ᶠ[𝓝 p] F') (hg : Good d n F' p) : Good d n F p := by
  refine ⟨fun i hi => ?_, fun i j hij hi hj => ?_⟩
  · rw [pur_congr h]; exact hg.1 i hi
  · rw [crossTest_congr h]; exact hg.2 i j hij hi hj

variable [IsManifold (𝓡 2) ∞ M]

theorem pur_eq (hF : Imm F) {ψ : OpenPartialHomeomorph M (E 2)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ ψ.source) (i : ι) :
    pur d n F i p = inner ℝ (sform (F ∘ ψ.symm) (ψ p) (dch ψ p ((d i).Y p)) (dch ψ p ((d i).Y p)))
      (n p) := by
  rw [pur, secondForm_eq hF hψ hp]

omit [IsManifold (𝓡 2) ∞ M] in
theorem tendsto_sform_base (hF : Imm F) {ψ : OpenPartialHomeomorph M (E 2)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ ψ.source) {v w : M → E 2}
    (hv : ContinuousAt v p) (hw : ContinuousAt w p) :
    ContinuousAt (fun q => sform (F ∘ ψ.symm) (ψ q) (v q) (w q)) p := by
  have hG := (contDiffOn_read hF.1 hψ).contDiffAt (ψ.open_target.mem_nhds (ψ.map_source hp))
  have hc := (ψ.continuousAt hp).tendsto
  exact tendsto_nproj (injective_read hF hψ hp) ((contDiffAt_fderiv hG).continuousAt.tendsto.comp hc)
    (tendsto_apply (tendsto_apply ((contDiffAt_fderiv' (contDiffAt_fderiv'
      hG)).continuousAt.tendsto.comp hc) hv) hw)

/-- The pairing is continuous on the closed disk. -/
theorem continuousAt_pur (hF : Imm F) (i : ι) (hp : p ∈ (d i).coord.source) (hn : ContinuousAt n p) :
    ContinuousAt (pur d n F i) p := by
  have hψ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hps := mem_chart_source (E 2) p
  have hy := continuousAt_dch_Y hψ hp hps
  refine ((tendsto_sform_base hF hψ hps hy hy).inner (𝕜 := ℝ) hn).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (E 2) p).open_source.mem_nhds hps] with q hq using pur_eq hF hψ hq i

end Conditions

/-- The data of the lemma. The net controls the first derivatives. -/
structure Ctx {κ ι : Type*} [LinearOrder ι] (N : Net M κ) (F n : M → E 4) (d : ι → CoordDisk M)
    (P O : Set M) : Prop where
  imm : Imm F
  normal : IsUnitNormalOn F n Pᶜ
  isClosed_P : IsClosed P
  position : Position d
  disjoint : ∀ i, Disjoint P (d i).closedDisk
  isOpen_O : IsOpen O
  good : ∀ p ∈ O, Good d n F p
  third : ∀ F' : M → E 4, Smooth F' → N.Close F F' → Imm F' ∧
    ∀ p, ∀ v : TangentSpace (𝓡 2) p, ‖dmap F' p v - dmap F p v‖ ≤ 1 / 3 * ‖dmap F p v‖

namespace Ctx

variable {κ ι : Type*} [LinearOrder ι] {N : Net M κ} {F n F' : M → E 4} {d : ι → CoordDisk M}
  {P O C : Set M} {β : FineBound M}

theorem imm' (h : Ctx N F n d P O) (h' : Ok N β C F F') : Imm F' := (h.third F' h'.smooth h'.close).1

theorem circle_notMem (h : Ctx N F n d P O) {i : ι} {p : M} (hp : p ∈ (d i).circle) : p ∉ P :=
  fun hP => disjoint_left.1 (h.disjoint i) hP (circle_subset_closedDisk _ hp)

theorem marked_notMem (h : Ctx N F n d P O) {p : M} (hp : p ∈ marked d) : p ∉ P := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  exact h.circle_notMem (markedOn_subset i hi)

theorem continuousAt_n (h : Ctx N F n d P O) {p : M} (hp : p ∉ P) : ContinuousAt n p :=
  (h.normal.1.1.contMDiffAt (h.isClosed_P.isOpen_compl.mem_nhds hp)).continuousAt

theorem proj_ne_zero (h : Ctx N F n d P O) (h' : Ok N β C F F') {p : M} (hp : p ∉ P) :
    (normalSpace F' p).starProjection (n p) ≠ 0 :=
  normalProj_ne_zero (h.normal.1.2 p hp) (h.normal.2 p hp) ((h.third F' h'.smooth h'.close).2 p)

/-- The pairing of the transported normal with the normal is positive. -/
theorem inner_pos (h : Ctx N F n d P O) (h' : Ok N β C F F') {p : M} (hp : p ∉ P) :
    0 < inner ℝ (transport F' n p) (n p) := by
  have h0 := h.proj_ne_zero h' hp
  have h1 : transport F' n p ∈ normalSpace F' p :=
    Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
  have h2 := inner_transport_of_normal (n := n) h1
  have h3 : ‖transport F' n p‖ = 1 := by
    rw [transport, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  rw [real_inner_self_eq_norm_sq, h3, one_pow] at h2
  have h4 : 0 < ‖(normalSpace F' p).starProjection (n p)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 h0)
  have h5 : 0 < ‖(normalSpace F' p).starProjection (n p)‖⁻¹ * inner ℝ (transport F' n p) (n p) := by
    rw [← h2]
    exact one_pos
  exact pos_of_mul_pos_right h5 h4.le

variable [IsManifold (𝓡 2) ∞ M]

theorem unitNormal (h : Ctx N F n d P O) (h' : Ok N β C F F') :
    IsUnitNormalOn F' (transport F' n) Pᶜ :=
  isUnitNormalOn_transport (h.imm' h') h.isClosed_P.isOpen_compl h.normal.1.1
    fun _ hp => h.proj_ne_zero h' hp

/-- The data of a normal bump of the changed map. -/
theorem bumpData (h : Ctx N F n d P O) (h' : Ok N β C F F') {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ψ : OpenPartialHomeomorph M (E 2)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {K : Set (E 2)} (hK : IsCompact K)
    (hKs : K ⊆ ψ.target) (hKP : ∀ x ∈ K, ψ.symm x ∉ P) {σ : E 2 → V} {ζ : E 2 → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hζ : ContDiff ℝ ∞ ζ) (h0 : ∀ x ∉ K, ζ x = 0) :
    BumpData F' (transport F' n) ψ K σ ζ := by
  refine ⟨hψ, hK, hKs, h'.smooth, hσ, hζ, h0, fun x hx => ?_, fun p v => inner_transport v⟩
  filter_upwards [ψ.open_target.mem_nhds (hKs hx), (ψ.continuousAt_symm (hKs hx)).eventually
    (h.isClosed_P.isOpen_compl.mem_nhds (hKP x hx))] with y hy hy'
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp y (g := transport F' n) (f := ψ.symm)
    ((h.unitNormal h').1.1.contMDiffAt (h.isClosed_P.isOpen_compl.mem_nhds hy'))
    (contMDiffAt_symm_of_mem_maximalAtlas hψ hy))

end Ctx

end SurfaceEmbedding.Jets
