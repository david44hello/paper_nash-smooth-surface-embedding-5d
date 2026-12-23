-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.ClosedAssembly.Margin
public import SurfaceEmbedding.Proofs.ClosedAssembly.Operator

@[expose] public section

/-!
# Tolerances for the conditions of Lemma 2.4

The strict inequalities of Lemma 2.4 for the metric `γ` and the residual tensor `S - γ` remain true for all
metrics that are close enough to `γ` in `C¹` on the closed disks.
-/

namespace SurfaceEmbedding.ClosedAssembly

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- Two tensors are `δ`-close in `C¹` on the closed disk, in the coordinates of the disk. -/
def CloseOn (d : CoordDisk M) (δ : ℝ) (γ γ' : Ten M) : Prop :=
  ∀ x ∈ d.coord '' d.closedDisk, ∀ i j,
    |tenMat γ' d.coord x i j - tenMat γ d.coord x i j| < δ ∧
    ‖fderiv ℝ (fun y => tenMat γ' d.coord y i j) x - fderiv ℝ (fun y => tenMat γ d.coord y i j) x‖ < δ

lemma CloseOn.mono {d : CoordDisk M} {δ δ' : ℝ} {γ γ' : Ten M} (h : CloseOn d δ γ γ') (hδ : δ ≤ δ') :
    CloseOn d δ' γ γ' := fun x hx i j =>
  ⟨(h x hx i j).1.trans_le hδ, (h x hx i j).2.trans_le hδ⟩

lemma isCompact_coord_image (d : CoordDisk M) : IsCompact (d.coord '' d.closedDisk) :=
  d.isCompact_closedDisk.image_of_continuousOn (d.coord.continuousOn.mono d.image_subset)

lemma coord_image_subset (d : CoordDisk M) : d.coord '' d.closedDisk ⊆ d.coord.target :=
  image_subset_iff.2 fun _ hp => d.coord.map_source (d.image_subset hp)

/-- The Hessian condition is stable. -/
lemma exists_hess_tolerance (d : CoordDisk M) {S γ : Ten M} (hS : IsSmoothSym S)
    (hγ : IsSmoothSym γ) {A : Ten M → Ten M} (hA : ActsBy A d.coord)
    (hpos : ∀ p ∈ d.closedDisk, 0 < d.hess (γ + A (S - γ)) p) :
    ∃ δ > 0, ∀ γ' : Ten M, IsSmoothSym γ' → CloseOn d δ γ γ' →
      ∀ p ∈ d.closedDisk, 0 < d.hess (γ' + A (S - γ')) p := by
  obtain ⟨c, hc, hA⟩ := hA
  have hU := d.coord.open_target
  have hS' := hS.2 d.coord d.coord_mem
  have hKU := coord_image_subset d
  have key : ∀ T : Ten M, IsSmoothSym T → ∀ x ∈ d.coord.target,
      christoffel (tenMat (T + A (S - T)) d.coord) 0 1 1 x =
        chr (mix (tenMat S d.coord) c x (jet1 (tenMat T d.coord) x)) := fun T hT x hx => by
    rw [christoffel_eq_chr]
    refine congrArg chr (jet1_eq_mix hU hS' (hT.2 d.coord d.coord_mem) hc (fun y hy a b => ?_) hx)
    rw [tenMat_add, Matrix.add_apply, hA _ y hy]
    rfl
  have h0 : ∀ x ∈ d.coord '' d.closedDisk,
      0 < -chr (mix (tenMat S d.coord) c x (jet1 (tenMat γ d.coord) x)) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← key γ hγ _ (hKU (mem_image_of_mem _ hp))]
    exact hpos p hp
  obtain ⟨δ, hδ, h1⟩ := exists_margin (isCompact_coord_image d)
    ((continuousOn_jet1 hU (hγ.2 d.coord d.coord_mem)).mono hKU)
    (Φ := fun q => -chr (mix (tenMat S d.coord) c q.1 q.2)) (fun x hx => by
      have h2 := (continuousOn_mix hU hS' hc (x, jet1 (tenMat γ d.coord) x)
        ⟨hKU hx, mem_univ _⟩).mono (prod_mono hKU (subset_refl univ))
      have h3 : ContinuousAt chr (mix (tenMat S d.coord) c x (jet1 (tenMat γ d.coord) x)) :=
        continuousAt_chr (det_ne_zero_of_chr fun h => by
          have h4 := h0 x hx
          rw [h, neg_zero] at h4
          exact lt_irrefl _ h4)
      exact (ContinuousAt.comp_continuousWithinAt
        (f := fun q : E 2 × Jet1 => mix (tenMat S d.coord) c q.1 q.2) h3 h2).neg) h0
  refine ⟨δ, hδ, fun γ' hγ' hcl p hp => ?_⟩
  have hx := mem_image_of_mem d.coord hp
  have h2 := h1 _ hx _ (dist_jet1_lt hδ (hcl _ hx))
  rw [← key γ' hγ' _ (hKU hx)] at h2
  exact h2

/-- The positivity of the linear form is stable. -/
lemma exists_ell_tolerance (d : CoordDisk M) {S γ : Ten M} (hS : IsSmoothSym S)
    (hγ : IsSmoothSym γ) {lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hlam : ∀ j k, ContinuousOn (fun x => lam x j k) (d.coord '' d.closedDisk))
    (hpos : ∀ p ∈ d.closedDisk, 0 < ell d lam (S - γ) p) :
    ∃ δ > 0, ∀ γ' : Ten M, CloseOn d δ γ γ' → ∀ p ∈ d.closedDisk, 0 < ell d lam (S - γ') p := by
  have hU := d.coord.open_target
  have hKU := coord_image_subset d
  have hl : ∀ {f : E 2 → ℝ}, ContinuousOn f (d.coord '' d.closedDisk) →
      ContinuousOn (fun q : E 2 × Jet1 => f q.1) ((d.coord '' d.closedDisk) ×ˢ univ) := fun hf =>
    hf.comp continuousOn_fst fun q hq => hq.1
  have hξ : ∀ i j, Continuous fun q : E 2 × Jet1 => q.2.1 i j := fun i j => by fun_prop
  obtain ⟨Φ, hΦe⟩ : ∃ Φ : E 2 × Jet1 → ℝ, ∀ q, Φ q =
      ∑ i, ∑ j, lam q.1 i j * (tenMat S d.coord q.1 i j - q.2.1 i j) := ⟨_, fun _ => rfl⟩
  have hΦ : ContinuousOn Φ ((d.coord '' d.closedDisk) ×ˢ univ) := by
    refine ContinuousOn.congr ?_ fun q _ => hΦe q
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hl (hlam i j)).mul ((hl ((hS.2 d.coord d.coord_mem i j).continuousOn.mono hKU)).sub
        (hξ i j).continuousOn)
  have key : ∀ (T : Ten M) (p : M),
      Φ (d.coord p, jet1 (tenMat T d.coord) (d.coord p)) = ell d lam (S - T) p := fun T p => by
    rw [hΦe]
    rfl
  have h0 : ∀ x ∈ d.coord '' d.closedDisk, 0 < Φ (x, jet1 (tenMat γ d.coord) x) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [key]
    exact hpos p hp
  obtain ⟨δ, hδ, h1⟩ := exists_margin (isCompact_coord_image d)
    ((continuousOn_jet1 hU (hγ.2 d.coord d.coord_mem)).mono hKU)
    (fun x hx => hΦ _ ⟨hx, mem_univ _⟩) h0
  refine ⟨δ, hδ, fun γ' hcl p hp => ?_⟩
  have hx := mem_image_of_mem d.coord hp
  rw [← key]
  exact h1 _ hx _ (dist_jet1_lt hδ (hcl _ hx))

/-- A finite list of charts with compact sets and tolerances is part of a fine bound. -/
lemma exists_fineBound [IsManifold (𝓡 2) ∞ M] [Nonempty M] {N : ℕ}
    (φ : Fin N → OpenPartialHomeomorph M (E 2)) (hφ : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (K : Fin N → Set (E 2)) (hK : ∀ i, IsCompact (K i)) (hs : ∀ i, K i ⊆ (φ i).target)
    (δ : Fin N → ℝ) (hδ : ∀ i, 0 < δ i) :
    ∃ β : FineBound M, ∀ i : Fin N, β.chart i = φ i ∧ β.K i = K i ∧ β.bound i = δ i := by
  classical
  refine ⟨{
    chart := fun k => if h : k < N then φ ⟨k, h⟩ else chartAt (E 2) (Classical.arbitrary M)
    chart_mem := fun k => ?_
    K := fun k => if h : k < N then K ⟨k, h⟩ else ∅
    isCompact_K := fun k => ?_
    K_subset := fun k => ?_
    locallyFinite := fun p => ⟨univ, univ_mem, (Set.finite_Iio N).subset ?_⟩
    bound := fun k => if h : k < N then δ ⟨k, h⟩ else 1
    bound_pos := fun k => ?_ }, fun i => ?_⟩
  · split_ifs with h
    · exact hφ _
    · exact IsManifold.chart_mem_maximalAtlas _
  · split_ifs with h
    · exact hK _
    · exact isCompact_empty
  · split_ifs with h
    · exact hs _
    · exact empty_subset _
  · rintro k ⟨q, ⟨x, hx, -⟩, -⟩
    by_contra hk
    have hk' : ¬ k < N := hk
    simp only [hk', dite_false, mem_empty_iff_false] at hx
  · split_ifs with h
    · exact hδ _
    · exact one_pos
  · simp only [i.isLt, dite_true, Fin.eta, and_self]

/-- The open disks of a decomposition cover the surface. -/
lemma exists_mem_carrier [IsManifold (𝓡 2) ∞ M] {N : ℕ} {γ h h' : Ten M} {d : Fin N → CoordDisk M}
    {b : Fin N → M → ℝ} {lam : Fin N → E 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hD : IsDecomposition γ h h' d b lam) (hγ : IsSmoothSym γ) (hpos : IsPos γ) (p : M) :
    ∃ i, p ∈ (d i).carrier := by
  by_contra hp
  push Not at hp
  have h1 := hD.sum_eq γ hγ.1 p
  have h2 : ∀ i, diskOp (d i) (b i) (lam i) γ p = 0 := fun i => by
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    change b i p ^ 2 * ell (d i) (lam i) γ p * ((d i).dxL p v * (d i).dxL p w) = 0
    rw [hD.zero_b i p (hp i), zero_pow two_ne_zero, zero_mul, zero_mul]
  rw [finsum_eq_zero_of_forall_eq_zero h2] at h1
  have he : e 0 ≠ 0 := fun h => by simpa [e] using congrArg (fun v : E 2 => v 0) h
  have h3 := hpos p (e 0) he
  rw [h1] at h3
  exact lt_irrefl _ h3

end SurfaceEmbedding.ClosedAssembly
