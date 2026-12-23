-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.OpenStep
public import SurfaceEmbedding.Proofs.ClosedAssembly
public import SurfaceEmbedding.Proofs.OpenLimit.Limits

@[expose] public section

/-!
# The sequence of corrections on an open surface

The metric before step `j` has the form `G + ∑_{i < j} T_i (S - G)` for a virtual initial metric
`G`, where `S` is the prescribed metric and `T_i` are the operators of the disks. One step adds
`T_j (S - G)` and an error tensor that vanishes on the disks up to `j`. So the error can be added
to `G`, and the form of the metric is preserved. The error is so small in the fine `C¹` topology
that the strict inequalities of Lemma 2.4 remain true for the new virtual metric.
-/

namespace SurfaceEmbedding.OpenLimit

open Set Topology Manifold Filter Paper ClosedAssembly
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The strict inequalities of Lemma 2.4 for a sequence of disks, a metric `G` and the residual
tensor `S - G`. -/
structure Good (d : ℕ → CoordDisk M) (b : ℕ → M → ℝ) (lam : ℕ → E 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (S G : Ten M) : Prop where
  ell_pos : ∀ i, ∀ p ∈ (d i).closedDisk, 0 < ell (d i) (lam i) (S - G) p
  hess_pos : ∀ i, ∀ p ∈ (d i).closedDisk,
    0 < (d i).hess (G + ∑ j ∈ Finset.Iio i, diskOp (d j) (b j) (lam j) (S - G)) p

/-- The fine bound with the closed disks of a locally finite sequence as compact sets. -/
noncomputable def diskBound (d : ℕ → CoordDisk M) (hd : LocallyFinite fun i => (d i).closedDisk)
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 < δ i) : FineBound M where
  chart i := (d i).coord
  chart_mem i := (d i).coord_mem
  K i := (d i).coord '' (d i).closedDisk
  isCompact_K i := isCompact_coord_image (d i)
  K_subset i := coord_image_subset (d i)
  locallyFinite := hd.subset fun i => by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [(d i).coord.left_inv ((d i).image_subset hp)]
    exact hp
  bound := δ
  bound_pos := hδ

lemma diskOp_apply_eq_zero (d : CoordDisk M) {b : M → ℝ} (h0 : ∀ p ∉ d.carrier, b p = 0)
    (lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (H : Ten M) {p : M} (hp : p ∉ d.carrier) :
    diskOp d b lam H p = 0 := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  change b p ^ 2 * ell d lam H p * (d.dxL p v * d.dxL p w) = 0
  rw [h0 p hp, zero_pow two_ne_zero, zero_mul, zero_mul]

/-- The operator of a disk does not see a tensor that vanishes on the disk. -/
lemma diskOp_congr (d : CoordDisk M) {b : M → ℝ} (h0 : ∀ p ∉ d.carrier, b p = 0)
    (lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ) {H H' : Ten M} (h : ∀ p ∈ d.closedDisk, H p = H' p) :
    diskOp d b lam H = diskOp d b lam H' := by
  funext p
  by_cases hp : p ∈ d.carrier
  · have h1 : ell d lam H p = ell d lam H' p := by
      have h2 : H (d.coord.symm (d.coord p)) = H' (d.coord.symm (d.coord p)) := by
        have h3 := d.carrier_subset hp
        rw [d.coord.left_inv (d.image_subset h3)]
        exact h p h3
      simp only [ell, tenMat_apply, h2]
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    change b p ^ 2 * ell d lam H p * (d.dxL p v * d.dxL p w) =
      b p ^ 2 * ell d lam H' p * (d.dxL p v * d.dxL p w)
    rw [h1]
  · rw [diskOp_apply_eq_zero d h0 lam H hp, diskOp_apply_eq_zero d h0 lam H' hp]

section Tolerance

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] {d : ℕ → CoordDisk M} {b : ℕ → M → ℝ}
  {lam : ℕ → E 2 → Matrix (Fin 2) (Fin 2) ℝ} {S G : Ten M}

/-- The operators of a decomposition act by smooth coefficients. -/
lemma actsBy_of_decomposition {γ h h' : Ten M} (hD : IsDecomposition γ h h' d b lam) (j : ℕ)
    {φ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) :
    ActsBy (diskOp (d j) (b j) (lam j)) φ := by
  obtain ⟨O, hO, hdO, hlam⟩ := hD.smooth_lam j
  exact actsBy_diskOp (d j) (hD.smooth_b j) (hD.zero_b j) hO hdO hlam hφ

/-- The strict inequalities remain true for tensors that are close on every disk. -/
lemma exists_good_tolerance {γ h h' : Ten M} (hD : IsDecomposition γ h h' d b lam)
    (hS : IsSmoothSym S) (hG : IsSmoothSym G) (hg : Good d b lam S G) :
    ∃ δ : ℕ → ℝ, (∀ i, 0 < δ i) ∧ ∀ G' : Ten M, IsSmoothSym G' →
      (∀ i, CloseOn (d i) (δ i) G G') → Good d b lam S G' := by
  have hact : ∀ i, ActsBy (fun H => ∑ j ∈ Finset.Iio i, diskOp (d j) (b j) (lam j) H) (d i).coord :=
    fun i => ActsBy.sum _ fun j => actsBy_of_decomposition hD j (d i).coord_mem
  choose O hO hdO hlam using hD.smooth_lam
  choose δ₁ hδ₁ h₁ using fun i => exists_hess_tolerance (d i) hS hG (hact i) (hg.hess_pos i)
  choose δ₂ hδ₂ h₂ using fun i => exists_ell_tolerance (d i) hS hG
    (fun j k => (hlam i j k).continuousOn.mono (hdO i)) (hg.ell_pos i)
  exact ⟨fun i => min (δ₁ i) (δ₂ i), fun i => lt_min (hδ₁ i) (hδ₂ i), fun G' hG' hcl =>
    ⟨fun i => h₂ i _ ((hcl i).mono (min_le_right _ _)),
      fun i => h₁ i _ hG' ((hcl i).mono (min_le_left _ _))⟩⟩

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
/-- Closeness in the bound of the disks. -/
lemma closeOn_of_tenClose {hd : LocallyFinite fun i => (d i).closedDisk} {δ : ℕ → ℝ}
    {hδ : ∀ i, 0 < δ i} {T T' : Ten M} (h : (diskBound d hd δ hδ).TenClose T T') (i : ℕ) :
    CloseOn (d i) (δ i) T T' := fun x hx k l => h i x hx k l

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
/-- Closeness depends only on the difference of the tensors. -/
lemma CloseOn.add_sub {D : CoordDisk M} {δ : ℝ} {T T' : Ten M} (hT : IsSmoothSym T)
    (hT' : IsSmoothSym T') (hG : IsSmoothSym G) (h : CloseOn D δ T T') :
    CloseOn D δ G (G + (T' - T)) := by
  intro x hx i j
  have hx' := coord_image_subset D hx
  have hdiff : ∀ {R : Ten M}, IsSmoothSym R →
      DifferentiableAt ℝ (fun y => tenMat R D.coord y i j) x := fun hR =>
    ((hR.2 D.coord D.coord_mem i j).contDiffAt
      (D.coord.open_target.mem_nhds hx')).differentiableAt (by simp)
  obtain ⟨h1, h2⟩ := h x hx i j
  have h3 : ∀ y, tenMat (G + (T' - T)) D.coord y i j =
      tenMat G D.coord y i j + (tenMat T' D.coord y i j - tenMat T D.coord y i j) := fun _ => rfl
  constructor
  · rw [h3, add_sub_cancel_left]
    exact h1
  · simp only [h3]
    rw [fderiv_fun_add (hdiff hG) ((hdiff hT').fun_sub (hdiff hT)),
      fderiv_fun_sub (hdiff hT') (hdiff hT), add_sub_cancel_left]
    exact h2

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
/-- The open disks of a decomposition cover the surface. -/
lemma exists_mem_carrier_nat {γ h h' : Ten M} (hD : IsDecomposition γ h h' d b lam)
    (hγ : IsSmoothSym γ) (hpos : IsPos γ) (p : M) : ∃ i, p ∈ (d i).carrier := by
  by_contra hp
  push Not at hp
  have h1 := hD.sum_eq γ hγ.1 p
  rw [finsum_eq_zero_of_forall_eq_zero fun i =>
    diskOp_apply_eq_zero (d i) (hD.zero_b i) (lam i) γ (hp i)] at h1
  have he : e 0 ≠ 0 := fun h => by simpa [e] using congrArg (fun v : E 2 => v 0) h
  have h3 := hpos p (e 0) he
  rw [h1] at h3
  exact lt_irrefl _ h3

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
/-- At a point off the disks from `N` on, the partial sums from `N` on give the whole tensor. -/
lemma sum_Iio_eq {γ h h' : Ten M} (hD : IsDecomposition γ h h' d b lam) {H : Ten M}
    (hH : IsSmoothSym H) {p : M} {N : ℕ} (hp : ∀ i, p ∈ (d i).carrier → i < N) :
    (∑ i ∈ Finset.Iio N, diskOp (d i) (b i) (lam i) H) p = H p := by
  rw [Finset.sum_apply, hD.sum_eq H hH.1 p]
  refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
  rw [Finset.coe_Iio]
  refine hp i ?_
  by_contra hcon
  exact hi (diskOp_apply_eq_zero (d i) (hD.zero_b i) (lam i) H hcon)

end Tolerance

section Sequence

variable [IsManifold (𝓡 2) ∞ M]

/-- The data before a step: the map, its normal, the virtual initial metric, and the bound for
later changes. -/
structure Data (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] where
  F : M → E 4
  n : M → E 4
  G : Ten M
  c : ℝ

/-- The properties of the data before step `j`. The points of `K` at distance at least `1 / (j + 1)`
for `ρ` are separated by the lift by at least `c`. -/
structure Before {k : ℕ} (w : M → E k) (d : ℕ → CoordDisk M) (b : ℕ → M → ℝ)
    (lam : ℕ → E 2 → Matrix (Fin 2) (Fin 2) ℝ) (S : Ten M) (ρ : M → M → ℝ) (K : ℕ → Set M) (j : ℕ)
    (x : Data M) : Prop where
  state : OpenState w d j x.F x.n
  smooth_G : IsSmoothSym x.G
  good : Good d b lam S x.G
  metric : gam x.F = x.G + ∑ i ∈ Finset.Iio j, diskOp (d i) (b i) (lam i) (S - x.G)
  c_pos : 0 < x.c
  separation : ∀ p ∈ K j, ∀ q, 1 / ((j : ℝ) + 1) ≤ ρ p q →
    x.c ≤ dist (x.F p, w p) (x.F q, w q)

/-- The change of the data in step `j`. -/
structure Change (d : ℕ → CoordDisk M) (η : M → ℝ) (j : ℕ) (x y : Data M) : Prop where
  half : y.c ≤ x.c / 2
  close_c : ∀ p, dist (y.F p) (x.F p) ≤ x.c / 8
  close : ∀ p, dist (y.F p) (x.F p) ≤ (1 / 2) ^ (j + 2) * η p
  small : ∀ i ≤ j, ∀ z ∈ (d i).coord '' (d i).closedDisk, (d i).coord.symm z ∉ (d j).carrier →
    ∀ m ≤ j, ‖iteratedFDeriv ℝ m
      (fun t => y.F ((d i).coord.symm t) - x.F ((d i).coord.symm t)) z‖ ≤ (1 / 2) ^ j

omit [IsManifold (𝓡 2) ∞ M] in
/-- A sequence by dependent choice, with a property that depends on the index. -/
lemma exists_sequence_of_step {X : Type*} {P : ℕ → X → Prop} {R : ℕ → X → X → Prop}
    (hR : ∀ j x, P j x → ∃ y, P (j + 1) y ∧ R j x y) {x₀ : X} (h0 : P 0 x₀) :
    ∃ x : ℕ → X, x 0 = x₀ ∧ (∀ j, P j (x j)) ∧ ∀ j, R j (x j) (x (j + 1)) := by
  have : Nonempty X := ⟨x₀⟩
  choose! next h1 h2 using hR
  let x : ℕ → X := fun j => Nat.rec x₀ (fun j y => next j y) j
  have hP : ∀ j, P j (x j) := fun j => by
    induction j with
    | zero => exact h0
    | succ j ih => exact h1 j _ ih
  exact ⟨x, rfl, hP, fun j => h2 j _ (hP j)⟩

variable [T2Space M] [SecondCountableTopology M]

/-- One step for the data. -/
theorem exists_change (h22 : ∀ q, 2 ≤ q → Lemma22At.{u} q) (h25 : Lemma25.{u})
    (hM : IsOpenSurface M) {k : ℕ} {w : M → E k} (hw : Smooth w) {d : ℕ → CoordDisk M}
    {b : ℕ → M → ℝ} {lam : ℕ → E 2 → Matrix (Fin 2) (Fin 2) ℝ} {γ h h' : Ten M}
    (hD : IsDecomposition γ h h' d b lam) {S : Ten M} (hS : IsSmoothSym S) {ρ : M → M → ℝ}
    {K : ℕ → Set M}
    (hsep : ∀ (F : M → E 4) (j : ℕ), LiftEmb w F → ∃ c > 0, ∀ p ∈ K j, ∀ q,
      1 / ((j : ℝ) + 1) ≤ ρ p q → c ≤ dist (F p, w p) (F q, w q))
    {η : M → ℝ} (hη : Continuous η) (h0 : ∀ p, 0 < η p) (j : ℕ) (x : Data M)
    (hx : Before w d b lam S ρ K j x) :
    ∃ y, Before w d b lam S ρ K (j + 1) y ∧ Change d η j x y := by
  obtain ⟨F, n, G, c⟩ := x
  obtain ⟨hF, hG, hg, hmet, hc, hs⟩ := hx
  simp only at hF hG hg hmet hc hs
  have hSG := hS.sub hG
  obtain ⟨δ, hδ, hgood⟩ := exists_good_tolerance hD hS hG hg
  obtain ⟨O, hO, hdO, hlam⟩ := hD.smooth_lam j
  have ha := contMDiff_amplitude (d j) (hD.smooth_b j) (hD.zero_b j) hO hdO hlam hSG (hg.ell_pos j)
  have hsq := sq_amplitude (d j) (hD.zero_b j) (hg.ell_pos j)
  obtain ⟨F', n', V, K', hF', -, hVK, -, -, hV, hten, hdist, hsm⟩ := exists_open_step h22 h25 hM hw
    hD.position hF ha
    (fun p hp => mul_pos (hD.pos_b j p hp)
      (Real.sqrt_pos.2 (hg.ell_pos j p ((d j).carrier_subset hp))))
    (fun p hp => by rw [hD.zero_b j p hp, zero_mul])
    (by rw [hmet]; exact hg.hess_pos j)
    (K := ⋃ i ∈ Iic j, (d i).closedDisk)
    ((finite_Iic j).isCompact_biUnion fun i _ => (d i).isCompact_closedDisk)
    (subset_biUnion_of_mem (u := fun i => (d i).closedDisk) (mem_Iic.2 le_rfl))
    (diskBound d hD.position.locallyFinite δ hδ)
    (η := fun p => min (c / 8) ((1 / 2) ^ (j + 2) * η p))
    (continuous_const.min (continuous_const.mul hη))
    (fun p => lt_min (by positivity) (mul_pos (by positivity) (h0 p)))
    (ε := (1 / 2) ^ j) (by positivity) j
    (fun i : Fin (j + 1) => (d i).coord) (fun i => (d i).coord '' (d i).closedDisk)
    (fun i => (d i).coord_mem) (fun i => ⟨isCompact_coord_image _, coord_image_subset _⟩)
  rw [hsq] at hV hten
  set T := diskOp (d j) (b j) (lam j) (S - G) with hT
  have hTs : IsSmoothSym T := by
    rw [← hsq]
    refine isSmoothSym_sq (d j) (ha.pow 2) fun p hp => ?_
    rw [hD.zero_b j p hp, zero_mul, zero_pow two_ne_zero]
  have hγs : IsSmoothSym (gam F + T) := (isSmoothSym_gam hF.lift.1.1).add hTs
  have hγ' : IsSmoothSym (gam F') := isSmoothSym_gam hF'.lift.1.1
  set G' : Ten M := G + (gam F' - (gam F + T)) with hG'
  have hG's : IsSmoothSym G' := hG.add (hγ'.sub hγs)
  have hon : ∀ i ≤ j, ∀ p ∈ (d i).closedDisk, G' p = G p := fun i hi p hp => by
    have h1 : p ∉ V := fun hpV => hVK.notMem_of_mem_left hpV (mem_biUnion (mem_Iic.2 hi) hp)
    have h2 : G' p = G p + (gam F' p - (gam F + T) p) := rfl
    rw [h2, hV p h1]
    exact (congrArg (G p + ·) (sub_self _)).trans (add_zero _)
  have hop : ∀ i ∈ Finset.Iio (j + 1), diskOp (d i) (b i) (lam i) (S - G') =
      diskOp (d i) (b i) (lam i) (S - G) := fun i hi =>
    diskOp_congr (d i) (hD.zero_b i) (lam i) fun p hp => by
      have h2 : ∀ R : Ten M, (S - R) p = S p - R p := fun _ => rfl
      rw [h2, h2, hon i (Nat.lt_succ_iff.1 (Finset.mem_Iio.1 hi)) p hp]
  obtain ⟨c', hc', hs'⟩ := hsep F' (j + 1) hF'.lift
  refine ⟨⟨F', n', G', min c' (c / 2)⟩, ⟨hF', hG's, ?_, ?_, lt_min hc' (half_pos hc), ?_⟩,
    ⟨min_le_right _ _, ?_, ?_, ?_⟩⟩
  · exact hgood G' hG's fun i => CloseOn.add_sub hγs hγ' hG (closeOn_of_tenClose hten i)
  · change gam F' = G' + ∑ i ∈ Finset.Iio (j + 1), diskOp (d i) (b i) (lam i) (S - G')
    rw [Finset.sum_congr rfl hop, Nat.Iio_eq_range, Finset.sum_range_succ, ← Nat.Iio_eq_range, ← hT,
      hG', hmet]
    abel
  · exact fun p hp q hq => (min_le_left _ _).trans (hs' p hp q hq)
  · exact fun p => (hdist p).le.trans (min_le_left _ _)
  · exact fun p => (hdist p).le.trans (min_le_right _ _)
  · exact fun i hi z hz hz' m hm => (hsm ⟨i, Nat.lt_succ_iff.2 hi⟩ z hz hz' m hm).le

end Sequence

end SurfaceEmbedding.OpenLimit
