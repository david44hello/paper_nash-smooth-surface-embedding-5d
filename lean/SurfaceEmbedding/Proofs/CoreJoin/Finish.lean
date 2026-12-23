-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CoreJoin.Sums
public import SurfaceEmbedding.Proofs.CoreJoin.Tolerance

@[expose] public section

/-!
# From a list with stable inequalities to the exact metric

Let the metric be `γ(F) + ∑ b_i² c_i dx_i²` with positive coefficients and positive Hessians. Let the
operators `T_i` of the list add up to the identity on all tensors that vanish on a closed set `L`. Lemma 2.5
prepares the map and does not change it near `L`. The change of the metric is added to the coefficients by the
operators `T_i`. If the change is small, all inequalities remain true, and Lemma 2.3 applies.
-/

namespace SurfaceEmbedding.CoreJoin

open Set Topology Manifold Filter Paper ClosedAssembly
open scoped Manifold ContDiff

universe u

/-- A finite list of disks with bump functions, linear forms and coefficients, for the metric `g` and the
map `F`. The boundary conditions hold on `O`, and the operators add up to the identity on tensors that vanish
on `L`. -/
structure ListData {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
    (g : Met M) (F n : M → E 4) (P L O : Set M) {κ : Type} [Fintype κ] [LinearOrder κ]
    (d : κ → CoordDisk M) (b : κ → M → ℝ) (lam : κ → E 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (c : κ → M → ℝ) : Prop where
  position : Position d
  disjoint : ∀ i, Disjoint P (d i).closedDisk
  smooth_b : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (b i)
  pos_b : ∀ i, ∀ p ∈ (d i).carrier, 0 < b i p
  zero_b : ∀ i, ∀ p ∉ (d i).carrier, b i p = 0
  smooth_lam : ∀ i, ∃ O : Set (E 2), IsOpen O ∧ (d i).coord '' (d i).closedDisk ⊆ O ∧
    ∀ j k, ContDiffOn ℝ ∞ (fun x => lam i x j k) O
  smooth_c : ∀ i, ∀ p ∈ (d i).closedDisk, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (c i) p
  pos_c : ∀ i, ∀ p ∈ (d i).closedDisk, 0 < c i p
  hess : ∀ i, ∀ p ∈ (d i).closedDisk,
    0 < (d i).hess (gam F + ∑ j with j < i, term (d j) (b j) (c j)) p
  metric : (fun p => g.inner p : Ten M) = gam F + ∑ i, term (d i) (b i) (c i)
  sum_eq : ∀ T : Ten M, (∀ p v w, T p v w = T p w v) → (∀ p ∈ L, T p = 0) →
    ∑ i, diskOp (d i) (b i) (lam i) T = T
  boundary : BoundaryOn F n d O
  pairing : ∀ i, ∀ p ∈ (d i).circle ∩ O, 0 < inner ℝ (secondForm F p ((d i).Y p) ((d i).Y p)) (n p)

namespace ListData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
  {g : Met M} {F n : M → E 4} {P L O : Set M} {κ : Type} [Fintype κ] [LinearOrder κ]
  {d : κ → CoordDisk M} {b : κ → M → ℝ} {lam : κ → E 2 → Matrix (Fin 2) (Fin 2) ℝ}
  {c : κ → M → ℝ}

/-- The strict inequalities remain true for metrics that are close on every disk. -/
lemma exists_tolerance (hD : ListData g F n P L O d b lam c) (hF : Imm F) (i : κ) :
    ∃ δ > 0, ∀ γ' : Ten M, IsSmoothSym γ' → CloseOn (d i) δ (gam F) γ' → ∀ p ∈ (d i).closedDisk,
      0 < c i p + ell (d i) (lam i) (gam F - γ') p ∧
      0 < (d i).hess (γ' + ∑ j with j < i,
        term (d j) (b j) (fun q => c j q + ell (d j) (lam j) (gam F - γ') q)) p := by
  have hact : ActsBy (fun H => ∑ j with j < i, diskOp (d j) (b j) (lam j) H) (d i).coord :=
    ActsBy.sum _ fun j => by
      obtain ⟨O, hO, hdO, hl⟩ := hD.smooth_lam j
      exact actsBy_diskOp (d j) (hD.smooth_b j) (hD.zero_b j) hO hdO hl (d i).coord_mem
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_hess_tolerance_add (d i) (isSmoothSym_gam hF.1)
    (CoreAssembly.isSmoothSym_sum (Finset.univ.filter (· < i)) fun j =>
      isSmoothSym_term (d j) (hD.smooth_b j) (hD.zero_b j) (hD.smooth_c j)) hact
    (Finset.sum_eq_zero fun j _ => diskOp_zero (d j) (lam j)) (hD.hess i)
  obtain ⟨O, hO, hdO, hl⟩ := hD.smooth_lam i
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_coef_tolerance (d i) (γ := gam F)
    (fun p hp => (hD.smooth_c i p hp).continuousAt.continuousWithinAt) (hD.pos_c i)
    fun j k => (hl j k).continuousOn.mono hdO
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun γ' hγ' hcl p hp =>
    ⟨h2 γ' (hcl.mono (min_le_right _ _)) p hp, ?_⟩⟩
  have h3 := h1 γ' hγ' (hcl.mono (min_le_left _ _)) p hp
  have h4 : ∑ j with j < i, term (d j) (b j) (fun q => c j q + ell (d j) (lam j) (gam F - γ') q) =
      ∑ j with j < i, term (d j) (b j) (c j) +
        ∑ j with j < i, diskOp (d j) (b j) (lam j) (gam F - γ') := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => term_add _ _ _ _
  rw [h4, ← ten_add_assoc]
  exact h3

omit [T2Space M] in
/-- The exact metric for the prepared map. -/
lemma metric_eq (hD : ListData g F n P L O d b lam c) {γ' : Ten M}
    (hs : ∀ p v w, (gam F - γ') p v w = (gam F - γ') p w v) (h0 : ∀ p ∈ L, (gam F - γ') p = 0) :
    γ' + ∑ i, term (d i) (b i) (fun q => c i q + ell (d i) (lam i) (gam F - γ') q) =
      (fun p => g.inner p : Ten M) := by
  have h1 : ∑ i, term (d i) (b i) (fun q => c i q + ell (d i) (lam i) (gam F - γ') q) =
      ∑ i, term (d i) (b i) (c i) + ∑ i, diskOp (d i) (b i) (lam i) (gam F - γ') := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => term_add _ _ _ _
  rw [h1, hD.sum_eq _ hs h0, hD.metric]
  exact ten_add_add_sub _ _ _

/-- The exact metric from a list with stable inequalities. -/
theorem finish (h23 : Lemma23.{u}) (h25 : Lemma25.{u}) [SecondCountableTopology M] [CompactSpace M]
    (hD : ListData g F n P L O d b lam c) {k : ℕ} {u : M → E k} (hu : Smooth u) (hF : LiftEmb u F)
    (hP : P.Finite) (hPL : P ⊆ L) (hL : IsClosed L) (hO : IsOpen O) (hLO : L ⊆ O)
    (hn : IsUnitNormalOn F n Pᶜ) (hnz : NonzeroOn F O) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : M → E 4, LiftEmb u f ∧ Iso g f ∧ (∀ p, dist (f p) (F p) < ε) ∧ LiftIsotopic u F f := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨F, hF, ⟨hF.1.1, fun p => isEmptyElim p⟩, fun p => isEmptyElim p,
      SmoothPath.refl hF.1.1 hF⟩
  choose δ hδ h1 using hD.exists_tolerance hF.1
  obtain ⟨β, hβ, hβ'⟩ := exists_joint_bound d hδ (half_pos hε)
  obtain ⟨F', n', hF', hnz', hn', hb', hmc, htc, ⟨O', hO', hLO', heq⟩, hiso⟩ := h25 M F n k u κ d P L O
    hu hF hP hPL hL hO hLO hn hD.position hD.disjoint hnz hD.boundary hD.pairing β
  have hγ' : IsSmoothSym (gam F') := isSmoothSym_gam hF'.1.1
  have hΔ : IsSmoothSym (gam F - gam F') := (isSmoothSym_gam hF.1.1).sub hγ'
  have hΔ0 : ∀ p ∈ L, (gam F - gam F') p = 0 := fun p hp => by
    have h2 : F' =ᶠ[𝓝 p] F := by
      filter_upwards [hO'.mem_nhds (hLO' hp)] with q hq using (heq q hq).1
    rw [Pi.sub_apply, CoreAssembly.gam_congr h2]
    exact congrFun (ten_sub_self (gam F)) p
  have hgood := fun i => h1 i (gam F') hγ' (hβ' _ _ htc i)
  have hsm : ∀ i, ∀ p ∈ (d i).closedDisk, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun q => c i q + ell (d i) (lam i) (gam F - gam F') q) p := fun i p hp => by
    obtain ⟨O₁, hO₁, hdO, hl⟩ := hD.smooth_lam i
    exact (hD.smooth_c i p hp).add (contMDiffAt_ell (d i) hO₁ hdO hl hΔ hp)
  have hsq := fun i => sq_bump_sqrt (d i) (hD.zero_b i) fun p hp => (hgood i p hp).1
  obtain ⟨f, hf, hfi, hfd, hfL⟩ := lemma23_fintype h23 g (n := n') hu hF' hnz' hP hD.disjoint hn'
    hD.position hb' (a := fun i p => b i p * √(c i p + ell (d i) (lam i) (gam F - gam F') p))
    (fun i => ⟨contMDiff_bump_sqrt (d i) (hD.smooth_b i) (hD.zero_b i) (hsm i)
        fun p hp => (hgood i p hp).1,
      fun p hp => mul_pos (hD.pos_b i p hp)
        (Real.sqrt_pos.2 (hgood i p ((d i).carrier_subset hp)).1),
      fun p hp => by rw [hD.zero_b i p hp, zero_mul]⟩)
    (by simp only [hsq, hD.metric_eq hΔ.1 hΔ0])
    (fun i p hp => by
      simp only [hsq]
      exact (hgood i p hp).2) (half_pos hε)
  refine ⟨f, hf, hfi, fun p => ?_, (hiso inferInstance).trans hfL⟩
  linarith [dist_triangle (f p) (F' p) (F p), hfd p, hβ F F' hmc p]

end ListData

end SurfaceEmbedding.CoreJoin
