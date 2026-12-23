-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.PreparedList
public import SurfaceEmbedding.Proofs.TensorBasics
public import SurfaceEmbedding.Proofs.ClosedAssembly.Tolerance

@[expose] public section

/-!
# Proposition 2.1 for closed surfaces

Lemma 2.4 gives a list of disks for the metric `γ(F)` and the residual tensor `g - γ(F)`. Lemma 2.5 prepares
the immersion on all circles. The change is so small in `C¹` that the strict inequalities of Lemma 2.4
remain true for the new immersion with the same operators. Lemma 2.3 then adds the residual tensor.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

namespace ClosedAssembly

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

lemma boundaryOn_empty {ι : Type*} [LinearOrder ι] (F n : M → E 4) (d : ι → CoordDisk M) :
    BoundaryOn F n d ∅ where
  ne_zero _ _ hp := hp.2.elim
  ne_neg _ _ hp := hp.2.elim
  pos _ _ _ _ hp := hp.2.elim
  cross _ _ _ _ hp := hp.2.elim

/-- The strict inequalities of Lemma 2.4 for a metric `γ'` and the residual tensor `S - γ'`. -/
structure Good {N : ℕ} (d : Fin N → CoordDisk M) (b : Fin N → M → ℝ)
    (lam : Fin N → E 2 → Matrix (Fin 2) (Fin 2) ℝ) (S γ' : Ten M) : Prop where
  ell_pos : ∀ i, ∀ p ∈ (d i).closedDisk, 0 < ell (d i) (lam i) (S - γ') p
  hess_pos : ∀ i, ∀ p ∈ (d i).closedDisk,
    0 < (d i).hess (γ' + ∑ j ∈ Finset.Iio i, diskOp (d j) (b j) (lam j) (S - γ')) p

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

/-- A fine bound for the preparation of the immersion. -/
lemma exists_preparation_bound [Nonempty M] {N : ℕ} {d : Fin N → CoordDisk M} {b : Fin N → M → ℝ}
    {lam : Fin N → E 2 → Matrix (Fin 2) (Fin 2) ℝ} {S : Ten M} (hS : IsSmoothSym S) {F : M → E 4}
    (hF : Imm F) (hD : IsDecomposition (gam F) (S - gam F) (S - gam F) d b lam) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ β : FineBound M, ∀ F' : M → E 4, Smooth F' → β.MapClose F F' → β.TenClose (gam F) (gam F') →
      (∀ p, dist (F' p) (F p) < ε) ∧ Good d b lam S (gam F') := by
  have hγ : IsSmoothSym (gam F) := isSmoothSym_gam hF.1
  choose O hO hdO hlam using hD.smooth_lam
  have hact : ∀ i, ActsBy (fun H => ∑ j ∈ Finset.Iio i, diskOp (d j) (b j) (lam j) H) (d i).coord :=
    fun i => ActsBy.sum _ fun j => actsBy_diskOp (d j) (hD.smooth_b j) (hD.zero_b j) (hO j) (hdO j)
      (hlam j) (d i).coord_mem
  choose δ₁ hδ₁ h₁ using fun i => exists_hess_tolerance (d i) hS hγ (hact i) (hD.hess_pos i)
  choose δ₂ hδ₂ h₂ using fun i => exists_ell_tolerance (d i) hS hγ
    (fun j k => (hlam i j k).continuousOn.mono (hdO i)) (hD.ell_pos i)
  obtain ⟨β, hβ⟩ := exists_fineBound (fun i => (d i).coord) (fun i => (d i).coord_mem)
    (fun i => (d i).coord '' (d i).closedDisk) (fun i => isCompact_coord_image (d i))
    (fun i => coord_image_subset (d i)) (fun i => min ε (min (δ₁ i) (δ₂ i)))
    fun i => lt_min hε (lt_min (hδ₁ i) (hδ₂ i))
  refine ⟨β, fun F' hF' hm ht => ⟨fun p => ?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := exists_mem_carrier hD hγ hF.isPos_gam p
    have hi' := (d i).carrier_subset hi
    obtain ⟨h3, h4, h5⟩ := hβ i
    have h6 := hm i ((d i).coord p) (by rw [h4]; exact mem_image_of_mem _ hi')
    rw [h3, h5, (d i).coord.left_inv ((d i).image_subset hi')] at h6
    rw [dist_eq_norm]
    exact h6.1.trans_le (min_le_left _ _)
  · have hcl : ∀ i, CloseOn (d i) (min ε (min (δ₁ i) (δ₂ i))) (gam F) (gam F') := fun i x hx j k => by
      obtain ⟨h3, h4, h5⟩ := hβ i
      have h6 := ht i x (by rw [h4]; exact hx) j k
      rwa [h3, h5] at h6
    exact ⟨fun i => h₂ i _ ((hcl i).mono ((min_le_right _ _).trans (min_le_right _ _))),
      fun i => h₁ i _ (isSmoothSym_gam hF')
        ((hcl i).mono ((min_le_right _ _).trans (min_le_left _ _)))⟩

end ClosedAssembly

open ClosedAssembly

/-- Proposition 2.1 for closed surfaces, from Lemmas 2.3, 2.4 and 2.5. -/
theorem proposition21_closed (h23 : Lemma23.{u}) (h24 : Lemma24.{u}) (h25 : Lemma25.{u})
    (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] (g : Met M) (F n : M → E 4) (k : ℕ) (w : M → E k)
    (hw : Smooth w) (hF : LiftEmb w F) (hs : Short g F) (hn : IsUnitNormalOn F n univ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ f : M → E 4, LiftEmb w f ∧ Iso g f ∧ (∀ p, dist (f p) (F p) < ε) ∧ LiftIsotopic w F f := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨F, hF, ⟨hF.1.1, fun p => isEmptyElim p⟩, fun p => isEmptyElim p,
      SmoothPath.refl hF.1.1 hF⟩
  let S : Ten M := fun p => g.inner p
  have hS : IsSmoothSym S := isSmoothSym_met g
  have hγ : IsSmoothSym (gam F) := isSmoothSym_gam hF.1.1
  obtain ⟨N, d, b, lam, hD, -⟩ := (h24 M (gam F) (S - gam F) {univ} hγ hF.1.isPos_gam (hS.sub hγ)
    (short_iff.1 hs).2 (by simp) (by simp)).1 inferInstance (fun _ => 1) contMDiff_const
    fun _ => zero_le_one
  have h1 : (fun p => (1 : ℝ) • (S - gam F) p : Ten M) = S - gam F := funext fun p => one_smul _ _
  rw [h1] at hD
  obtain ⟨β, hβ⟩ := exists_preparation_bound hS hF.1 hD (half_pos hε)
  obtain ⟨F', n', hF', hnz, hn', hb', hmc, htc, -, hiso⟩ := h25 M F n k w (Fin N) d ∅ ∅ ∅ hw hF
    finite_empty (empty_subset _) isClosed_empty isOpen_empty (empty_subset _)
    (by rwa [compl_empty]) hD.position (fun i => empty_disjoint _)
    (fun p hp => hp.elim) (boundaryOn_empty F n d) (fun i p hp => hp.2.elim) β
  obtain ⟨hd, hG⟩ := hβ F' hF'.1.1 hmc htc
  have hγ' : IsSmoothSym (gam F') := isSmoothSym_gam hF'.1.1
  have hsq : ∀ i, ((d i).sq fun p => (b i p * √(ell (d i) (lam i) (S - gam F') p)) ^ 2) =
      diskOp (d i) (b i) (lam i) (S - gam F') := fun i =>
    sq_amplitude (d i) (hD.zero_b i) (hG.ell_pos i)
  have ha : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
        (fun p => b i p * √(ell (d i) (lam i) (S - gam F') p)) ∧
      (∀ p ∈ (d i).carrier, 0 < b i p * √(ell (d i) (lam i) (S - gam F') p)) ∧
      ∀ p ∉ (d i).carrier, b i p * √(ell (d i) (lam i) (S - gam F') p) = 0 := by
    refine fun i => ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨O, hO, hdO, hlam⟩ := hD.smooth_lam i
      exact contMDiff_amplitude (d i) (hD.smooth_b i) (hD.zero_b i) hO hdO hlam (hS.sub hγ')
        (hG.ell_pos i)
    · exact mul_pos (hD.pos_b i p hp) (Real.sqrt_pos.2 (hG.ell_pos i p ((d i).carrier_subset hp)))
    · rw [hD.zero_b i p hp, zero_mul]
  have hmet : gam F' + ∑ i, diskOp (d i) (b i) (lam i) (S - gam F') = S := by
    funext p
    have h2 := hD.sum_eq (S - gam F') (hS.sub hγ').1 p
    rw [finsum_eq_sum_of_fintype] at h2
    rw [Pi.add_apply, Finset.sum_apply, ← h2]
    exact add_sub_cancel (gam F' p) (S p)
  obtain ⟨f, hf, hfi, hfd, hfL⟩ := h23 M g F' n' N d ∅
    (fun i p => b i p * √(ell (d i) (lam i) (S - gam F') p)) k w hw hF' hnz finite_empty
    (fun i => empty_disjoint _) hn' hD.position hb' ha
    (fun p v w => by simp only [hsq, hmet, S])
    (fun i p hp => by
      simp only [hsq, Finset.filter_gt_eq_Iio]
      exact hG.hess_pos i p hp) (ε / 2) (half_pos hε)
  refine ⟨f, hf, hfi, fun p => ?_, (hiso inferInstance).trans hfL⟩
  have h2 := dist_triangle (f p) (F' p) (F p)
  have h3 := hfd p
  have h4 := hd p
  linarith

end SurfaceEmbedding
