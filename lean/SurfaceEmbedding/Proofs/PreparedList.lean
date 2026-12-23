-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Decomposition
public import SurfaceEmbedding.Proofs.Isotopy

@[expose] public section

/-!
# Lemma 2.3, a finite prepared list
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

namespace PreparedList

section Lists

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The position conditions pass to a subfamily in the induced order. -/
theorem position_comp {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {d : ι → CoordDisk M}
    (h : Position d) {φ : κ → ι} (hφ : StrictMono φ) : Position fun i => d (φ i) where
  locallyFinite := h.locallyFinite.comp_injective hφ.injective
  transverse i j hij := h.transverse (φ i) (φ j) (hφ.injective.ne hij)
  no_triple i j k hij hjk := h.no_triple (φ i) (φ j) (φ k) (hφ hij) (hφ hjk)
  critical i j hij := h.critical (φ i) (φ j) (hφ hij)
  crossing i j k hij hik hjk :=
    h.crossing (φ i) (φ j) (φ k) (hφ hij) (hφ hik) (hφ.injective.ne hjk)
  tangency i := h.tangency (φ i)

/-- The sum over a list splits off the first term. -/
theorem add_sum_succ {A : Type*} [AddCommMonoid A] {N : ℕ} (x : A) (T : Fin (N + 1) → A) :
    x + ∑ i, T i = x + T 0 + ∑ i : Fin N, T i.succ := by
  rw [Fin.sum_univ_succ, add_assoc]

/-- The partial sum below a successor splits off the first term. -/
theorem add_sum_lt_succ {A : Type*} [AddCommMonoid A] {N : ℕ} (x : A) (T : Fin (N + 1) → A)
    (i : Fin N) :
    x + ∑ j with j < i.succ, T j = x + T 0 + ∑ j : Fin N with j < i, T j.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter, add_assoc]
  simp only [Fin.succ_pos, ite_true, Fin.succ_lt_succ_iff]

/-- The partial sum below the first index is empty. -/
theorem add_sum_lt_zero {A : Type*} [AddCommMonoid A] {N : ℕ} (x : A) (T : Fin (N + 1) → A) :
    x + ∑ j with j < 0, T j = x := by
  rw [Finset.filter_false_of_mem fun j _ => (Fin.zero_le j).not_gt, Finset.sum_empty, add_zero]

/-- The sum over the empty list is zero. -/
theorem add_sum_zero {A : Type*} [AddCommMonoid A] (x : A) (T : Fin 0 → A) :
    x + ∑ i, T i = x := by
  rw [Fin.sum_univ_zero, add_zero]

/-- The straight interpolation is a lifted isotopy when all its maps have embedded lifts. -/
theorem liftIsotopic_of_segment {k : ℕ} {u : M → E k} {F f : M → E 4} (hF : Smooth F)
    (hf : Smooth f)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, LiftEmb u fun p => F p + s • (f p - F p)) : LiftIsotopic u F f := by
  refine ⟨fun s p => F p + s • (f p - F p), ?_, ?_, ?_, h⟩
  · have hF' : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 4) ∞ (fun z : ℝ × M => F z.2) :=
      hF.comp contMDiff_snd
    have hf' : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 4) ∞ (fun z : ℝ × M => f z.2) :=
      hf.comp contMDiff_snd
    exact hF'.add (contMDiff_fst.smul (hf'.sub hF'))
  · funext p
    simp
  · funext p
    simp

end Lists

/-- The induction for Lemma 2.3, on a fixed surface with a fixed metric and a fixed map `u`. -/
theorem prepared_induction (h22 : Lemma22At.{u} 2) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] (g : Met M) (P : Set M) (k : ℕ) (u : M → E k) (hu : Smooth u)
    (hP : P.Finite) (N : ℕ) :
    ∀ (F n : M → E 4) (d : Fin N → CoordDisk M) (a : Fin N → M → ℝ),
      LiftEmb u F → NonzeroOn F univ → (∀ i, Disjoint P (d i).closedDisk) →
      IsUnitNormalOn F n Pᶜ → Position d → BoundaryOn F n d univ →
      (∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (a i) ∧ (∀ p ∈ (d i).carrier, 0 < a i p) ∧
        ∀ p ∉ (d i).carrier, a i p = 0) →
      (∀ p v w, g.inner p v w = (gam F + ∑ i, (d i).sq fun p => a i p ^ 2) p v w) →
      (∀ i, ∀ p ∈ (d i).closedDisk,
        0 < (d i).hess (gam F + ∑ j with j < i, (d j).sq fun p => a j p ^ 2) p) →
      ∀ ε > 0, ∃ f : M → E 4,
        LiftEmb u f ∧ Iso g f ∧ (∀ p, dist (f p) (F p) < ε) ∧ LiftIsotopic u F f := by
  induction N with
  | zero =>
    intro F n d a hF _ _ _ _ _ _ hg _ ε hε
    refine ⟨F, hF, ⟨hF.1.1, fun p v w => ?_⟩, fun p => by simpa using hε,
      liftIsotopic_iff.mpr (SmoothPath.refl hF.1.1 hF)⟩
    have h : gam F + ∑ i, (d i).sq (fun p => a i p ^ 2) = gam F := add_sum_zero _ _
    rw [hg p v w, h]
    rfl
  | succ N ih =>
    intro F n d a hF hnz hdisj hn hpos hbd ha hg hhess ε hε
    have h0 : ∀ p ∈ (d 0).closedDisk, 0 < (d 0).hess (gam F) p := fun p hp => by
      have h : gam F + ∑ j with j < 0, (d j).sq (fun p => a j p ^ 2) = gam F :=
        add_sum_lt_zero _ _
      exact h ▸ hhess 0 p hp
    have hdata : PrimitiveData F n d P (a 0) :=
      ⟨hF.1, hnz, hP, hdisj, hn, hpos, hbd, h0, (ha 0).1, (ha 0).2.1, (ha 0).2.2⟩
    obtain ⟨f, ν, hf, hunif, -, hlift⟩ :=
      h22 M F n N d P (a 0) univ hdata isOpen_univ (subset_univ _)
    obtain ⟨z, ⟨him, hgam, hnz', hn', hbd', -⟩, hclose, hseg⟩ :=
      (hf.and ((Metric.tendstoUniformly_iff.mp hunif (ε / 2) (half_pos hε)).and
        (hlift k u hu hF))).exists
    have hemb : LiftEmb u (f z) := by
      have h := hseg 1 ⟨zero_le_one, le_rfl⟩
      simpa using h
    have hsum : gam F + ∑ i, (d i).sq (fun p => a i p ^ 2) =
        gam (f z) + ∑ i : Fin N, (d i.succ).sq fun p => a i.succ p ^ 2 := by
      rw [hgam]
      exact add_sum_succ _ _
    have hpart : ∀ i : Fin N, gam F + ∑ j with j < i.succ, (d j).sq (fun p => a j p ^ 2) =
        gam (f z) + ∑ j : Fin N with j < i, (d j.succ).sq fun p => a j.succ p ^ 2 := fun i => by
      rw [hgam]
      exact add_sum_lt_succ _ _ i
    obtain ⟨f', h1, h2, h3, h4⟩ := ih (f z) (ν z) (fun i => d i.succ) (fun i => a i.succ) hemb hnz'
      (fun i => hdisj i.succ) hn' (position_comp hpos (Fin.strictMono_succ)) hbd'
      (fun i => ha i.succ)
      (fun p v w => by rw [hg p v w, hsum])
      (fun i p hp => hpart i ▸ hhess i.succ p hp)
      (ε / 2) (half_pos hε)
    refine ⟨f', h1, h2, fun p => ?_, (liftIsotopic_of_segment hF.1.1 him.1 hseg).trans h4⟩
    have h5 := hclose p
    rw [dist_comm] at h5
    linarith [dist_triangle (f' p) (f z p) (F p), h3 p]

end PreparedList

/-- Lemma 2.3 from Lemma 2.2, by induction on the length of the list. -/
theorem lemma23 (h22 : Lemma22At.{u} 2) : Lemma23.{u} := by
  intro M _ _ _ _ _ _ g F n N d P a k u hu hF hnz hP hdisj hn hpos hbd ha hg hhess ε hε
  exact PreparedList.prepared_induction h22 M g P k u hu hP N F n d a hF hnz hdisj hn hpos hbd ha hg
    hhess ε hε

end SurfaceEmbedding
