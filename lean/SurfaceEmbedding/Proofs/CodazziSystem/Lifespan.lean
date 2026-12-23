-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CodazziSystem.Bounds

@[expose] public section

/-!
# A uniform time of existence

The length of the time interval depends only on bounds for the coefficients, the data and their
derivatives in the direction `x₀`.
-/

namespace SurfaceEmbedding.CodazziSystem

open Set Topology Filter
open scoped ContDiff

section General

variable {n K : ℕ} {S : HyperbolicSystem n K}

theorem isSolution_mono {J J' : Set ℝ} {u : ℝ → E n → E K} (hu : S.IsSolution J u) (h : J' ⊆ J) :
    S.IsSolution J' u where
  smooth := hu.smooth.mono (prod_mono h subset_rfl)
  periodic t ht := hu.periodic t (h ht)
  equation t ht := hu.equation t (h ht)

/-- A function that agrees near each time with a solution is a solution. -/
theorem isSolution_of_locally {J : Set ℝ} {u : ℝ → E n → E K}
    (h : ∀ t ∈ J, ∃ J', IsOpen J' ∧ t ∈ J' ∧ ∃ v, S.IsSolution J' v ∧ ∀ s ∈ J', u s = v s) :
    S.IsSolution J u where
  smooth := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    obtain ⟨J', hJ', htJ, v, hv, huv⟩ := h t ht
    have hn : J' ×ˢ (univ : Set (E n)) ∈ 𝓝 (t, x) := (hJ'.prod isOpen_univ).mem_nhds ⟨htJ, mem_univ _⟩
    refine ((hv.smooth.contDiffAt hn).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hn] with q hq
    rw [huv q.1 hq.1]
  periodic t ht := by
    obtain ⟨J', -, htJ, v, hv, huv⟩ := h t ht
    rw [huv t htJ]
    exact hv.periodic t htJ
  equation t ht x := by
    obtain ⟨J', hJ', htJ, v, hv, huv⟩ := h t ht
    have h1 : (fun s => u s x) =ᶠ[𝓝 t] fun s => v s x := by
      filter_upwards [hJ'.mem_nhds htJ] with s hs
      rw [huv s hs]
    rw [h1.deriv_eq, huv t htJ]
    exact hv.equation t htJ x

/-- Solutions on all smaller intervals give a solution on the whole interval. -/
theorem exists_solution_of_forall_lt (hU : HyperbolicUniqueness) {f : E n → E K} {T : ℝ} (hT : 0 < T)
    (h : ∀ s < T, ∃ s' > s, 0 < s' ∧ ∃ u, S.IsSolution (Ioo (-s') s') u ∧ u 0 = f) :
    ∃ u, S.IsSolution (Ioo (-T) T) u ∧ u 0 = f := by
  choose! r hr hr0 v hv hv0 using h
  have hagree {s s' t : ℝ} (hs : s < T) (hs' : s' < T) (ht : |t| < r s) (ht' : |t| < r s') :
      v s t = v s' t := by
    have hm : 0 < min (r s) (r s') := lt_min (hr0 s hs) (hr0 s' hs')
    refine hU n K S (-min (r s) (r s')) (min (r s) (r s')) (v s) (v s') (by linarith) hm
      (isSolution_mono (hv s hs) (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)))
      (isSolution_mono (hv s' hs') (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)))
      ((hv0 s hs).trans (hv0 s' hs').symm) t (abs_lt.1 (lt_min ht ht'))
  refine ⟨fun t => v |t| t, isSolution_of_locally fun t ht => ?_, ?_⟩
  · have htT : |t| < T := abs_lt.2 ht
    refine ⟨Ioo (-min (r |t|) T) (min (r |t|) T), isOpen_Ioo, abs_lt.1 (lt_min (hr _ htT) htT), v |t|,
      isSolution_mono (hv _ htT) (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)),
      fun s hs => ?_⟩
    have hs' : |s| < min (r |t|) T := abs_lt.2 hs
    have hsT : |s| < T := hs'.trans_le (min_le_right _ _)
    exact hagree hsT htT (hr _ hsT) (hs'.trans_le (min_le_left _ _))
  · simp only [abs_zero]
    exact hv0 0 hT

end General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Solutions exist on a time interval that depends only on `p`, the bound `B` and `ε`. -/
theorem exists_solution [ProperSpace F] (hE : HyperbolicExistence) (hU : HyperbolicUniqueness)
    (hC : HyperbolicContinuation) {p : F × E 2 → E 2} (hp : ContDiff ℝ ∞ p) {B ε : ℝ} (hB : 0 < B)
    (hε : 0 < ε) : ∃ T₀ > 0, ∀ (C : Coef F) (f : E 2 → E 2), ContDiff ℝ ∞ f → UnitPeriodic f →
      (∀ t ∈ Icc (-1 : ℝ) 1, ∀ x, ‖C.c t x‖ ≤ B ∧
        ‖fderiv ℝ (fun q : ℝ × E 2 => C.c q.1 q.2) (t, x) (0, e 0)‖ ≤ B) →
      (∀ x, ‖f x‖ ≤ B ∧ ‖fderiv ℝ f x (e 0)‖ ≤ B) →
      ∃ u, (sys p hp C).IsSolution (Ioo (-T₀) T₀) u ∧ u 0 = f ∧
        ∀ t ∈ Ioo (-T₀) T₀, ∀ x i, |u t x i - f x i| ≤ ε := by
  obtain ⟨T₀, hT₀, -, hap⟩ := exists_apriori hp hB hε
  refine ⟨T₀, hT₀, fun C f hf hfp hCb hfb => ?_⟩
  set I : Set ℝ := {T | 0 < T ∧ T ≤ T₀ ∧ ∃ u, (sys p hp C).IsSolution (Ioo (-T) T) u ∧ u 0 = f} with hI
  have hne : I.Nonempty := by
    obtain ⟨T, hT, u, hu, hu0⟩ := hE 2 2 (sys p hp C) f hf hfp
    exact ⟨min T T₀, lt_min hT hT₀, min_le_right _ _, u,
      isSolution_mono hu (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)), hu0⟩
  have hbd : BddAbove I := ⟨T₀, fun T hT => hT.2.1⟩
  have hT1 : 0 < sSup I := by
    obtain ⟨T, hT⟩ := hne
    exact hT.1.trans_le (le_csSup hbd hT)
  have hT2 : sSup I ≤ T₀ := csSup_le hne fun T hT => hT.2.1
  obtain ⟨u, hu, hu0⟩ := exists_solution_of_forall_lt hU hT1 fun s hs => by
    obtain ⟨s', hs', hss'⟩ := exists_lt_of_lt_csSup hne hs
    exact ⟨s', hss', hs'.1, hs'.2.2⟩
  obtain ⟨h1, K, hK⟩ := hap C f hCb hfb _ hT1 hT2 u hu hu0
  have hTeq : sSup I = T₀ := by
    by_contra hneq
    have hlt : sSup I < T₀ := lt_of_le_of_ne hT2 hneq
    obtain ⟨a', ha', b', hb', v, hv, hvu⟩ := hC 2 2 (sys p hp C) _ _ K u (by linarith) hT1 hu hK
    have h2 : sSup I < min (min (-a') b') T₀ := lt_min (lt_min (by linarith) hb') hlt
    refine absurd (le_csSup hbd ⟨hT1.trans h2, min_le_right _ _, v, isSolution_mono hv ?_, ?_⟩)
      (not_le.2 h2)
    · have h3 : min (min (-a') b') T₀ ≤ -a' := (min_le_left _ _).trans (min_le_left _ _)
      exact Ioo_subset_Ioo (by linarith) ((min_le_left _ _).trans (min_le_right _ _))
    · rw [hvu 0 ⟨by linarith, hT1⟩, hu0]
  rw [hTeq] at hu h1
  exact ⟨u, hu, hu0, h1⟩

end SurfaceEmbedding.CodazziSystem
