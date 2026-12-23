-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CrossingControl.Frames

@[expose] public section

/-!
# A normal with prescribed positive products

For one immersion a smooth normal is chosen that has positive products with given vectors. At each point
the admissible vectors form a convex set, so local choices are glued by a partition of unity. On the disk
the reference direction is the pure vector `A₀` of the first disk, and outside a collar the normal is the
given one. If a vector has a positive product with `|A| A₀ + |A₀| A`, it is not opposite to `A`.
-/

namespace SurfaceEmbedding.CrossingControl

open Set Topology Manifold Filter
open scoped Manifold ContDiff

section Vectors

/-- A positive multiple of the sum of the directions of `A` and `B`. -/
noncomputable def mid (A B : E 4) : E 4 := ‖B‖ • A + ‖A‖ • B

theorem inner_mid_pos {A B : E 4} (hA : A ≠ 0) (h : ¬ ∃ s : ℝ, 0 ≤ s ∧ B = -(s • A)) :
    0 < inner ℝ A (mid A B) := by
  have hB : B ≠ 0 := fun h0 => h ⟨0, le_rfl, by simp [h0]⟩
  have hA' : 0 < ‖A‖ := norm_pos_iff.2 hA
  have h1 : 0 < ‖A‖ * ‖B‖ + inner ℝ A B := by
    rcases (neg_le_of_abs_le (abs_real_inner_le_norm A B)).lt_or_eq with h2 | h2
    · linarith
    · exfalso
      have h3 : inner ℝ A (-B) = ‖A‖ * ‖-B‖ := by rw [inner_neg_right, norm_neg, ← h2, neg_neg]
      have h4 := inner_eq_norm_mul_iff_real.1 h3
      refine h ⟨‖B‖ / ‖A‖, by positivity, ?_⟩
      rw [norm_neg] at h4
      have h5 : A ≠ 0 := hA
      calc B = -(‖A‖⁻¹ • (‖A‖ • -B)) := by
            rw [smul_smul, inv_mul_cancel₀ hA'.ne', one_smul, neg_neg]
        _ = -((‖B‖ / ‖A‖) • A) := by rw [← h4, smul_smul, div_eq_inv_mul]
  have h6 : inner ℝ A (mid A B) = ‖A‖ * (‖A‖ * ‖B‖ + inner ℝ A B) := by
    rw [mid, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  rw [h6]
  exact mul_pos hA' h1

/-- A vector with a positive product with the middle direction is not opposite to `B`. -/
theorem not_opposite_of_mid {A B v : E 4} (h : 0 < inner ℝ v (mid A B)) :
    ¬ ∃ s : ℝ, 0 ≤ s ∧ B = -(s • (‖v‖⁻¹ • v)) := by
  rintro ⟨s, hs, hB⟩
  have hv : 0 < ‖v‖ := norm_pos_iff.2 fun h0 => by simp [h0] at h
  have h1 : ‖B‖ = s := by
    rw [hB, norm_neg, norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv.ne', mul_one,
      Real.norm_of_nonneg hs]
  have h2 : inner ℝ v B = -(s * ‖v‖) := by
    rw [hB, inner_neg_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [mid, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2] at h
  have h3 := real_inner_le_norm v A
  nlinarith

theorem not_opposite_of_pos {B v : E 4} (h : 0 < inner ℝ v B) :
    ¬ ∃ s : ℝ, 0 ≤ s ∧ B = -(s • (‖v‖⁻¹ • v)) := by
  rintro ⟨s, hs, hB⟩
  have hv : 0 < ‖v‖ := norm_pos_iff.2 fun h0 => by simp [h0] at h
  rw [hB, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h
  have : 0 ≤ s * (‖v‖⁻¹ * ‖v‖ ^ 2) := by positivity
  linarith

theorem inner_combination_pos {v w x : E 4} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (hv : 0 < inner ℝ v x) (hw : 0 < inner ℝ w x) : 0 < inner ℝ (s • v + t • w) x := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases hs.lt_or_eq with h | h
  · have := mul_pos h hv
    have := mul_nonneg ht hw.le
    linarith
  · have h1 : t = 1 := by linarith
    rw [← h, h1]
    simpa using hw

theorem mid_continuousAt {M : Type*} [TopologicalSpace M] {A B : M → E 4} {p : M}
    (hA : ContinuousAt A p) (hB : ContinuousAt B p) : ContinuousAt (fun q => mid (A q) (B q)) p :=
  (hB.norm.smul hA).add (hA.norm.smul hB)

end Vectors

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {N : ℕ}

/-- The pointwise conditions for one immersion `g` with the pure vectors `A₀` and `A i`, the given normal
`ν₀` off the disk `D` and the collar `closure U'` of `D`. -/
structure SelectionData (g : M → E 4) (D U' U'' P : Set M) (C : Fin N → Set M) (A₀ ν₀ : M → E 4)
    (A : Fin N → M → E 4) : Prop where
  imm : Imm g
  isOpen_D : IsOpen D
  isOpen_U' : IsOpen U'
  isOpen_U'' : IsOpen U''
  isClosed_P : IsClosed P
  closure_D : closure D ⊆ U'
  closure_U' : closure U' ⊆ U''
  closure_U'' : ∀ p ∈ closure U'', p ∉ P
  isClosed_C : ∀ i, IsClosed (C i)
  cont_A₀ : ∀ p ∈ closure U', ContinuousAt A₀ p
  normal_A₀ : ∀ p ∈ closure U', A₀ p ∈ normalSpace g p
  cont_A : ∀ i, ∀ p ∈ C i, ContinuousAt (A i) p
  normal_A : ∀ i p, A i p ∈ normalSpace g p
  smooth_ν₀ : ∀ p ∉ D, p ∉ P → ContMDiffAt (𝓡 2) (𝓡 4) ∞ ν₀ p
  normal_ν₀ : ∀ p ∉ D, p ∉ P → ν₀ p ∈ normalSpace g p ∧ ‖ν₀ p‖ = 1
  ne_D : ∀ p ∈ D, A₀ p ≠ 0
  opp_D : ∀ p ∈ D, ∀ i, p ∈ C i → ¬ ∃ s : ℝ, 0 ≤ s ∧ A i p = -(s • A₀ p)
  test_D : ∀ p ∈ D, (∃ i j, i ≠ j ∧ p ∈ C i ∩ C j) →
    ∃ u : E 4, 0 < inner ℝ u (A₀ p) ∧ ∀ i, p ∈ C i → 0 < inner ℝ u (A i p)
  no_crossing : ∀ p ∈ closure D \ D, ∀ i j, i ≠ j → p ∉ C i ∩ C j
  ne_Z : ∀ p ∈ closure U' \ D, A₀ p ≠ 0
  opp_Z : ∀ p ∈ closure U' \ D, ¬ ∃ s : ℝ, 0 ≤ s ∧ A₀ p = -(s • ν₀ p)
  pos_Z : ∀ p ∈ closure U' \ D, ∀ i, p ∈ C i → 0 < inner ℝ (A₀ p) (A i p) ∧ 0 < inner ℝ (A i p) (ν₀ p)

variable {g : M → E 4} {D U' U'' P : Set M} {C : Fin N → Set M} {A₀ ν₀ : M → E 4}
  {A : Fin N → M → E 4}

/-- The conditions on a vector at a point of the disk. -/
def DiskTest (C : Fin N → Set M) (A₀ : M → E 4) (A : Fin N → M → E 4) (p : M) (v : E 4) : Prop :=
  0 < inner ℝ v (A₀ p) ∧ (∀ i, p ∈ C i → 0 < inner ℝ v (mid (A₀ p) (A i p))) ∧
    ∀ i j, i ≠ j → p ∈ C i ∩ C j → 0 < inner ℝ v (A i p)

/-- The conditions on a vector at a point of the collar. -/
def CollarTest (C : Fin N → Set M) (A₀ ν₀ : M → E 4) (A : Fin N → M → E 4) (p : M) (v : E 4) : Prop :=
  0 < inner ℝ v (mid (A₀ p) (ν₀ p)) ∧ ∀ i, p ∈ C i → 0 < inner ℝ v (A i p)

/-- The admissible normal vectors at a point. -/
def admissible (g : M → E 4) (D U' U'' : Set M) (C : Fin N → Set M) (A₀ ν₀ : M → E 4)
    (A : Fin N → M → E 4) (p : M) : Set (E 4) :=
  {v | v ∈ normalSpace g p ∧ (p ∈ D → DiskTest C A₀ A p v) ∧
    (p ∈ closure U' \ D → CollarTest C A₀ ν₀ A p v) ∧ (p ∈ U'' \ closure U' → v = ν₀ p)}

theorem convex_admissible (p : M) : Convex ℝ (admissible g D U' U'' C A₀ ν₀ A p) := by
  intro v hv w hw s t hs ht hst
  refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ hv.1) (Submodule.smul_mem _ _ hw.1),
    fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := hv.2.1 h
    have h2 := hw.2.1 h
    exact ⟨inner_combination_pos hs ht hst h1.1 h2.1,
      fun i hi => inner_combination_pos hs ht hst (h1.2.1 i hi) (h2.2.1 i hi),
      fun i j hij hi => inner_combination_pos hs ht hst (h1.2.2 i j hij hi) (h2.2.2 i j hij hi)⟩
  · have h1 := hv.2.2.1 h
    have h2 := hw.2.2.1 h
    exact ⟨inner_combination_pos hs ht hst h1.1 h2.1,
      fun i hi => inner_combination_pos hs ht hst (h1.2 i hi) (h2.2 i hi)⟩
  · rw [hv.2.2.2 h, hw.2.2.2 h, ← add_smul, hst, one_smul]

omit [ChartedSpace (E 2) M] in
/-- An implication with a closed condition and a strict inequality of continuous functions holds near a
point where it holds. -/
theorem eventually_test {S : Set M} (hS : IsClosed S) {p : M} {v B : M → E 4} (hv : ContinuousAt v p)
    (hB : p ∈ S → ContinuousAt B p) (h : p ∈ S → 0 < inner ℝ (v p) (B p)) :
    ∀ᶠ q in 𝓝 p, q ∈ S → 0 < inner ℝ (v q) (B q) := by
  by_cases hp : p ∈ S
  · filter_upwards [(ContinuousAt.inner hv (hB hp)).eventually_const_lt (h hp)] with q hq _ using hq
  · filter_upwards [hS.isOpen_compl.mem_nhds hp] with q hq h1 using absurd h1 hq

omit [ChartedSpace (E 2) M] in
/-- The conditions of the disk are open. -/
theorem eventually_diskTest (hC : ∀ i, IsClosed (C i)) {p : M} {v : M → E 4} (hv : ContinuousAt v p)
    (h0 : ContinuousAt A₀ p) (hA : ∀ i, p ∈ C i → ContinuousAt (A i) p)
    (h : DiskTest C A₀ A p (v p)) : ∀ᶠ q in 𝓝 p, DiskTest C A₀ A q (v q) := by
  refine ((ContinuousAt.inner hv h0).eventually_const_lt h.1).and ((eventually_all.2 fun i => ?_).and
    (eventually_all.2 fun i => eventually_all.2 fun j => ?_))
  · exact eventually_test (hC i) hv (fun hi => mid_continuousAt h0 (hA i hi)) (h.2.1 i)
  · by_cases hij : i = j
    · exact Eventually.of_forall fun q h => absurd hij h
    · exact (eventually_test ((hC i).inter (hC j)) hv (fun hi => hA i hi.1) (h.2.2 i j hij)).mono
        fun q hq _ => hq

omit [ChartedSpace (E 2) M] in
theorem eventually_collarTest (hC : ∀ i, IsClosed (C i)) {p : M} {v : M → E 4}
    (hv : ContinuousAt v p) (h0 : ContinuousAt A₀ p) (hν : ContinuousAt ν₀ p)
    (hA : ∀ i, p ∈ C i → ContinuousAt (A i) p) (h : CollarTest C A₀ ν₀ A p (v p)) :
    ∀ᶠ q in 𝓝 p, CollarTest C A₀ ν₀ A q (v q) :=
  ((ContinuousAt.inner hv (mid_continuousAt h0 hν)).eventually_const_lt h.1).and
    (eventually_all.2 fun i => eventually_test (hC i) hv (hA i) (h.2 i))

variable [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
/-- At a point of the disk some normal vector satisfies the conditions. -/
theorem SelectionData.exists_diskTest (h : SelectionData g D U' U'' P C A₀ ν₀ A) {p : M} (hp : p ∈ D) :
    ∃ v ∈ normalSpace g p, DiskTest C A₀ A p v := by
  have hcl : p ∈ closure U' := subset_closure (h.closure_D (subset_closure hp))
  have h0 := h.ne_D p hp
  by_cases hcr : ∃ i j, i ≠ j ∧ p ∈ C i ∩ C j
  · obtain ⟨u, hu0, hu⟩ := h.test_D p hp hcr
    have hin : ∀ w ∈ normalSpace g p,
        inner ℝ ((normalSpace g p).starProjection u) w = inner ℝ u w := fun w hw => by
      have h1 : inner ℝ (u - (normalSpace g p).starProjection u) w = 0 :=
        Submodule.inner_left_of_mem_orthogonal hw (Submodule.sub_starProjection_mem_orthogonal _)
      rw [inner_sub_left] at h1
      linarith
    refine ⟨_, Submodule.starProjection_apply_mem _ u, ?_, fun i hi => ?_, fun i j _ hi => ?_⟩
    · rwa [hin _ (h.normal_A₀ p hcl)]
    · rw [mid, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hin _ (h.normal_A₀ p hcl), hin _ (h.normal_A i p)]
      have h2 := mul_pos (norm_pos_iff.2 h0) (hu i hi)
      have h3 := mul_nonneg (norm_nonneg (A i p)) hu0.le
      linarith
    · rw [hin _ (h.normal_A i p)]
      exact hu i hi.1
  · refine ⟨A₀ p, h.normal_A₀ p hcl, real_inner_self_pos.2 h0,
      fun i hi => inner_mid_pos h0 (h.opp_D p hp i hi), fun i j hij hi => absurd ⟨i, j, hij, hi⟩ hcr⟩

/-- Near each point there is a smooth choice of admissible vectors. -/
theorem SelectionData.exists_local (h : SelectionData g D U' U'' P C A₀ ν₀ A) (p : M) :
    ∃ O ∈ 𝓝 p, ∃ s : M → E 4, ContMDiffOn (𝓡 2) 𝓘(ℝ, E 4) ∞ s O ∧
      ∀ q ∈ O, s q ∈ admissible g D U' U'' C A₀ ν₀ A q := by
  have hproj : ∀ v : E 4, ContMDiff (𝓡 2) (𝓡 4) ∞ fun q => (normalSpace g q).starProjection v :=
    fun v q => contMDiffAt_normalProj h.imm contMDiffAt_const
  have hU'n : ∀ q ∈ U', q ∉ U'' \ closure U' := fun q hq hq' => hq'.2 (subset_closure hq)
  by_cases hpD : p ∈ D
  · obtain ⟨v, hv, hT⟩ := h.exists_diskTest hpD
    have hcl := subset_closure (h.closure_D (subset_closure hpD))
    have hself : (normalSpace g p).starProjection v = v := Submodule.starProjection_eq_self_iff.2 hv
    have h1 := eventually_diskTest h.isClosed_C (hproj v).continuous.continuousAt (h.cont_A₀ p hcl)
      (fun i hi => h.cont_A i p hi) (by rwa [hself])
    refine ⟨_, inter_mem h1 (h.isOpen_D.mem_nhds hpD), _, (hproj v).contMDiffOn, ?_⟩
    rintro q ⟨hq, hqD⟩
    exact ⟨Submodule.starProjection_apply_mem _ _, fun _ => hq, fun h2 => absurd hqD h2.2,
      fun h2 => absurd h2 (hU'n q (h.closure_D (subset_closure hqD)))⟩
  by_cases hpcD : p ∈ closure D
  · have hpU' := h.closure_D hpcD
    have hcl := subset_closure hpU'
    have hZ : p ∈ closure U' \ D := ⟨hcl, hpD⟩
    have hpP : p ∉ P := h.closure_U'' p (subset_closure (h.closure_U' hcl))
    have h0 := h.ne_Z p hZ
    have hself : (normalSpace g p).starProjection (A₀ p) = A₀ p :=
      Submodule.starProjection_eq_self_iff.2 (h.normal_A₀ p hcl)
    have hν := h.normal_ν₀ p hpD hpP
    have h1 : DiskTest C A₀ A p (A₀ p) := by
      refine ⟨real_inner_self_pos.2 h0, fun i hi => ?_, fun i j hij hi =>
        absurd hi (h.no_crossing p ⟨hpcD, hpD⟩ i j hij)⟩
      rw [mid, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have h2 := mul_pos (norm_pos_iff.2 h0) (h.pos_Z p hZ i hi).1
      have h3 := mul_nonneg (norm_nonneg (A i p)) (real_inner_self_nonneg (x := A₀ p))
      linarith
    have h2 : CollarTest C A₀ ν₀ A p (A₀ p) := by
      refine ⟨inner_mid_pos h0 ?_, fun i hi => (h.pos_Z p hZ i hi).1⟩
      rintro ⟨s, hs, h3⟩
      have hs0 : s ≠ 0 := by
        rintro rfl
        rw [zero_smul, neg_zero] at h3
        have h4 := hν.2
        rw [h3, norm_zero] at h4
        exact zero_ne_one h4
      refine h.opp_Z p hZ ⟨s⁻¹, inv_nonneg.2 hs, ?_⟩
      rw [h3, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hs0, one_smul]
    have hc := (hproj (A₀ p)).continuous.continuousAt (x := p)
    have h1' := eventually_diskTest h.isClosed_C hc (h.cont_A₀ p hcl)
      (fun i hi => h.cont_A i p hi) (by rwa [hself])
    have h2' := eventually_collarTest h.isClosed_C hc (h.cont_A₀ p hcl)
      (h.smooth_ν₀ p hpD hpP).continuousAt (fun i hi => h.cont_A i p hi) (by rwa [hself])
    refine ⟨_, inter_mem (inter_mem h1' h2') (h.isOpen_U'.mem_nhds hpU'), _,
      (hproj (A₀ p)).contMDiffOn, ?_⟩
    rintro q ⟨⟨hq1, hq2⟩, hqU⟩
    exact ⟨Submodule.starProjection_apply_mem _ _, fun _ => hq1, fun _ => hq2,
      fun h2 => absurd h2 (hU'n q hqU)⟩
  by_cases hpU : p ∈ closure U''
  · have hpP := h.closure_U'' p hpU
    refine ⟨(closure D)ᶜ ∩ Pᶜ, inter_mem (isClosed_closure.isOpen_compl.mem_nhds hpcD)
      (h.isClosed_P.isOpen_compl.mem_nhds hpP), ν₀, ?_, ?_⟩
    · rintro q ⟨hq1, hq2⟩
      exact (h.smooth_ν₀ q (fun h1 => hq1 (subset_closure h1)) hq2).contMDiffWithinAt
    · rintro q ⟨hq1, hq2⟩
      have hqD : q ∉ D := fun h1 => hq1 (subset_closure h1)
      have hν := h.normal_ν₀ q hqD hq2
      refine ⟨hν.1, fun h1 => absurd h1 hqD, fun hZ => ⟨?_, fun i hi => ?_⟩, fun _ => rfl⟩
      · have h1 := inner_mid_pos (A := ν₀ q) (B := A₀ q)
          (norm_ne_zero_iff.1 (by rw [hν.2]; exact one_ne_zero)) (h.opp_Z q hZ)
        have h2 : mid (ν₀ q) (A₀ q) = mid (A₀ q) (ν₀ q) := add_comm _ _
        rwa [h2] at h1
      · rw [real_inner_comm]
        exact (h.pos_Z q hZ i hi).2
  · have hs : ∀ q ∈ (closure U'')ᶜ, q ∉ closure U' := fun q hq h1 => hq (subset_closure (h.closure_U' h1))
    refine ⟨(closure U'')ᶜ, isClosed_closure.isOpen_compl.mem_nhds hpU, fun _ => 0,
      contMDiffOn_const, fun q hq => ⟨Submodule.zero_mem _, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩⟩
    · exact absurd (subset_closure (h.closure_D (subset_closure h1))) (hs q hq)
    · exact absurd h1.1 (hs q hq)
    · exact absurd (subset_closure h1.1) hq

omit [IsManifold (𝓡 2) ∞ M] in
theorem contMDiffAt_normalize {v : M → E 4} {p : M} (hv : ContMDiffAt (𝓡 2) (𝓡 4) ∞ v p)
    (h0 : v p ≠ 0) :
    ContMDiffAt (𝓡 2) (𝓡 4) ∞ (fun q => ‖v q‖⁻¹ • v q) p := by
  have h1 : ContDiffAt ℝ ∞ (fun w : E 4 => ‖w‖⁻¹ • w) (v p) :=
    ((contDiffAt_id.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).smul contDiffAt_id
  exact ContMDiffAt.comp (g := fun w : E 4 => ‖w‖⁻¹ • w) (f := v) p h1.contMDiffAt hv

/-- There is a smooth unit normal off `P` that agrees with the given one off the collar and satisfies the
boundary conditions in the collar. -/
theorem SelectionData.exists_normal [T2Space M] [SigmaCompactSpace M]
    (h : SelectionData g D U' U'' P C A₀ ν₀ A) :
    ∃ ν : M → E 4, IsUnitNormalOn g ν Pᶜ ∧ (∀ p ∉ closure U', ν p = ν₀ p) ∧
      ∀ p ∈ closure U', (∀ i, p ∈ C i → ¬ ∃ s : ℝ, 0 ≤ s ∧ A i p = -(s • ν p)) ∧
        ∀ i j, i ≠ j → p ∈ C i ∩ C j → 0 < inner ℝ (A i p) (ν p) := by
  classical
  obtain ⟨v, hv⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡 2) (n := ⊤)
    (fun p => convex_admissible p) h.exists_local
  have hvs : ContMDiff (𝓡 2) (𝓡 4) ∞ v := v.contMDiff
  have hne : ∀ p ∈ U'', v p ≠ 0 := by
    intro p hp h0
    by_cases h1 : p ∈ D
    · have h2 := ((hv p).2.1 h1).1
      rw [h0, inner_zero_left] at h2
      exact lt_irrefl _ h2
    by_cases h2 : p ∈ closure U'
    · have h3 := ((hv p).2.2.1 ⟨h2, h1⟩).1
      rw [h0, inner_zero_left] at h3
      exact lt_irrefl _ h3
    · have h3 := (h.normal_ν₀ p h1 (h.closure_U'' p (subset_closure hp))).2
      rw [← (hv p).2.2.2 ⟨hp, h2⟩, h0, norm_zero] at h3
      exact zero_ne_one h3
  have hnotD : ∀ p ∉ closure U', p ∉ D := fun p hp h1 =>
    hp (subset_closure (h.closure_D (subset_closure h1)))
  set ν : M → E 4 := fun p => if p ∈ U'' then ‖v p‖⁻¹ • v p else ν₀ p with hν
  have hin : ∀ p ∈ U'', ν p = ‖v p‖⁻¹ • v p := fun p hp => ite_eq_left hp
  have hout : ∀ p ∉ closure U', ν p = ν₀ p := by
    intro p hp
    by_cases h1 : p ∈ U''
    · have h2 := (hv p).2.2.2 ⟨h1, hp⟩
      rw [hin p h1, h2, (h.normal_ν₀ p (hnotD p hp) (h.closure_U'' p (subset_closure h1))).2, inv_one,
        one_smul]
    · exact ite_eq_right h1
  refine ⟨ν, ⟨⟨fun p hp => ContMDiffAt.contMDiffWithinAt ?_, fun p hp w => ?_⟩, fun p hp => ?_⟩, hout,
    fun p hp => ⟨fun i hi => ?_, fun i j hij hi => ?_⟩⟩
  · by_cases h1 : p ∈ closure U'
    · refine (contMDiffAt_normalize hvs.contMDiffAt (hne p (h.closure_U' h1))).congr_of_eventuallyEq ?_
      filter_upwards [h.isOpen_U''.mem_nhds (h.closure_U' h1)] with q hq using hin q hq
    · refine (h.smooth_ν₀ p (hnotD p h1) hp).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h1] with q hq using hout q hq
  · refine mem_normalSpace.1 ?_ w
    by_cases h1 : p ∈ closure U'
    · rw [hin p (h.closure_U' h1)]
      exact Submodule.smul_mem _ _ (hv p).1
    · rw [hout p h1]
      exact (h.normal_ν₀ p (hnotD p h1) hp).1
  · by_cases h1 : p ∈ closure U'
    · rw [hin p (h.closure_U' h1), norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne p (h.closure_U' h1)))]
    · rw [hout p h1]
      exact (h.normal_ν₀ p (hnotD p h1) hp).2
  · rw [hin p (h.closure_U' hp)]
    by_cases h1 : p ∈ D
    · exact not_opposite_of_mid (((hv p).2.1 h1).2.1 i hi)
    · exact not_opposite_of_pos (((hv p).2.2.1 ⟨hp, h1⟩).2 i hi)
  · rw [hin p (h.closure_U' hp), real_inner_smul_right, real_inner_comm]
    refine mul_pos (inv_pos.2 (norm_pos_iff.2 (hne p (h.closure_U' hp)))) ?_
    by_cases h1 : p ∈ D
    · exact ((hv p).2.1 h1).2.2 i j hij hi
    · exact ((hv p).2.2.1 ⟨hp, h1⟩).2 i hi.1

end SurfaceEmbedding.CrossingControl
