-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.NormalFields.Transfer
public import SurfaceEmbedding.Defs.Tensors

@[expose] public section

/-!
# Collecting and cancelling the singular points of a normal field

On a connected open set all singular points of a normal field can be moved to one point. Its index is
then the sum of the indices. If the sum is zero, the point can be removed.
-/

namespace SurfaceEmbedding.NormalFields

open Set Topology Filter Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]
  {F s : M → E 4} {κ : M → ℤ} {W U Z : Set M} {p q r : M}

/-- The singular point `p` of any field can be moved to `q` by a change of the field in `U`. The sum of
the indices in `U` stays the same. -/
def Rel (F : M → E 4) (W U : Set M) (p q : M) : Prop :=
  ∀ s κ Z, St F s κ W Z → ∃ s' κ' Z', EqOn s' s Uᶜ ∧ St F s' κ' W Z' ∧ Z' ⊆ (Z \ {p}) ∪ {q} ∧
    ((Z ∩ U).Finite → ∑ᶠ x ∈ U, κ' x = ∑ᶠ x ∈ U, κ x)

theorem Rel.refl (F : M → E 4) (W U : Set M) (p : M) : Rel F W U p p := by
  intro s κ Z h
  refine ⟨s, κ, Z, fun _ _ => rfl, h, fun x hx => ?_, fun _ => rfl⟩
  by_cases hxp : x = p
  · exact .inr hxp
  · exact .inl ⟨hx, hxp⟩

theorem Rel.trans (h₁ : Rel F W U p q) (h₂ : Rel F W U q r) : Rel F W U p r := by
  intro s κ Z h
  obtain ⟨s₁, κ₁, Z₁, he₁, hs₁, hZ₁, hκ₁⟩ := h₁ s κ Z h
  obtain ⟨s₂, κ₂, Z₂, he₂, hs₂, hZ₂, hκ₂⟩ := h₂ s₁ κ₁ Z₁ hs₁
  refine ⟨s₂, κ₂, Z₂, fun x hx => (he₂ hx).trans (he₁ hx), hs₂, fun x hx => ?_, fun hf => ?_⟩
  · rcases hZ₂ hx with ⟨h3, h4⟩ | h3
    · rcases hZ₁ h3 with h5 | h5
      · exact .inl h5
      · exact (h4 h5).elim
    · exact .inr h3
  · refine (hκ₂ ((hf.union (finite_singleton q)).subset ?_)).trans (hκ₁ hf)
    rintro x ⟨hx, hxU⟩
    rcases hZ₁ hx with h3 | h3
    · exact .inl ⟨h3.1, hxU⟩
    · exact .inr h3

section Sum

open scoped Classical in
theorem finsum_mem_ite {X : Type*} {U : Set X} {q : X} (hq : q ∈ U) (k : ℤ) :
    ∑ᶠ x ∈ U, (if x = q then k else 0) = k := by
  rw [finsum_mem_def, finsum_eq_single _ q fun x hx => by simp [indicator, hx]]
  simp [hq]

open scoped Classical in
/-- Moving units from one point to another keeps the sum. -/
theorem finsum_mem_shift {X : Type*} {U : Set X} {p q : X} {κ : X → ℤ}
    (hκ : (U ∩ Function.support κ).Finite) (hp : p ∈ U) (hq : q ∈ U) (k : ℤ) :
    ∑ᶠ x ∈ U, (κ x + ((if x = q then k else 0) + if x = p then -k else 0)) = ∑ᶠ x ∈ U, κ x := by
  have h1 : ∀ (a : X) (l : ℤ), (U ∩ Function.support fun x => if x = a then l else 0).Finite :=
    fun a l => (finite_singleton a).subset fun x hx => by
      by_contra h
      exact hx.2 (ite_eq_right h)
  have h2 : (U ∩ Function.support fun x => (if x = q then k else 0) + if x = p then -k else 0).Finite :=
    ((finite_singleton q).union (finite_singleton p)).subset fun x hx => by
      by_contra h
      simp only [mem_union, mem_singleton_iff, not_or] at h
      exact hx.2 (by simp [h.1, h.2])
  rw [finsum_mem_add_distrib' hκ h2, finsum_mem_add_distrib' (h1 q k) (h1 p (-k)),
    finsum_mem_ite hq, finsum_mem_ite hp]
  ring

end Sum

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

theorem rel_of_ball (hF : Imm F) (hW : IsOpen W) (hU : IsOpen U) (hUW : U ⊆ W)
    {φ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {c : E 2} {r : ℝ}
    (hr : 0 < r) (ht : Metric.closedBall c (4 * r) ⊆ φ.target)
    (hB : ∀ y ∈ Metric.closedBall c (4 * r), φ.symm y ∈ U) (hp : p ∈ φ.source)
    (hp' : φ p ∈ Metric.ball c r) (hq : q ∈ φ.source) (hq' : φ q ∈ Metric.ball c r) :
    Rel F W U p q := by
  classical
  by_cases hpq : p = q
  · rw [hpq]
    exact Rel.refl F W U q
  have hr4 : Metric.ball c r ⊆ Metric.closedBall c (4 * r) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hpU : p ∈ U := by
    have := hB _ (hr4 hp')
    rwa [φ.left_inv hp] at this
  have hqU : q ∈ U := by
    have := hB _ (hr4 hq')
    rwa [φ.left_inv hq] at this
  intro s κ Z h
  obtain ⟨s₁, he₁, hs₁⟩ := h.transfer hW hF hφ hr ht hB hp hp' hq hq' (κ p)
  obtain ⟨s₂, he₂, hs₂⟩ := hs₁.fix hW hF (hUW hpU) (by simp [hpq]) hU hpU
  refine ⟨s₂, _, _, fun x hx => (he₂ hx).trans (he₁ hx), hs₂, fun x hx => ?_, fun hf => ?_⟩
  · obtain ⟨h1 | h1 | h1, h2⟩ := hx
    · exact .inl ⟨h1, h2⟩
    · exact (h2 h1).elim
    · exact .inr h1
  · convert finsum_mem_shift (hf.subset ?_) hpU hqU (κ p)
    rintro x ⟨hxU, hx⟩
    refine ⟨?_, hxU⟩
    by_contra hxZ
    exact hx (h.zero x hxZ)

theorem eventually_rel (hF : Imm F) (hW : IsOpen W) (hU : IsOpen U) (hUW : U ⊆ W) (hp : p ∈ U) :
    ∀ᶠ q in 𝓝 p, Rel F W U p q ∧ Rel F W U q p := by
  have hφ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hps : p ∈ (chartAt (E 2) p).source := mem_chart_source _ p
  set φ := chartAt (E 2) p
  have h1 : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
    have := φ.continuousAt_symm (φ.map_source hps)
    rwa [ContinuousAt, φ.left_inv hps] at this
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (φ.open_target.mem_nhds (φ.map_source hps)) (h1.eventually (hU.mem_nhds hp)))
  have hr : 0 < R / 4 := by linarith
  have h4 : 4 * (R / 4) = R := by ring
  filter_upwards [φ.open_source.mem_nhds hps,
    (φ.continuousAt hps).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)] with q hq hq'
  have ht : Metric.closedBall (φ p) (4 * (R / 4)) ⊆ φ.target := fun y hy => (hball (h4 ▸ hy)).1
  have hB : ∀ y ∈ Metric.closedBall (φ p) (4 * (R / 4)), φ.symm y ∈ U := fun y hy =>
    (hball (h4 ▸ hy)).2
  have hpp := Metric.mem_ball_self (x := φ p) hr
  exact ⟨rel_of_ball hF hW hU hUW hφ hr ht hB hps hpp hq hq',
    rel_of_ball hF hW hU hUW hφ hr ht hB hq hq' hps hpp⟩

/-- A singular point can be moved to any other point of a connected set. -/
theorem rel_of_isPreconnected (hF : Imm F) (hW : IsOpen W) (hU : IsOpen U) (hUW : U ⊆ W) {S : Set M}
    (hS : IsPreconnected S) (hSU : S ⊆ U) (hp : p ∈ S) (hq : q ∈ S) : Rel F W U p q :=
  hS.induction₂' (Rel F W U)
    (fun _ hx => nhdsWithin_le_nhds (eventually_rel hF hW hU hUW (hSU hx)))
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) hp hq

/-- All singular points in a connected open set can be collected in one point. -/
theorem collect (hF : Imm F) (hW : IsOpen W) (hU : IsOpen U) (hUW : U ⊆ W) (hUc : IsPreconnected U)
    {c : M} (hc : c ∈ U) {A : Set M} (hA : A.Finite) :
    ∀ s κ Z, St F s κ W Z → Z ∩ U ⊆ A ∪ {c} → ∃ s' κ' Z', EqOn s' s Uᶜ ∧ St F s' κ' W Z' ∧
      Z' ⊆ (Z \ U) ∪ {c} ∧ ∑ᶠ x ∈ U, κ' x = ∑ᶠ x ∈ U, κ x := by
  induction A, hA using Set.Finite.induction_on with
  | empty =>
    intro s κ Z h hZ
    refine ⟨s, κ, Z, fun _ _ => rfl, h, fun x hx => ?_, rfl⟩
    by_cases hxU : x ∈ U
    · exact .inr ((hZ ⟨hx, hxU⟩).resolve_left (notMem_empty x))
    · exact .inl ⟨hx, hxU⟩
  | @insert a A _ hA ih =>
    intro s κ Z h hZ
    by_cases ha : a ∈ U
    · obtain ⟨s₁, κ₁, Z₁, he₁, hs₁, hZ₁, hκ₁⟩ :=
        rel_of_isPreconnected hF hW hU hUW hUc subset_rfl ha hc s κ Z h
      have hf : (Z ∩ U).Finite := ((hA.insert a).union (finite_singleton c)).subset hZ
      obtain ⟨s₂, κ₂, Z₂, he₂, hs₂, hZ₂, hκ₂⟩ := ih s₁ κ₁ Z₁ hs₁ (by
        rintro x ⟨hx, hxU⟩
        rcases hZ₁ hx with ⟨h3, h4⟩ | h3
        · rcases hZ ⟨h3, hxU⟩ with (h5 | h5) | h5
          · exact (h4 h5).elim
          · exact .inl h5
          · exact .inr h5
        · exact .inr h3)
      refine ⟨s₂, κ₂, Z₂, fun x hx => (he₂ hx).trans (he₁ hx), hs₂, fun x hx => ?_,
        hκ₂.trans (hκ₁ hf)⟩
      rcases hZ₂ hx with ⟨h3, h4⟩ | h3
      · rcases hZ₁ h3 with h5 | h5
        · exact .inl ⟨h5.1, h4⟩
        · exact .inr h5
      · exact .inr h3
    · refine ih s κ Z h ?_
      rintro x ⟨hx, hxU⟩
      rcases hZ ⟨hx, hxU⟩ with (h5 | h5) | h5
      · exact (ha (h5 ▸ hxU)).elim
      · exact .inl h5
      · exact .inr h5

/-- **Cancelling.** Let `U` be a connected open set with finitely many singular points of a normal
field, and let the sum of their indices be zero. Then the field can be changed in `U` to a field without
singular points in `U`. -/
theorem cancel (h : St F s κ W Z) (hF : Imm F) (hW : IsOpen W) (hU : IsOpen U) (hUW : U ⊆ W)
    (hUc : IsPreconnected U) (hf : (Z ∩ U).Finite) (h0 : ∑ᶠ x ∈ U, κ x = 0) :
    ∃ s' κ' Z', EqOn s' s Uᶜ ∧ St F s' κ' W Z' ∧ Z' ⊆ Z \ U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨s, κ, Z, fun _ _ => rfl, h, by simp⟩
  obtain ⟨s₁, κ₁, Z₁, he₁, hs₁, hZ₁, hκ₁⟩ :=
    collect hF hW hU hUW hUc hc hf s κ Z h subset_union_left
  have h1 : ∑ᶠ x ∈ U, κ₁ x = κ₁ c := by
    rw [finsum_mem_def, finsum_eq_single _ c, indicator_of_mem hc]
    intro x hx
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU]
      refine hs₁.zero x fun hxZ => ?_
      rcases hZ₁ hxZ with h2 | h2
      · exact h2.2 hxU
      · exact hx h2
    · exact indicator_of_notMem hxU _
  obtain ⟨s₂, he₂, hs₂⟩ := hs₁.fix hW hF (hUW hc) (by rw [← h1, hκ₁, h0]) hU hc
  refine ⟨s₂, κ₁, _, fun x hx => (he₂ hx).trans (he₁ hx), hs₂, fun x hx => ?_⟩
  exact (hZ₁ hx.1).resolve_right hx.2

/-- A smooth normal field with nondegenerate zeros, with the index `zeroIndex` at each zero. -/
theorem St.start (hF : Imm F) (hW : IsOpen W)
    (hs : ∀ p ∈ W, ContMDiffAt (𝓡 2) (𝓡 4) ∞ s p ∧
      ∀ v : TangentSpace (𝓡 2) p, inner ℝ (dmap F p v) (s p) = 0)
    (hz : ∀ p ∈ W, s p = 0 → zeroIndex F s p ≠ 0) :
    St F s ({p | p ∈ W ∧ s p = 0}.indicator (zeroIndex F s)) W {p | p ∈ W ∧ s p = 0} := by
  have hidx : ∀ p ∈ W, s p = 0 → HasIdx F s p (zeroIndex F s p) := fun p hp h0 =>
    hasIdx_zeroIndex hF (by filter_upwards [hW.mem_nhds hp] with x hx using hs x hx) h0 (hz p hp h0)
  refine ⟨fun p hp hpZ => ⟨(hs p hp).1, (hs p hp).2, fun h0 => hpZ ⟨hp, h0⟩⟩, fun p hp hpZ => ?_,
    fun p hp => indicator_of_notMem hp _, fun p hp => ?_⟩
  · rw [indicator_of_mem hpZ]
    exact hidx p hp hpZ.2
  · by_cases h0 : s p = 0
    · have h1 := (hidx p hp h0 _ (IsManifold.chart_mem_maximalAtlas p)
        (mem_chart_source _ p)).eventually_reg hF (IsManifold.chart_mem_maximalAtlas p)
        (mem_chart_source _ p)
      filter_upwards [h1] with x hx h2 using hx.ne_zero h2.2
    · filter_upwards [nhdsWithin_le_nhds ((hs p hp).1.continuousAt.eventually_ne h0)] with x hx h2
        using hx h2.2

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
/-- A normal field without zeros gives a unit normal field. -/
theorem exists_unit (h : ∀ p, Reg F s p) : ∃ n, IsUnitNormalOn F n univ := by
  refine ⟨fun p => ‖s p‖⁻¹ • s p, ⟨fun p _ => ?_, fun p _ v => ?_⟩, fun p _ => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun v : E 4 => ‖v‖⁻¹ • v) (s p) :=
      ((contDiffAt_norm ℝ (h p).ne_zero).inv (norm_ne_zero_iff.2 (h p).ne_zero)).smul contDiffAt_id
    exact (ContDiffAt.comp_contMDiffAt h1 (h p).smooth).contMDiffWithinAt
  · rw [real_inner_smul_right, (h p).normal v, mul_zero]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h p).ne_zero)]

end SurfaceEmbedding.NormalFields
