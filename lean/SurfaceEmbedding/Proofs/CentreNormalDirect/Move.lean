-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.NormalFields.Exhaust

@[expose] public section

/-!
# Prescribing the indices of a normal field on a closed connected surface

Units of index move between any two points of a connected surface. So a normal field with isolated singular
points can be changed to a field with prescribed indices at given points, if the sum is right.
-/

namespace SurfaceEmbedding.CentreNormalDirect

open Set Topology Filter Manifold NormalFields
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F s : M → E 4} {κ : M → ℤ}
  {Z : Set M} {p q r : M} {k : ℤ}

open scoped Classical in
/-- The change of the indices when `k` units move from `p` to `q`. -/
noncomputable def moved (k : ℤ) (p q x : M) : ℤ :=
  (if x = q then k else 0) + if x = p then -k else 0

/-- `k` units of index can be moved from `p` to `q`, for every field on the surface. -/
def Mov (F : M → E 4) (k : ℤ) (p q : M) : Prop :=
  ∀ s κ Z, St F s κ univ Z → ∃ s' Z', St F s' (fun x => κ x + moved k p q x) univ Z'

theorem Mov.trans (h₁ : Mov F k p q) (h₂ : Mov F k q r) : Mov F k p r := by
  intro s κ Z h
  obtain ⟨s₁, Z₁, hs₁⟩ := h₁ s κ Z h
  obtain ⟨s₂, Z₂, hs₂⟩ := h₂ s₁ _ Z₁ hs₁
  refine ⟨s₂, Z₂, ?_⟩
  convert hs₂ using 2 with x
  simp only [moved]
  split_ifs <;> ring

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

theorem eventually_mov (hF : Imm F) (k : ℤ) (p : M) :
    ∀ᶠ q in 𝓝 p, Mov F k p q ∧ Mov F k q p := by
  have hφ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hps : p ∈ (chartAt (E 2) p).source := mem_chart_source _ p
  set φ := chartAt (E 2) p
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source hps))
  have hr : 0 < R / 4 := by linarith
  have ht : Metric.closedBall (φ p) (4 * (R / 4)) ⊆ φ.target := by
    rwa [show 4 * (R / 4) = R by ring]
  have hpp := Metric.mem_ball_self (x := φ p) hr
  filter_upwards [φ.open_source.mem_nhds hps,
    (φ.continuousAt hps).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)] with q hq hq'
  constructor
  · intro s κ Z h
    obtain ⟨s', -, hs'⟩ := h.transfer (U := univ) isOpen_univ hF hφ hr ht (fun _ _ => mem_univ _)
      hps hpp hq hq' k
    exact ⟨s', _, hs'⟩
  · intro s κ Z h
    obtain ⟨s', -, hs'⟩ := h.transfer (U := univ) isOpen_univ hF hφ hr ht (fun _ _ => mem_univ _)
      hq hq' hps hpp k
    exact ⟨s', _, hs'⟩

theorem mov [PreconnectedSpace M] (hF : Imm F) (k : ℤ) (p q : M) : Mov F k p q :=
  isPreconnected_univ.induction₂' (Mov F k)
    (fun x _ => nhdsWithin_le_nhds (eventually_mov hF k x))
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (mem_univ p) (mem_univ q)

/-- Units of index move from one point to a finite list of points. -/
theorem mov_list [PreconnectedSpace M] (hF : Imm F) (k : ℤ) (p : M) {ι : Type*} (c : ι → M)
    (h : St F s κ univ Z) (J : Finset ι) :
    ∃ s' Z', St F s' (fun x => κ x + ∑ i ∈ J, moved k p (c i) x) univ Z' := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨s, Z, by simpa using h⟩
  | insert i J hi ih =>
    obtain ⟨s₁, Z₁, hs₁⟩ := ih
    obtain ⟨s₂, Z₂, hs₂⟩ := mov hF k p (c i) s₁ _ Z₁ hs₁
    refine ⟨s₂, Z₂, ?_⟩
    convert hs₂ using 2 with x
    rw [Finset.sum_insert hi]
    ring

/-- Finitely many points of index zero can be removed. -/
theorem clean (hF : Imm F) {A P : Set M} (hA : A.Finite) (hκ : ∀ x ∉ P, κ x = 0) :
    ∀ s Z, St F s κ univ Z → Z ⊆ A ∪ P → ∃ s' Z', St F s' κ univ Z' ∧ Z' ⊆ P := by
  induction A, hA using Set.Finite.induction_on with
  | empty =>
    intro s Z h hZ
    exact ⟨s, Z, h, by simpa using hZ⟩
  | @insert a A _ hA ih =>
    intro s Z h hZ
    by_cases ha : a ∈ P
    · refine ih s Z h fun x hx => ?_
      rcases hZ hx with (rfl | h1) | h1
      · exact .inr ha
      · exact .inl h1
      · exact .inr h1
    · obtain ⟨s', -, hs'⟩ := h.fix isOpen_univ hF (mem_univ a) (hκ a ha) isOpen_univ (mem_univ a)
      refine ih s' _ hs' ?_
      rintro x ⟨hx, hxa⟩
      rcases hZ hx with (h1 | h1) | h1
      · exact (hxa h1).elim
      · exact .inl h1
      · exact .inr h1

/-- **Prescribed indices.** Let the sum of the indices of a normal field on a closed connected surface be
`k m`. Then for `m` different points there is a normal field that is regular off these points and has the
index `k` at each of them. -/
theorem exists_prescribed [CompactSpace M] [ConnectedSpace M] (hF : Imm F) (h : St F s κ univ Z) {m : ℕ}
    {c : Fin m → M} (hc : Function.Injective c) (hk : ∑ᶠ x, κ x = k * m) :
    ∃ s' : M → E 4, (∀ x ∉ range c, Reg F s' x) ∧ ∀ i, HasIdx F s' (c i) k := by
  classical
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hf := h.finite_inter isCompact_univ subset_rfl
  obtain ⟨s₁, κ₁, Z₁, -, hs₁, hZ₁, hκ₁⟩ := collect hF isOpen_univ isOpen_univ subset_rfl
    isPreconnected_univ (mem_univ x₀) hf s κ Z h subset_union_left
  have h1 : ∀ x, x ≠ x₀ → κ₁ x = 0 := fun x hx => hs₁.zero x fun hxZ => by
    rcases hZ₁ hxZ with h2 | h2
    · exact h2.2 (mem_univ x)
    · exact hx h2
  have h2 : κ₁ x₀ = k * m := by
    rw [finsum_mem_univ, finsum_mem_univ, hk, finsum_eq_single _ x₀ h1] at hκ₁
    exact hκ₁
  obtain ⟨s₂, Z₂, hs₂⟩ := mov_list hF k x₀ c hs₁ Finset.univ
  have h3 : ∀ x, κ₁ x + ∑ i, moved k x₀ (c i) x = ∑ i, if x = c i then k else 0 := by
    intro x
    simp only [moved, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    by_cases hx : x = x₀
    · subst hx
      rw [h2, ite_eq_left rfl]
      simp only [nsmul_eq_mul]
      ring
    · rw [h1 x hx, ite_eq_right hx]
      simp
  simp only [h3] at hs₂
  obtain ⟨s₃, Z₃, hs₃, hZ₃⟩ := clean hF (P := range c) (hs₂.finite_inter isCompact_univ subset_rfl)
    (fun x hx => Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hx ⟨i, h.symm⟩) s₂ Z₂ hs₂
    fun x hx => .inl ⟨hx, mem_univ x⟩
  refine ⟨s₃, fun x hx => hs₃.reg x (mem_univ x) fun h => hx (hZ₃ h), fun i => ?_⟩
  have h4 := hs₃.idx' isOpen_univ (mem_univ (c i))
  have h5 : (∑ j, if c i = c j then k else 0) = k := by
    simp [hc.eq_iff]
  rwa [h5] at h4

end SurfaceEmbedding.CentreNormalDirect
