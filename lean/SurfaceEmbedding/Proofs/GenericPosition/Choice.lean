-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.GenericPosition.Reading

@[expose] public section

/-!
# The choice of the centre and of the linear part

The radius of the new circle stays fixed. For almost every centre it is transverse to the given circles,
avoids a given countable set, and carries only nondegenerate critical points of the given coordinates.
After that, almost every linear part is good.
-/

namespace SurfaceEmbedding.GenericPosition

open Set Topology Filter Metric Manifold MeasureTheory Decomposition
open scoped ContDiff Manifold

section Curves

variable {c : E 2} {ρ s : ℝ}

lemma hasDerivAt_cvel : HasDerivAt (cvel ρ) (-(cpt c ρ s - c)) s := by
  have k0 := ((Real.hasDerivAt_sin s).const_mul ρ).neg
  have k1 := (Real.hasDerivAt_cos s).const_mul ρ
  have hd : DifferentiableAt ℝ (cvel ρ) s := by
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact k0.differentiableAt
    · exact k1.differentiableAt
  have e0 := (hasDerivAt_apply hd.hasDerivAt 0).unique (k0.congr_of_eventuallyEq
    (Eventually.of_forall fun y => by simp [cvel]))
  have e1 := (hasDerivAt_apply hd.hasDerivAt 1).unique (k1.congr_of_eventuallyEq
    (Eventually.of_forall fun y => by simp [cvel]))
  have h2 : deriv (cvel ρ) s = -(cpt c ρ s - c) := by
    refine ext_two (e0.trans ?_) (e1.trans ?_) <;> simp [cpt]
  rw [← h2]
  exact hd.hasDerivAt

/-- The derivative of the product of a field with the velocity of the circle. -/
lemma hasDerivAt_crit {G : E 2 → E 2} (hG : DifferentiableAt ℝ G (cpt c ρ s)) :
    HasDerivAt (fun s => inner ℝ (G (cpt c ρ s)) (cvel ρ s))
      (inner ℝ (fderiv ℝ G (cpt c ρ s) (cvel ρ s)) (cvel ρ s) -
        inner ℝ (G (cpt c ρ s)) (cpt c ρ s - c)) s := by
  have h1 : HasDerivAt (fun s => G (cpt c ρ s)) (fderiv ℝ G (cpt c ρ s) (cvel ρ s)) s :=
    hG.hasFDerivAt.comp_hasDerivAt s hasDerivAt_cpt
  refine (h1.inner ℝ (hasDerivAt_cvel (c := c) (ρ := ρ) (s := s))).congr_deriv ?_
  rw [inner_neg_right]
  ring

/-- The differential of a phase along the circle. -/
noncomputable def lin (β : E 2) (L : ℝ) (c x : E 2) : E 2 := β + L • (x - c)

lemma lin_apply_eq (β a : E 2) (L : ℝ) (c x : E 2) (i : Fin 2) :
    phaseC (β + a) L c x i = (a + lin β L c x) i := by
  simp [phaseC, lin]
  ring

lemma hasDerivAt_lin (β : E 2) (L : ℝ) :
    HasDerivAt (fun s => lin β L c (cpt c ρ s)) (L • cvel ρ s) s :=
  ((hasDerivAt_cpt.sub_const c).const_smul L).const_add β

/-- The derivative of the determinant of a field and the differential of a phase. -/
lemma hasDerivAt_cr {ξ w : ℝ → E 2} {ξ' w' : E 2} (h1 : HasDerivAt ξ ξ' s) (h2 : HasDerivAt w w' s)
    (a : E 2) : HasDerivAt (fun s => cr (ξ s) (a + w s)) (cr ξ' (a + w s) + cr (ξ s) w') s := by
  have k := fun i => hasDerivAt_apply (h2.const_add a) i
  have l := fun i => hasDerivAt_apply h1 i
  refine HasDerivAt.congr_deriv (((l 0).mul (k 1)).sub ((l 1).mul (k 0))) ?_
  simp only [cr]
  ring

end Curves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] {ι : Type*}
  [Countable ι]

/-- A small change of the centre of the circle of radius `ρ` makes it transverse to the given circles, moves it
off a given countable set, and makes the critical points of the given coordinates nondegenerate. -/
theorem exists_centre (d : ι → CoordDisk M) (t₀ : Tri M) (t : ι → Tri M) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i ∧ r i ≤ (t i).R + (t i).δ) {F : Set M} (hF : F.Countable) {ρ η : ℝ} (hρ : 0 < ρ)
    (hη : 0 < η) (c : E 2) : ∃ c', dist c' c < η ∧
      (∀ i s, (t i).pt (r i) s ∈ t₀.φ.source → ‖(t i).crv t₀ (r i) s - c'‖ = ρ →
        inner ℝ ((t i).crv t₀ (r i) s - c') (deriv ((t i).crv t₀ (r i)) s) ≠ 0) ∧
      (∀ p ∈ F, ‖t₀.φ p - c'‖ ≠ ρ) ∧
      ∀ i s, cpt c' ρ s ∈ dom (d i) t₀.φ →
        inner ℝ (gr (d i) t₀.φ (cpt c' ρ s)) (cvel ρ s) = 0 →
        inner ℝ (fderiv ℝ (gr (d i) t₀.φ) (cpt c' ρ s) (cvel ρ s)) (cvel ρ s) -
          inner ℝ (gr (d i) t₀.φ (cpt c' ρ s)) (cpt c' ρ s - c') ≠ 0 := by
  set B₁ : Set (E 2) := ⋃ i, {c | ∃ s ∈ {s | (t i).pt (r i) s ∈ t₀.φ.source},
    ‖(t i).crv t₀ (r i) s - c‖ = ρ ∧
      inner ℝ ((t i).crv t₀ (r i) s - c) (deriv ((t i).crv t₀ (r i)) s) = 0} with hB₁
  set B₂ : Set (E 2) := ⋃ p ∈ F, sphere (t₀.φ p) ρ with hB₂
  set B₃ : Set (E 2) := ⋃ i, {c | ∃ s, cpt c ρ s ∈ dom (d i) t₀.φ ∧
    inner ℝ (gr (d i) t₀.φ (cpt c ρ s)) (cvel ρ s) = 0 ∧
      inner ℝ (fderiv ℝ (gr (d i) t₀.φ) (cpt c ρ s) (cvel ρ s)) (cvel ρ s) -
        inner ℝ (gr (d i) t₀.φ (cpt c ρ s)) (cpt c ρ s - c) = 0} with hB₃
  have h1 : volume B₁ = 0 := measure_iUnion_null fun i => by
    refine volume_touch (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) ρ
    · exact (Tri.contDiffAt_crv (hr i).1.le (hr i).2 hs).differentiableAt (by simp)
    · have h4 := ((Tri.contDiffAt_crv (hr i).1.le (hr i).2 hs).fderiv_right (m := ∞)
        (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
      simp only [fderiv_apply_one_eq_deriv] at h4
      exact h4.differentiableAt (by simp)
    · exact Tri.deriv_crv_ne_zero (hr i).1 (hr i).2 hs
  have h2 : volume B₂ = 0 :=
    (measure_biUnion_null_iff hF).2 fun p _ => Measure.addHaar_sphere volume _ _
  have h3 : volume B₃ = 0 := measure_iUnion_null fun i =>
    volume_degenerate (fun x hx => differentiableAt_gr t₀.φ_mem hx) (fun x hx => gr_ne_zero t₀.φ_mem hx) hρ
  have h4 : volume (ball c η \ (B₁ ∪ (B₂ ∪ B₃))) ≠ 0 := by
    rw [measure_sdiff_null (measure_union_null h1 (measure_union_null h2 h3))]
    exact (measure_ball_pos volume _ hη).ne'
  obtain ⟨c', hc', hB⟩ := nonempty_of_measure_ne_zero h4
  rw [mem_union, mem_union, not_or, not_or] at hB
  refine ⟨c', hc', fun i s hs hn hi => hB.1 ?_, fun p hp hn => hB.2.1 ?_, fun i s hs hz hz' =>
    hB.2.2 ?_⟩
  · exact mem_iUnion.2 ⟨i, s, hs, hn, hi⟩
  · refine mem_biUnion hp ?_
    rw [mem_sphere, dist_eq_norm, norm_sub_rev]
    exact hn
  · exact mem_iUnion.2 ⟨i, s, hs, hz, hz'⟩

/-- A small linear part makes the new phase good on its own circle, not parallel to the given coordinates at the
points of a countable set, and parallel to them on the circle only to order zero. -/
theorem exists_linear_part (d : ι → CoordDisk M) (t : Tri M) {ρ : ℝ} (h0 : 0 < ρ)
    (h1 : ρ ≤ t.R + t.δ) {X : Set M} (hX : X.Countable) (β : E 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, ‖a‖ < ε ∧ a ∉ t.badLin t ρ β ∧
      (∀ i, ∀ p ∈ X, t.φ p ∈ dom (d i) t.φ →
        cr (gr (d i) t.φ (t.φ p)) (a + lin β t.L t.c (t.φ p)) ≠ 0) ∧
      ∀ i s, cpt t.c ρ s ∈ dom (d i) t.φ →
        cr (gr (d i) t.φ (cpt t.c ρ s)) (a + lin β t.L t.c (cpt t.c ρ s)) = 0 →
        cr (fderiv ℝ (gr (d i) t.φ) (cpt t.c ρ s) (cvel ρ s)) (a + lin β t.L t.c (cpt t.c ρ s)) +
          cr (gr (d i) t.φ (cpt t.c ρ s)) (t.L • cvel ρ s) ≠ 0 := by
  set B₂ : Set (E 2) := ⋃ i, ⋃ p ∈ {p ∈ X | t.φ p ∈ dom (d i) t.φ},
    {a | cr (gr (d i) t.φ (t.φ p)) (a + lin β t.L t.c (t.φ p)) = 0} with hB₂
  set B₃ : Set (E 2) := ⋃ i, {a | ∃ s ∈ {s | cpt t.c ρ s ∈ dom (d i) t.φ},
    cr (gr (d i) t.φ (cpt t.c ρ s)) (a + lin β t.L t.c (cpt t.c ρ s)) = 0 ∧
    cr (fderiv ℝ (gr (d i) t.φ) (cpt t.c ρ s) (cvel ρ s)) (a + lin β t.L t.c (cpt t.c ρ s)) +
      cr (gr (d i) t.φ (cpt t.c ρ s)) (t.L • cvel ρ s) = 0} with hB₃
  have k1 : volume (t.badLin t ρ β) = 0 := Tri.volume_badLin h0 h1 β
  have k2 : volume B₂ = 0 := measure_iUnion_null fun i =>
    (measure_biUnion_null_iff (hX.mono fun p hp => hp.1)).2 fun p hp =>
      volume_parallel_point (gr_ne_zero t.φ_mem hp.2) _
  have k3 : volume B₃ = 0 := measure_iUnion_null fun i =>
    volume_parallel_degenerate (ξ := fun s => gr (d i) t.φ (cpt t.c ρ s))
      (ξ' := fun s => fderiv ℝ (gr (d i) t.φ) (cpt t.c ρ s) (cvel ρ s))
      (w := fun s => lin β t.L t.c (cpt t.c ρ s)) (w' := fun s => t.L • cvel ρ s)
      (fun s hs => (differentiableAt_gr t.φ_mem hs).hasFDerivAt.comp_hasDerivAt s hasDerivAt_cpt)
      (fun s _ => hasDerivAt_lin β t.L) fun s hs => gr_ne_zero t.φ_mem hs
  obtain ⟨a, ha, hB⟩ := exists_linear hε (measure_union_null k1 (measure_union_null k2 k3))
  rw [mem_union, mem_union, not_or, not_or] at hB
  refine ⟨a, ha, hB.1, fun i p hp hp' h => hB.2.1 ?_, fun i s hs hz hz' => hB.2.2 ?_⟩
  · exact mem_iUnion.2 ⟨i, mem_biUnion (x := p) ⟨hp, hp'⟩ h⟩
  · exact mem_iUnion.2 ⟨i, s, hs, hz, hz'⟩

end SurfaceEmbedding.GenericPosition
