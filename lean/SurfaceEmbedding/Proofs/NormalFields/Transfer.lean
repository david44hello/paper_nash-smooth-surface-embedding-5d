-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.NormalFields.Index

@[expose] public section

/-!
# Moving the index of a normal field between points of a disk

A normal field with isolated singular points carries an integer index at each of them. Multiplication
by a complex function that is one near the boundary of a disk moves `k` units of index from one point
of the disk to another one. A singular point of index zero can be removed.
-/

namespace SurfaceEmbedding.NormalFields

open Set Topology Filter Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]
  {F s s' : M → E 4} {κ : M → ℤ} {W U Z : Set M} {φ : OpenPartialHomeomorph M (E 2)} {p q : M}

theorem HasIdx.congr {k : ℤ} (h : HasIdx F s p k) (hs : s' =ᶠ[𝓝 p] s) : HasIdx F s' p k :=
  fun φ hφ hp => (h φ hφ hp).congr (nhdsWithin_le_nhds hs)

/-- On the open set `W` the field `s` is normal, smooth and without zeros off the discrete set `Z`, and
it has the index `κ p` at each point. The function `κ` vanishes off `Z`. -/
structure St (F s : M → E 4) (κ : M → ℤ) (W Z : Set M) : Prop where
  reg : ∀ p ∈ W, p ∉ Z → Reg F s p
  idx : ∀ p ∈ W, p ∈ Z → HasIdx F s p (κ p)
  zero : ∀ p ∉ Z, κ p = 0
  disc : ∀ p ∈ W, ∀ᶠ x in 𝓝[≠] p, x ∉ Z

namespace St

theorem idx' (h : St F s κ W Z) (hW : IsOpen W) (hp : p ∈ W) : HasIdx F s p (κ p) := by
  by_cases hZ : p ∈ Z
  · exact h.idx p hp hZ
  rw [h.zero p hZ]
  refine hasIdx_zero ?_
  have h1 : ∀ᶠ x in 𝓝 p, x ∉ Z := by
    have h2 := eventually_nhdsWithin_iff.1 (h.disc p hp)
    filter_upwards [h2] with x hx
    by_cases hxp : x = p
    · rwa [hxp]
    · exact hx hxp
  filter_upwards [h1, hW.mem_nhds hp] with x hx hxW using h.reg x hxW hx

section Local

omit [ChartedSpace (E 2) M] in
theorem eventually_ne_nhdsNE [T1Space M] (p x : M) : ∀ᶠ y in 𝓝[≠] x, y ≠ p := by
  by_cases h : x = p
  · subst h
    exact self_mem_nhdsWithin
  · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)

variable [T2Space M]

open scoped Classical in
/-- Units of index move between two points near the centre of a coordinate disk. The field changes
only in the disk. -/
theorem transfer (h : St F s κ W Z) (hW : IsOpen W) (hF : Imm F)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {c : E 2} {r : ℝ} (hr : 0 < r)
    (ht : Metric.closedBall c (4 * r) ⊆ φ.target)
    (hU : ∀ y ∈ Metric.closedBall c (4 * r), φ.symm y ∈ U) (hp : p ∈ φ.source)
    (hp' : φ p ∈ Metric.ball c r) (hq : q ∈ φ.source) (hq' : φ q ∈ Metric.ball c r) (k : ℤ) :
    ∃ s', EqOn s' s Uᶜ ∧
      St F s' (fun x => κ x + ((if x = q then k else 0) + if x = p then -k else 0)) W
        (Z ∪ {p, q}) := by
  obtain ⟨m, hm, hm1⟩ := exists_shift hr hp' hq'
  let g : E 2 → ℂ := fun y => shift m (φ p) (φ q) y ^ k
  let s' : M → E 4 := fun x => if x ∈ φ.source then actF F φ x (g (φ x)) (s x) else s x
  let C : Set M := φ.symm '' Metric.closedBall c (4 * r)
  have hC : IsClosed C := ((isCompact_closedBall c (4 * r)).image_of_continuousOn
    (φ.continuousOn_symm.mono ht)).isClosed
  have hCs : C ⊆ φ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact φ.map_target (ht hy)
  have hoff : ∀ x ∉ C, s' x = s x := by
    intro x hx
    by_cases hxs : x ∈ φ.source
    · have h1 : φ x ∉ Metric.ball c (4 * r) := fun h1 =>
        hx ⟨φ x, Metric.ball_subset_closedBall h1, φ.left_inv hxs⟩
      have h2 : g (φ x) = 1 := by simp only [g, hm1 _ h1, one_zpow]
      simp only [s', ite_eq_left hxs, h2]
      exact act_one
    · simp only [s', ite_eq_right hxs]
  have hon : ∀ x ∈ φ.source, s' =ᶠ[𝓝 x] fun x => actF F φ x (g (φ x)) (s x) := fun x hx => by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    simp only [s', ite_eq_left hy]
  have hoff' : ∀ x ∉ φ.source, s' =ᶠ[𝓝 x] s := fun x hx => by
    filter_upwards [hC.isOpen_compl.mem_nhds fun h1 => hx (hCs h1)] with y hy using hoff y hy
  refine ⟨s', fun x hx => hoff x ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact hx (hU y hy)
  · intro x hxW hx
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hx
    have h1 := h.reg x hxW hx.1
    by_cases hxs : x ∈ φ.source
    · have hP : φ x ≠ φ p := fun h => hx.2.1 (φ.injOn hxs hp h)
      have hQ : φ x ≠ φ q := fun h => hx.2.2 (φ.injOn hxs hq h)
      have h2 := shift_ne_zero (h := m) hP hQ
      exact (h1.act hF hφ hxs (contDiffAt_zpow (contDiffAt_shift hm hP) h2 k)
        (zpow_ne_zero k h2)).congr (hon x hxs)
    · exact h1.congr (hoff' x hxs)
  · intro x hxW _
    have h1 := h.idx' hW hxW
    by_cases hxs : x ∈ φ.source
    · have h2 := (h1 φ hφ hxs).act hF hφ hxs ((hasOrd_shift hm (φ p) (φ q) (φ x)).zpow k)
      have hP : (φ x = φ p) = (x = p) := propext ⟨fun h => φ.injOn hxs hp h, fun h => by rw [h]⟩
      have hQ : (φ x = φ q) = (x = q) := propext ⟨fun h => φ.injOn hxs hq h, fun h => by rw [h]⟩
      have h3 : κ x + ((if φ x = φ q then 1 else 0) - if φ x = φ p then 1 else 0) * k =
          κ x + ((if x = q then k else 0) + if x = p then -k else 0) := by
        simp only [hP, hQ]
        split_ifs <;> ring
      rw [h3] at h2
      exact (h2.hasIdx hF hφ hxs).congr (hon x hxs)
    · have h2 : x ≠ q := fun h => hxs (h ▸ hq)
      have h3 : x ≠ p := fun h => hxs (h ▸ hp)
      simp only [ite_eq_right h2, ite_eq_right h3, add_zero]
      exact h1.congr (hoff' x hxs)
  · intro x hx
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hx
    simp [h.zero x hx.1, hx.2.1, hx.2.2]
  · intro x hxW
    filter_upwards [h.disc x hxW, eventually_ne_nhdsNE p x, eventually_ne_nhdsNE q x] with y h1 h2 h3
    simp [h1, h2, h3]

/-- A singular point of index zero can be removed by a change of the field near the point. -/
theorem fix [IsManifold (𝓡 2) ∞ M] (h : St F s κ W Z) (hW : IsOpen W) (hF : Imm F) (hp : p ∈ W)
    (h0 : κ p = 0) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ s', EqOn s' s Uᶜ ∧ St F s' κ W (Z \ {p}) := by
  classical
  have hφ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hps : p ∈ (chartAt (E 2) p).source := mem_chart_source _ p
  set φ := chartAt (E 2) p
  obtain ⟨n, f, hn, ⟨β, hβ⟩, hs⟩ := h.idx' hW hp φ hφ hps
  rw [h0] at hβ
  have hβ' := eventually_nhdsWithin_iff.1 ((tendsto_chart φ hps).eventually hβ)
  have hs' := eventually_nhdsWithin_iff.1 hs
  have hZ := eventually_nhdsWithin_iff.1 (h.disc p hp)
  have hgood : ∀ᶠ x in 𝓝 p, Reg F n x ∧ x ∈ U ∧ (x ≠ p → x ∉ Z ∧ ContDiffAt ℝ ∞ β (φ x) ∧
      s x = actF F φ x (Complex.exp (β (φ x))) (n x)) := by
    filter_upwards [hn, hβ', hs', hZ, hU.mem_nhds hpU] with x h1 h2 h3 h4 h5
    refine ⟨h1, h5, fun hx => ⟨h4 hx, (h2 hx).1, ?_⟩⟩
    have h6 := (h2 hx).2
    rw [zpow_zero, one_mul] at h6
    rw [h3 hx, h6]
  have h1 : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
    have := φ.continuousAt_symm (φ.map_source hps)
    rwa [ContinuousAt, φ.left_inv hps] at this
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (φ.open_target.mem_nhds (φ.map_source hps)) (h1.eventually hgood))
  have hgood' : ∀ x ∈ φ.source, φ x ∈ Metric.ball (φ p) R → Reg F n x ∧ x ∈ U ∧
      (x ≠ p → x ∉ Z ∧ ContDiffAt ℝ ∞ β (φ x) ∧
        s x = actF F φ x (Complex.exp (β (φ x))) (n x)) := by
    intro x hx hxR
    have h2 := (hball (Metric.ball_subset_closedBall hxR)).2
    simpa only [mem_ofPred_eq, φ.left_inv hx] using h2
  let χ : ContDiffBump (φ p) := ⟨R / 3, R / 2, by linarith, by linarith⟩
  let γ : E 2 → ℂ := fun y => ((1 - χ y : ℝ) : ℂ) * β y
  let O : Set M := φ.source ∩ φ ⁻¹' Metric.ball (φ p) R
  have hO : IsOpen O := φ.isOpen_inter_preimage Metric.isOpen_ball
  let s' : M → E 4 := fun x => if x ∈ O then actF F φ x (Complex.exp (γ (φ x))) (n x) else s x
  let C : Set M := φ.symm '' Metric.closedBall (φ p) (R / 2)
  have hsub : Metric.closedBall (φ p) (R / 2) ⊆ φ.target := fun y hy =>
    (hball (Metric.closedBall_subset_closedBall (by linarith) hy)).1
  have hC : IsClosed C := ((isCompact_closedBall (φ p) (R / 2)).image_of_continuousOn
    (φ.continuousOn_symm.mono hsub)).isClosed
  have hCO : C ⊆ O := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨φ.map_target (hsub hy), ?_⟩
    rw [mem_preimage, φ.right_inv (hsub hy)]
    exact Metric.closedBall_subset_ball (by linarith) hy
  have hoff : ∀ x ∉ C, s' x = s x := by
    intro x hx
    by_cases hxO : x ∈ O
    · have h2 : φ x ∉ Metric.closedBall (φ p) (R / 2) := fun h2 => hx ⟨φ x, h2, φ.left_inv hxO.1⟩
      have h3 : χ (φ x) = 0 := by
        refine χ.zero_of_le_dist ?_
        rw [Metric.mem_closedBall, not_le] at h2
        exact h2.le
      have h4 : x ≠ p := by
        rintro rfl
        exact h2 (Metric.mem_closedBall_self (by linarith))
      simp only [s', ite_eq_left hxO, γ, h3, sub_zero, Complex.ofReal_one, one_mul]
      exact ((hgood' x hxO.1 hxO.2).2.2 h4).2.2.symm
    · simp only [s', ite_eq_right hxO]
  have hoff' : ∀ x ∉ O, s' =ᶠ[𝓝 x] s := fun x hx => by
    filter_upwards [hC.isOpen_compl.mem_nhds fun h1 => hx (hCO h1)] with y hy using hoff y hy
  have hon : ∀ x ∈ O, Reg F s' x := by
    intro x hx
    have h2 : ContDiffAt ℝ ∞ γ (φ x) := by
      by_cases hx' : φ x ∈ Metric.ball (φ p) (R / 3)
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with z hz
        have h3 : χ z = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
        simp [γ, h3]
      · have h4 : x ≠ p := by
          rintro rfl
          exact hx' (Metric.mem_ball_self (by linarith))
        exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _
          (contDiffAt_const.sub χ.contDiffAt)).mul ((hgood' x hx.1 hx.2).2.2 h4).2.1
    refine ((hgood' x hx.1 hx.2).1.act hF hφ hx.1 h2.cexp (Complex.exp_ne_zero _)).congr ?_
    filter_upwards [hO.mem_nhds hx] with y hy
    simp only [s', ite_eq_left hy]
  refine ⟨s', fun x hx => hoff x fun h2 => ?_, fun x hxW hx => ?_, fun x hxW hx => ?_,
    fun x hx => ?_, fun x hxW => ?_⟩
  · exact hx (hgood' x (hCO h2).1 (hCO h2).2).2.1
  · by_cases hxO : x ∈ O
    · exact hon x hxO
    · have h2 : x ≠ p := by
        rintro rfl
        exact hxO ⟨hps, Metric.mem_ball_self hR⟩
      exact (h.reg x hxW fun h3 => hx ⟨h3, h2⟩).congr (hoff' x hxO)
  · have hxO : x ∉ O := fun h2 => ((hgood' x h2.1 h2.2).2.2 hx.2).1 hx.1
    exact (h.idx x hxW hx.1).congr (hoff' x hxO)
  · by_cases h2 : x = p
    · rw [h2, h0]
    · exact h.zero x fun h3 => hx ⟨h3, h2⟩
  · filter_upwards [h.disc x hxW] with y hy h2 using hy h2.1

end Local

end St

end SurfaceEmbedding.NormalFields
