-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.AnnulusDisks.Plane
public import SurfaceEmbedding.Proofs.AnnulusDisks.Disks
public import SurfaceEmbedding.Proofs.PreparedList

@[expose] public section

/-!
# The fixed disks in an annulus around a centre

In normal coordinates the phases `|w|² / 2 + (c + ℓ)·w`, `w = x - c`, with small `ℓ` are small changes of
`r² / 2`. Finitely many small round disks around points `c` of a compact annulus, with three phases each,
give the list. The general position is taken from `GenericPosition`.
-/

namespace SurfaceEmbedding

open Set Topology Filter Metric Manifold Decomposition Paper
open scoped ContDiff Manifold

universe u

namespace AnnulusDisks

section List

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
  [SecondCountableTopology M] {φ : OpenPartialHomeomorph M (E 2)}

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] in
lemma position_empty (d₀ : Fin 0 → CoordDisk M) : Position d₀ where
  locallyFinite := locallyFinite_of_finite _
  transverse i := i.elim0
  no_triple i := i.elim0
  critical i := i.elim0
  crossing i := i.elim0
  tangency i := i.elim0

lemma strictMono_inr {N : ℕ} :
    StrictMono fun i : Fin N => (toLex (Sum.inr i) : Fin 0 ⊕ₗ Fin N) :=
  fun _ _ hij => Sum.Lex.inr_lt_inr_iff.2 hij

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] in
lemma position_of_concat {N : ℕ} {d₀ : Fin 0 → CoordDisk M} {d : Fin N → CoordDisk M}
    (h : Position (concat d₀ d)) : Position d :=
  PreparedList.position_comp h strictMono_inr

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] in
lemma fieldsFinite_of_concat {N : ℕ} {d₀ : Fin 0 → CoordDisk M} {d : Fin N → CoordDisk M}
    (h : FieldsFinite (concat d₀ d)) : FieldsFinite d := by
  intro i j hij
  have h1 := h (toLex (Sum.inr i)) (toLex (Sum.inr j)) (strictMono_inr hij)
  have h2 : ∀ k, concat d₀ d (toLex (Sum.inr k)) = d k := fun _ => rfl
  rw [h2, h2] at h1
  exact h1

/-- General position for one list in one chart, with quadratic parts one. -/
lemma exists_position (hgen : GenericPosition.{u}) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {N : ℕ}
    (c α : Fin N → E 2) (ρ : Fin N → ℝ)
    (h : ∀ i, 0 < ρ i ∧ ρ i < ‖α i‖ ∧ closedBall (c i) (ρ i) ⊆ φ.target) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c' α' : Fin N → E 2) (ρ' : Fin N → ℝ) (d : Fin N → CoordDisk M),
      (∀ i, dist (c' i) (c i) < ε ∧ dist (α' i) (α i) < ε ∧ |ρ' i - ρ i| < ε ∧
        IsPhaseDisk φ (c' i) (α' i) (α i) 1 (ρ' i) (d i)) ∧ Position d ∧ FieldsFinite d := by
  obtain ⟨d₀⟩ : Nonempty (Fin 0 → CoordDisk M) := ⟨fun i => i.elim0⟩
  obtain ⟨c', α', ρ', d', h1, h2, h3⟩ := hgen M (Fin 0) d₀ N (fun _ => φ) c α (fun _ => 1) ρ
    (position_empty d₀) (fun i => i.elim0)
    (fun i => ⟨hφ, (h i).1, zero_le_one, by rw [one_mul]; exact (h i).2.1, (h i).2.2⟩) ε hε
  exact ⟨c', α', ρ', d', h1, position_of_concat h2, fieldsFinite_of_concat h3⟩

/-- The list of disks: all lie in the open annulus `s < |x| < 4 s`, and at each point of the closed
annulus `2 s ≤ |x| ≤ 3 s` there are three members with independent differentials. -/
lemma exists_list (hgen : GenericPosition.{u}) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {s η : ℝ}
    (hs : 0 < s) (hη : 0 < η) (hη1 : η ≤ 1) (hsub : closedBall 0 (4 * s) ⊆ φ.target) :
    ∃ (N : ℕ) (c α β : Fin N → E 2) (ρ : Fin N → ℝ) (d : Fin N → CoordDisk M),
      Position d ∧ FieldsFinite d ∧
      (∀ i, 0 < ρ i ∧ IsPhaseDisk φ (c i) (α i) (β i) 1 (ρ i) (d i) ∧
        ∀ x ∈ closedBall (c i) (ρ i), s < ‖x‖ ∧ ‖x‖ < 4 * s ∧ ‖α i - c i‖ ≤ 4 * η * s ∧
          α i + (x - c i) ≠ 0 ∧ ‖α i + (x - c i)‖ ≤ 8 * s) ∧
      ∀ x : E 2, 2 * s ≤ ‖x‖ → ‖x‖ ≤ 3 * s → ∃ j : Fin 3 → Fin N,
        (∀ r, x ∈ ball (c (j r)) (ρ (j r))) ∧ ∀ r r', r ≠ r' →
          crossE (α (j r) + (x - c (j r))) (α (j r') + (x - c (j r'))) ≠ 0 := by
  have hηs : 0 < η * s := mul_pos hη hs
  have hηs1 : η * s ≤ s := by nlinarith
  have hK : IsCompact {x : E 2 | 2 * s ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * s} := by
    refine (isCompact_closedBall (0 : E 2) (3 * s)).of_isClosed_subset ?_ fun x hx => by
      rw [mem_closedBall_zero_iff]; exact hx.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  obtain ⟨t, htK, htf, hcov⟩ := hK.finite_cover_balls (e := η * s / 16) (by positivity)
  have : Fintype t := htf.fintype
  let E' : t × Fin 3 ≃ Fin (Fintype.card (t × Fin 3)) := Fintype.equivFin _
  set c₀ : Fin (Fintype.card (t × Fin 3)) → E 2 := fun i => (E'.symm i).1.1 with hc₀
  set r₀ : Fin (Fintype.card (t × Fin 3)) → Fin 3 := fun i => (E'.symm i).2 with hr₀
  have hcK : ∀ i, 2 * s ≤ ‖c₀ i‖ ∧ ‖c₀ i‖ ≤ 3 * s := fun i => htK (E'.symm i).1.2
  have hdata : ∀ i, 0 < η * s / 8 ∧ η * s / 8 < ‖lin η (c₀ i) (r₀ i)‖ ∧
      closedBall (c₀ i) (η * s / 8) ⊆ φ.target := by
    refine fun i => ⟨by positivity, ?_, fun x hx => hsub ?_⟩
    · have h4 : ‖c₀ i‖ ≤ ‖lin η (c₀ i) (r₀ i)‖ := le_norm_lin
      linarith [(hcK i).1]
    · rw [mem_closedBall, dist_eq_norm] at hx
      rw [mem_closedBall_zero_iff]
      linarith [norm_sub_norm_le x (c₀ i), (hcK i).2]
  obtain ⟨c, α, ρ, d, h1, h2, h3⟩ := exists_position hgen hφ c₀ (fun i => lin η (c₀ i) (r₀ i))
    (fun _ => η * s / 8) hdata (ε := η * s / 32) (by positivity)
  have h4 : ∀ i, ∀ x ∈ closedBall (c i) (ρ i),
      ‖α i + (x - c i) - lin η (c₀ i) (r₀ i)‖ ≤ η * ‖c₀ i‖ / 8 ∧ s < ‖x‖ ∧ ‖x‖ < 4 * s ∧
        ‖α i - c i‖ ≤ 4 * η * s ∧ α i + (x - c i) ≠ 0 ∧ ‖α i + (x - c i)‖ ≤ 8 * s := by
    intro i x hx
    obtain ⟨k1, k2, k3, -⟩ := h1 i
    rw [dist_eq_norm] at k1 k2
    rw [mem_closedBall, dist_eq_norm] at hx
    have k4 := (abs_lt.1 k3).2
    exact phase_estimates hs hη hη1 (hcK i).1 (hcK i).2 k1.le k2.le (by linarith)
  refine ⟨_, c, α, fun i => lin η (c₀ i) (r₀ i), ρ, d, h2, h3, fun i => ⟨?_, (h1 i).2.2.2,
    fun x hx => (h4 i x hx).2⟩, fun x hx hx' => ?_⟩
  · have k4 := (abs_lt.1 (h1 i).2.2.1).1
    linarith
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov ⟨hx, hx'⟩)
    have hj : ∀ r, c₀ (E' (⟨y, hy⟩, r)) = y ∧ r₀ (E' (⟨y, hy⟩, r)) = r := fun r => by
      simp [hc₀, hr₀]
    have hb : ∀ r, x ∈ ball (c (E' (⟨y, hy⟩, r))) (ρ (E' (⟨y, hy⟩, r))) := by
      intro r
      obtain ⟨k1, -, k3, -⟩ := h1 (E' (⟨y, hy⟩, r))
      rw [(hj r).1, dist_comm] at k1
      have k4 := (abs_lt.1 k3).1
      rw [mem_ball] at hxy ⊢
      have k5 := dist_triangle x y (c (E' (⟨y, hy⟩, r)))
      linarith
    refine ⟨fun r => E' (⟨y, hy⟩, r), hb, fun r r' hr => ?_⟩
    have k6 := fun r => (h4 _ x (ball_subset_closedBall (hb r))).1
    simp only [(hj _).1, (hj _).2] at k6
    have hy0 : 0 < ‖y‖ := by linarith [(htK hy).1]
    exact crossE_ne_zero hη hη1 hy0 hr (k6 r) (k6 r')

end List

section Main

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {φ : OpenPartialHomeomorph M (E 2)}

omit [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] in
/-- A sum over selected members as a sum over the list. -/
lemma sum_selected {V : Type*} [AddCommMonoid V] [Module ℝ V] {N : ℕ} (k : Fin 3 → ℝ)
    (j : Fin 3 → Fin N) (S : Fin N → V) :
    ∑ r, k r • S (j r) = ∑ i, (∑ r, if j r = i then k r else 0) • S i := by
  simp only [Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

/-- Three members with independent differentials at a point span the symmetric forms there. -/
lemma spanning_at {N : ℕ} {c α β : Fin N → E 2} {ρ : Fin N → ℝ} {d : Fin N → CoordDisk M}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hd : ∀ i, IsPhaseDisk φ (c i) (α i) (β i) 1 (ρ i) (d i)) {x : E 2} {j : Fin 3 → Fin N}
    (hj : ∀ r, x ∈ ball (c (j r)) (ρ (j r)))
    (hi : ∀ r r', r ≠ r' → crossE (α (j r) + (x - c (j r))) (α (j r') + (x - c (j r'))) ≠ 0)
    (T : E 2 →L[ℝ] E 2 →L[ℝ] ℝ) (hT : ∀ v w, T v w = T w v) :
    ∃ k : Fin N → ℝ, (∀ i, φ.symm x ∉ (d i).carrier → k i = 0) ∧
      T = ∑ i, k i • ((d i).dxL (φ.symm x) : E 2 →L[ℝ] ℝ).smulRight
        ((d i).dxL (φ.symm x) : E 2 →L[ℝ] ℝ) := by
  have hxt : x ∈ φ.target := closedBall_subset_target (hd (j 0)) (ball_subset_closedBall (hj 0))
  have hsrc : ∀ r, φ.symm x ∈ (d (j r)).coord.source := fun r => closedDisk_subset_source _ (by
    rw [closedDisk_eq (hd (j r))]
    exact mem_image_of_mem _ (ball_subset_closedBall (hj r)))
  have hA : Indep fun r i => ((d (j r)).dxL (φ.symm x) : E 2 →L[ℝ] ℝ) (e i) := by
    intro r r' hr
    have h1 := cross_pullC (phaseC (α (j r)) 1 (c (j r)) x) (phaseC (α (j r')) 1 (c (j r')) x)
      (dB φ (φ.symm x))
    have h2 := fun r => dxL_phase_eq_pullC (hd (j r)) hφ (hsrc r)
    simp only [φ.right_inv hxt] at h2
    change cross (fun i => ((d (j r)).dxL (φ.symm x) : E 2 →L[ℝ] ℝ) (e i))
      (fun i => ((d (j r')).dxL (φ.symm x) : E 2 →L[ℝ] ℝ) (e i)) ≠ 0
    rw [h2, h2, h1, phaseC_one, phaseC_one]
    exact mul_ne_zero (det2_dB_ne hφ (φ.map_target hxt)) (hi r r' hr)
  obtain ⟨k, hk⟩ := exists_sum_squares hA T hT
  refine ⟨fun i => ∑ r, if j r = i then k r else 0, fun i hi => ?_, ?_⟩
  · refine Finset.sum_eq_zero fun r _ => ite_eq_right fun h => hi ?_
    rw [← h, carrier_eq (hd (j r))]
    exact mem_image_of_mem _ (hj r)
  · exact hk.trans (sum_selected k j fun i =>
      ((d i).dxL (φ.symm x) : E 2 →L[ℝ] ℝ).smulRight ((d i).dxL (φ.symm x) : E 2 →L[ℝ] ℝ))

/-- The Hessian and the direction of the field on one disk. -/
lemma hess_and_field {g : Met M} {c α β : E 2} {ρ s s₀ θ : ℝ} {d : CoordDisk M}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hd : IsPhaseDisk φ c α β 1 ρ d)
    (hss : 8 * s ≤ s₀) (hs : 0 < s) (hθ : 0 < θ)
    (hess : ∀ x : E 2, ‖x‖ < s₀ → ∀ ξ : Cov, (∀ i, |ξ i| ≤ s₀) → ξ ≠ 0 →
      det2 (rd (fun q => g.inner q) φ x) ≠ 0 ∧
        0 < hessF ξ 1 (rd (fun q => g.inner q) φ x) (pdB (rd (fun q => g.inner q) φ) x))
    {x : E 2} (hx : x ∈ closedBall c ρ) (h1 : s < ‖x‖) (h2 : ‖x‖ < 4 * s) (h3 : ‖α - c‖ ≤ θ * s)
    (h4 : α + (x - c) ≠ 0) (h5 : ‖α + (x - c)‖ ≤ 8 * s) :
    0 < d.hess (fun q => g.inner q) (φ.symm x) ∧
      NearAngular θ (φ (φ.symm x))
        (mfderiv (𝓡 2) (𝓡 2) φ (φ.symm x) (d.Y (φ.symm x))) := by
  have hxt : x ∈ φ.target := closedBall_subset_target hd hx
  have hsrc : φ.symm x ∈ d.coord.source := closedDisk_subset_source _ (by
    rw [closedDisk_eq hd]
    exact mem_image_of_mem _ hx)
  have hinv : φ (φ.symm x) = x := φ.right_inv hxt
  have hsm := isSmoothSym_met g
  have hξ0 : phaseC α 1 c x ≠ 0 := by
    intro h0
    rw [phaseC_one] at h0
    exact h4 (by ext i; exact congrFun h0 i)
  have hξ : ∀ i, |phaseC α 1 c x i| ≤ s₀ := by
    intro i
    rw [phaseC_one]
    exact ((abs_coord_le _ i).trans h5).trans hss
  obtain ⟨k1, k2⟩ := hess x (by linarith) _ hξ hξ0
  constructor
  · refine hess_phase_pos hd hφ hsrc hsm.1 (contDiffAt_rd hsm hφ (by rwa [hinv])) ?_ ?_
    · rwa [hinv]
    · rwa [hinv]
  · have h6 := (CoordDisk.dxL_Y d hsrc).1
    rw [dxL_phase hd hφ hsrc, hinv, phaseC_one] at h6
    rw [hinv]
    refine nearAngular_of_ker (ℓ := α - c) (h3.trans (mul_le_mul_of_nonneg_left h1.le hθ.le)) ?_
    have h7 : x + (α - c) = α + (x - c) := by abel
    rw [h7]
    exact h6

end Main

end AnnulusDisks

open AnnulusDisks in
/-- The fixed disks in a small annulus around a centre, from general position. -/
theorem annulusDisks (hgen : GenericPosition.{u}) : AnnulusDisks.{u} := by
  intro M _ _ _ _ _ g φ p R a θ hN ha haR hθ
  have hφ := hN.mem
  have h0t : (0 : E 2) ∈ φ.target := hN.closedBall_subset (mem_closedBall_self hN.pos.le)
  have hG0 : rd (fun q => g.inner q) φ 0 = oneB := by
    ext i j
    have h1 := congrFun (congrFun hN.mat.center i) j
    exact h1.trans (Matrix.one_apply)
  obtain ⟨s₀, hs₀, hess⟩ := exists_hess_radius (contDiffAt_rd (isSmoothSym_met g) hφ h0t) hG0
  obtain ⟨s, hs, hsa, hss⟩ : ∃ s : ℝ, 0 < s ∧ 4 * s < a ∧ 8 * s ≤ s₀ :=
    ⟨min (a / 5) (s₀ / 8), by positivity, by linarith [min_le_left (a / 5) (s₀ / 8)],
      by linarith [min_le_right (a / 5) (s₀ / 8)]⟩
  obtain ⟨η, hη, hη1, hηθ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 4 * η ≤ θ :=
    ⟨min 1 (θ / 4), by positivity, min_le_left _ _, by linarith [min_le_right 1 (θ / 4)]⟩
  have hsub : closedBall 0 (4 * s) ⊆ φ.target :=
    (closedBall_subset_closedBall (by linarith)).trans hN.closedBall_subset
  obtain ⟨N, c, α, β, ρ, d, hP, hF, hd, hcov⟩ := exists_list hgen hφ hs hη hη1 hsub
  choose b hb1 hb2 hb3 using fun i =>
    exists_bump hφ (hd i).1 (closedBall_subset_target (hd i).2.1)
  obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4, hψ5⟩ := exists_radial hφ hs hsub
  have hUt : {x : E 2 | 2 * s < ‖x‖ ∧ ‖x‖ < 3 * s} ⊆ φ.target := fun x hx =>
    hsub (by rw [mem_closedBall_zero_iff]; linarith [hx.2])
  refine ⟨s, 4 * s, N, d, b, ψ, φ.symm '' {x | 2 * s < ‖x‖ ∧ ‖x‖ < 3 * s}, hs, by linarith, hsa,
    ⟨hP, hF, hb1, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, hψ1, hψ2, hψ3, hψ4, hψ5⟩
  · intro i q hq
    rw [carrier_eq (hd i).2.1] at hq
    exact hb2 i q hq
  · intro i q hq
    rw [carrier_eq (hd i).2.1] at hq
    exact hb3 i q hq
  · rintro _ ⟨x, hx, rfl⟩ T hT
    obtain ⟨j, hj1, hj2⟩ := hcov x hx.1.le hx.2.le
    exact spanning_at hφ (fun i => (hd i).2.1) hj1 hj2 T hT
  · intro i
    rw [closedDisk_eq (hd i).2.1]
    exact image_mono fun x hx => ⟨((hd i).2.2 x hx).1, ((hd i).2.2 x hx).2.1⟩
  · intro i q hq
    rw [closedDisk_eq (hd i).2.1] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    obtain ⟨k1, k2, k3, k4, k5⟩ := (hd i).2.2 x hx
    exact hess_and_field hφ (hd i).2.1 hss hs hθ hess hx k1 k2
      (k3.trans (mul_le_mul_of_nonneg_right hηθ hs.le)) k4 k5
  · exact φ.symm.isOpen_image_of_subset_source ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)) hUt
  · exact image_mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

end SurfaceEmbedding
