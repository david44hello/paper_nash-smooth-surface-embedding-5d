-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Null
public import SurfaceEmbedding.Proofs.Decomposition.Operator

@[expose] public section

/-!
# Generic radii and linear parts

First all radii are chosen, one after the other, so that the circles are transverse without triple
points. Then the linear parts are chosen so that the phases have finitely many critical points on all
circles and no two phases are parallel at a crossing of two circles.
-/

namespace SurfaceEmbedding.Decomposition

open Set Topology Filter Metric Manifold MeasureTheory
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

section Choice

/-- A small change of the radius avoids a null set of squared radii. -/
lemma exists_radius {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) {B : Set ℝ} (hB : volume B = 0) :
    ∃ σ, 0 < σ ∧ σ < ε ∧ (R + σ) ^ 2 ∉ B := by
  have h1 : 0 < volume (Ioo (R ^ 2) ((R + ε) ^ 2)) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    nlinarith
  have h2 : volume (Ioo (R ^ 2) ((R + ε) ^ 2) \ B) ≠ 0 := by
    rw [measure_sdiff_null hB]
    exact h1.ne'
  obtain ⟨τ, ⟨hτ1, hτ2⟩, hτ3⟩ := nonempty_of_measure_ne_zero h2
  have hτ0 : 0 ≤ τ := (sq_nonneg R).trans hτ1.le
  refine ⟨√τ - R, ?_, ?_, ?_⟩
  · exact sub_pos.2 (Real.lt_sqrt_of_sq_lt hτ1)
  · rw [sub_lt_iff_lt_add']
    exact (Real.sqrt_lt' (by positivity)).2 hτ2
  · rwa [add_sub_cancel, Real.sq_sqrt hτ0]

/-- A small linear part avoids a null set. -/
lemma exists_linear {ε : ℝ} (hε : 0 < ε) {B : Set (E 2)} (hB : volume B = 0) :
    ∃ a, ‖a‖ < ε ∧ a ∉ B := by
  have h2 : volume (ball (0 : E 2) ε \ B) ≠ 0 := by
    rw [measure_sdiff_null hB]
    exact (measure_ball_pos volume _ hε).ne'
  obtain ⟨a, ha, ha'⟩ := nonempty_of_measure_ne_zero h2
  exact ⟨a, by simpa using ha, ha'⟩

end Choice

section DiskFacts

lemma CoordDisk.dxL_Y (d : CoordDisk M) {p : M} (hp : p ∈ d.coord.source) :
    (d.dxL p : E 2 →L[ℝ] ℝ) (d.Y p) = 0 ∧ d.Y p ≠ 0 := by
  have hx := d.coord.map_source hp
  have hm := mdifferentiable_of_mem d.coord_mem
  have h1 : ∀ x ∈ d.coord.target, ∀ q, d.coord.symm x = q →
      (mfderiv (𝓡 2) (𝓡 2) d.coord q (mfderiv (𝓡 2) (𝓡 2) d.coord.symm x (e 1) : E 2) : E 2) =
        e 1 := by
    rintro x hx _ rfl
    exact congrArg (fun L => L (e 1)) (hm.comp_symm_deriv hx)
  have h2 := h1 _ hx p (d.coord.left_inv hp)
  constructor
  · refine (congrArg (fun v : E 2 => v 0) h2).trans ?_
    simp [e]
  · intro h0
    have h3 : (e 1 : E 2) = 0 := by
      refine h2.symm.trans ?_
      refine (congrArg (fun v : E 2 => (mfderiv (𝓡 2) (𝓡 2) d.coord p v : E 2)) h0).trans ?_
      exact map_zero (mfderiv (𝓡 2) (𝓡 2) d.coord p)
    simpa [e] using congrArg (fun v : E 2 => v 1) h3

lemma cross_swap (ξ η : Cov) : cross ξ η = -cross η ξ := by
  rw [cross, cross]
  ring

omit [IsManifold (𝓡 2) ∞ M] in
lemma dρ_eq (d : CoordDisk M) (p : M) (v : E 2) : d.dρ p v = 0 ↔
    inner ℝ (d.round p - d.center) (mfderiv (𝓡 2) (𝓡 2) d.round p v : E 2) = 0 := by
  rw [CoordDisk.dρ, mul_eq_zero]
  exact or_iff_right two_ne_zero

end DiskFacts

namespace Tri

variable {t t' : Tri M} {ρ : ℝ}

lemma cov_ne_zero {r : Fin 3} {a : E 2} (ha : ‖a‖ < t.δ) {p : M} (hp : p ∈ t.big) :
    t.cov (t.α r + a) p ≠ 0 := by
  intro h
  have h1 := t.mem_big.1 hp
  have h2 : pullC (t.cov (t.α r + a) p) (invB (dB t.φ p)) = phaseC (t.α r + a) t.L t.c (t.φ p) := by
    rw [cov, pullC_pullC, mulB_invB (det2_dB_ne t.φ_mem h1.1), pullC_oneB]
  have h3 := phaseC_dot_pos (t.large' r ha) t.L_nonneg
    (closedBall_subset_closedBall (by linarith [t.δ_pos]) h1.2)
  rw [← h2, h] at h3
  simp [pullC] at h3

/-- A critical point of a phase on a circle, in terms of the derivative along the circle. -/
lemma phD_eq_zero (h0 : 0 < ρ) (h1 : ρ ≤ t.R + t.δ) {s : ℝ} (hs : t.pt ρ s ∈ t'.φ.source) {β : E 2}
    {v : E 2} (hv0 : v ≠ 0)
    (hv : inner ℝ (t.φ (t.pt ρ s) - t.c) (mfderiv (𝓡 2) (𝓡 2) t.φ (t.pt ρ s) v : E 2) = 0)
    (hx : ∑ i, t'.cov β (t.pt ρ s) i * v i = 0) : t.phD t' ρ β s = 0 := by
  obtain ⟨κ, hκ⟩ := exists_tangent (v := v) h0 h1 hs hv
  have h2 := mfderiv_injective (v := v) t'.φ_mem hs hv0
  have h5 := lin_apply (mfderiv (𝓡 2) (𝓡 2) t'.φ (t.pt ρ s)) v
  obtain ⟨V, hV⟩ : ∃ V : E 2, V = mfderiv (𝓡 2) (𝓡 2) t'.φ (t.pt ρ s) v := ⟨_, rfl⟩
  have hκ' : V = κ • deriv (t.crv t' ρ) s := hV.trans hκ
  have h3 : κ ≠ 0 := by
    rintro rfl
    exact h2 (hκ.trans (zero_smul ℝ _))
  have h6 : ∀ b, V b = ∑ a, dB t'.φ (t.pt ρ s) b a * v a := fun b => by
    rw [hV]
    exact h5 b
  have h4 : ∑ i, t'.cov β (t.pt ρ s) i * v i =
      ∑ b, phaseC β t'.L t'.c (t'.φ (t.pt ρ s)) b * V b := by
    simp only [h6, cov, pullC, Fin.sum_univ_two]
    ring
  rw [h4, hκ'] at hx
  have h7 : κ * t.phD t' ρ β s = 0 := by
    rw [← hx, phD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul]
    change _ = phaseC β t'.L t'.c (t.crv t' ρ s) b * _
    ring
  exact (mul_eq_zero.1 h7).resolve_left h3

/-- A phase has finitely many critical points on a circle within its closed disk. -/
lemma finite_critical_disk [T2Space M] (h0 : 0 < ρ) (h1 : ρ ≤ t.R + t.δ) {β a : E 2}
    (ha : a ∉ t.badLin t' ρ β) : {p ∈ t.circ ρ ∩ t'.big | ∃ v : E 2, v ≠ 0 ∧
      inner ℝ (t.φ p - t.c) (mfderiv (𝓡 2) (𝓡 2) t.φ p v : E 2) = 0 ∧
        ∑ i, t'.cov (β + a) p i * v i = 0}.Finite := by
  refine (finite_critical h0 h1 ha t'.isCompact_big t'.big_subset).subset ?_
  rintro p ⟨⟨hp, hp'⟩, v, hv0, hv, hx⟩
  obtain ⟨s, hs, rfl⟩ := exists_pt hp
  exact ⟨s, ⟨hs, hp', phD_eq_zero h0 h1 (t'.big_subset hp') hv0 hv hx⟩, rfl⟩

end Tri

namespace Sys

variable {ι : Type*} (S : Sys M ι)

/-- The radius of a member. -/
noncomputable def rad (σ : ι → ℝ) (i : ι) : ℝ := (S.tri i).R + σ i

/-- The circle of a member. -/
def ci (σ : ι → ℝ) (i : ι) : Set M := (S.tri i).circ (S.rad σ i)

variable [Countable ι] [T2Space M]

/-- Generic radii: the circles are transverse without triple points. -/
theorem exists_radii {ε : ι → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ (S.tri i).δ) :
    ∃ σ : ι → ℝ, (∀ i, 0 < σ i ∧ σ i < ε i) ∧
      (∀ i j, i ≠ j → (S.tri i).Reg (S.rad σ i) (S.tri j) (S.rad σ j) ∨
        (S.tri j).Reg (S.rad σ j) (S.tri i) (S.rad σ i)) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → S.ci σ i ∩ S.ci σ j ∩ S.ci σ k = ∅ := by
  obtain ⟨n, hn⟩ := exists_injective_nat ι
  let P : ι → (ι → ℝ) → ℝ → Prop := fun i σ x => (0 < x ∧ x < ε i) ∧
    (∀ j, n j < n i → 0 < S.rad σ j → S.rad σ j ≤ (S.tri j).R + (S.tri j).δ →
      ((S.tri i).R + x) ^ 2 ∉ (S.tri j).critVals (S.tri i) (S.rad σ j)) ∧
    ∀ j k, n j < n i → n k < n i → (S.ci σ j ∩ S.ci σ k).Finite → ∀ p ∈ S.ci σ j ∩ S.ci σ k,
      ((S.tri i).R + x) ^ 2 ≠ ‖(S.tri i).φ p - (S.tri i).c‖ ^ 2
  obtain ⟨σ, hσ⟩ := exists_seq_choice n P (by
      rintro i σ σ' x h ⟨h1, h2, h3⟩
      have hr : ∀ j, n j < n i → S.rad σ j = S.rad σ' j := fun j hj => by rw [rad, rad, h j hj]
      have hc : ∀ j, n j < n i → S.ci σ j = S.ci σ' j := fun j hj => by rw [ci, ci, hr j hj]
      refine ⟨h1, fun j hj => ?_, fun j k hj hk => ?_⟩
      · rw [← hr j hj]
        exact h2 j hj
      · rw [← hc j hj, ← hc k hk]
        exact h3 j k hj hk) (by
      intro i σ
      have hB : volume ((⋃ j ∈ {j | n j < n i ∧ 0 < S.rad σ j ∧
          S.rad σ j ≤ (S.tri j).R + (S.tri j).δ}, (S.tri j).critVals (S.tri i) (S.rad σ j)) ∪
          ⋃ q ∈ {q : ι × ι | (S.ci σ q.1 ∩ S.ci σ q.2).Finite},
            (fun p => ‖(S.tri i).φ p - (S.tri i).c‖ ^ 2) '' (S.ci σ q.1 ∩ S.ci σ q.2)) = 0 := by
        refine measure_union_null ?_ ?_
        · refine (measure_biUnion_null_iff (to_countable _)).2 fun j hj => ?_
          exact Tri.volume_critVals hj.2.1.le hj.2.2
        · refine (measure_biUnion_null_iff (to_countable _)).2 fun q hq => ?_
          exact ((show (S.ci σ q.1 ∩ S.ci σ q.2).Finite from hq).image _).measure_zero _
      obtain ⟨x, h1, h2, h3⟩ := exists_radius (S.tri i).R_pos (hε i).1 hB
      rw [mem_union, not_or] at h3
      refine ⟨x, ⟨h1, h2⟩, fun j hj hp hd hmem => h3.1 ?_, fun j k hj hk hf p hp heq => h3.2 ?_⟩
      · exact mem_biUnion (x := j) ⟨hj, hp, hd⟩ hmem
      · exact mem_biUnion (x := (j, k)) hf ⟨p, hp, heq.symm⟩)
  have hpos : ∀ i, 0 < S.rad σ i := fun i => add_pos (S.tri i).R_pos (hσ i).1.1
  have hle : ∀ i, S.rad σ i ≤ (S.tri i).R + (S.tri i).δ := fun i =>
    add_le_add_right ((hσ i).1.2.le.trans (hε i).2) _
  have hreg : ∀ i j, n j < n i → (S.tri j).Reg (S.rad σ j) (S.tri i) (S.rad σ i) := fun i j hij =>
    Tri.reg_of_notMem (hle i) ((hσ i).2.1 j hij (hpos j) (hle j))
  have hfin : ∀ i j, i ≠ j → (S.ci σ i ∩ S.ci σ j).Finite := by
    intro i j hij
    rcases lt_or_gt_of_ne (hn.ne hij) with h | h
    · exact (hreg j i h).finite (hpos i) (hle i) (hle j)
    · rw [inter_comm]
      exact (hreg i j h).finite (hpos j) (hle j) (hle i)
  -- the last of three members does not meet the crossings of the other two
  have hlast : ∀ i j k, i ≠ j → n i < n k → n j < n k →
      ∀ p, p ∈ S.ci σ i → p ∈ S.ci σ j → p ∉ S.ci σ k := by
    intro i j k hij hik hjk p hi hj hk
    exact (hσ k).2.2 i j hik hjk (hfin i j hij) p ⟨hi, hj⟩
      (congrArg (· ^ 2) ((Tri.mem_circ (hle k)).1 hk).2).symm
  refine ⟨σ, fun i => (hσ i).1, fun i j hij => ?_, fun i j k hij hik hjk => ?_⟩
  · rcases lt_or_gt_of_ne (hn.ne hij) with h | h
    · exact Or.inl (hreg j i h)
    · exact Or.inr (hreg i j h)
  · refine eq_empty_iff_forall_notMem.2 ?_
    rintro p ⟨⟨hi, hj⟩, hk⟩
    have h1 := hn.ne hij
    have h2 := hn.ne hik
    have h3 := hn.ne hjk
    rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;>
      rcases lt_or_gt_of_ne h3 with c | c
    · exact hlast i j k hij b c p hi hj hk
    · exact hlast i k j hik a c p hi hk hj
    · omega
    · exact hlast i k j hik a c p hi hk hj
    · exact hlast i j k hij b c p hi hj hk
    · omega
    · exact hlast j k i hjk a b p hj hk hi
    · exact hlast j k i hjk a b p hj hk hi

omit [T2Space M] in
/-- Generic linear parts for given circles and a countable set of points. -/
theorem exists_linear_parts {ε : ι → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ (S.tri i).δ) {ρ : ι → ℝ}
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ (S.tri i).R + (S.tri i).δ) {X : Set M} (hX : X.Countable) :
    ∃ a : ι → E 2, (∀ i, ‖a i‖ < ε i) ∧
      (∀ i j, a i ∉ (S.tri j).badLin (S.tri i) (ρ j) ((S.tri i).α (S.dir i))) ∧
      ∀ i j, i ≠ j → ∀ p ∈ X, p ∈ (S.tri i).big → p ∈ (S.tri j).big →
        cross (S.pc i (a i) p) (S.pc j (a j) p) ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_injective_nat ι
  let P : ι → (ι → E 2) → E 2 → Prop := fun i a x => ‖x‖ < ε i ∧
    (∀ j, x ∉ (S.tri j).badLin (S.tri i) (ρ j) ((S.tri i).α (S.dir i))) ∧
    ∀ j, n j < n i → ‖a j‖ < (S.tri j).δ → ∀ p ∈ X, p ∈ (S.tri j).big → p ∈ (S.tri i).big →
      cross (S.pc j (a j) p) (S.pc i x p) ≠ 0
  obtain ⟨a, ha⟩ := exists_seq_choice n P (by
      rintro i a a' x h ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun j hj => ?_⟩
      rw [← h j hj]
      exact h3 j hj) (by
      intro i a
      have hB : volume ((⋃ j, (S.tri j).badLin (S.tri i) (ρ j) ((S.tri i).α (S.dir i))) ∪
          ⋃ j ∈ {j | ‖a j‖ < (S.tri j).δ}, ⋃ p ∈ {p ∈ X | p ∈ (S.tri j).big ∧ p ∈ (S.tri i).big},
            {x : E 2 | cross (S.pc j (a j) p) (S.pc i x p) = 0}) = 0 := by
        refine measure_union_null ?_ ?_
        · exact measure_iUnion_null fun j => Tri.volume_badLin (hρ j).1 (hρ j).2 _
        · refine (measure_biUnion_null_iff (to_countable _)).2 fun j hj => ?_
          refine (measure_biUnion_null_iff (hX.mono fun p hp => hp.1)).2 fun p hp => ?_
          exact Tri.volume_parallel _ ((S.tri i).big_subset hp.2.2) (Tri.cov_ne_zero hj hp.2.1)
      obtain ⟨x, h1, h2⟩ := exists_linear (hε i).1 hB
      rw [mem_union, not_or] at h2
      refine ⟨x, h1, fun j hj => h2.1 (mem_iUnion.2 ⟨j, hj⟩), fun j _ hj p hp hp1 hp2 h => h2.2 ?_⟩
      exact mem_biUnion (x := j) hj (mem_biUnion (x := p) ⟨hp, hp1, hp2⟩ h))
  refine ⟨a, fun i => (ha i).1, fun i => (ha i).2.1, fun i j hij p hp hpi hpj => ?_⟩
  rcases lt_or_gt_of_ne (hn.ne hij) with h | h
  · exact (ha j).2.2 i h ((ha i).1.trans_le (hε i).2) p hp hpi hpj
  · rw [cross_swap, neg_ne_zero]
    exact (ha i).2.2 j h ((ha j).1.trans_le (hε j).2) p hp hpj hpi

end Sys

end SurfaceEmbedding.Decomposition
