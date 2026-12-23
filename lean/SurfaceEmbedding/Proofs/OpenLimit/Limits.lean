-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# Smooth limits of sequences with fast decreasing increments, and limits of embeddings

If on an open set the increments of a sequence of smooth maps, with all derivatives up to any
fixed order, are eventually below a geometric sequence, then the limit is smooth and the
derivatives converge. A continuous map that separates every point from the complement of each ball
around it, by a positive distance, is an embedding.
-/

namespace SurfaceEmbedding.OpenLimit

open Set Topology Filter
open scoped ContDiff

section Smooth

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set (E 2)} {u : ℕ → E 2 → V}
  {v : E 2 → V}

/-- The increments decrease geometrically on `U`, in each order from some index on. -/
def Fast (U : Set (E 2)) (u : ℕ → E 2 → V) : Prop :=
  ∀ m : ℕ, ∃ J : ℕ, ∀ j ≥ J, ∀ x ∈ U,
    ‖iteratedFDeriv ℝ m (fun y => u (j + 1) y - u j y) x‖ ≤ (1 / 2) ^ j

lemma Fast.fderiv (hU : IsOpen U) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) U) (h : Fast U u) :
    Fast U fun j => fderiv ℝ (u j) := by
  intro m
  obtain ⟨J, hJ⟩ := h (m + 1)
  refine ⟨J, fun j hj x hx => ?_⟩
  have hd : ∀ i, ∀ y ∈ U, DifferentiableAt ℝ (u i) y := fun i y hy =>
    ((hu i).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have h1 : (fun y => _root_.fderiv ℝ (u (j + 1)) y - _root_.fderiv ℝ (u j) y) =ᶠ[𝓝 x]
      _root_.fderiv ℝ (fun y => u (j + 1) y - u j y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (fderiv_fun_sub (hd _ y hy) (hd _ y hy)).symm
  rw [(h1.iteratedFDeriv ℝ m).eq_of_nhds, norm_iteratedFDeriv_fderiv]
  exact hJ j hj x hx

omit [NormedSpace ℝ V] in
/-- The distance to the limit is below twice the geometric sequence. -/
lemma dist_limit_le {x : E 2} {J : ℕ} (h : ∀ j ≥ J, ‖u (j + 1) x - u j x‖ ≤ (1 / 2) ^ j)
    (hv : Tendsto (fun j => u j x) atTop (𝓝 (v x))) {j : ℕ} (hj : J ≤ j) :
    dist (u j x) (v x) ≤ 2 * (1 / 2) ^ j := by
  have h1 : Tendsto (fun t => u (j + t) x) atTop (𝓝 (v x)) := by
    simpa only [add_comm j] using (tendsto_add_atTop_iff_nat j).2 hv
  refine dist_le_of_le_geometric_two_of_tendsto₀ (f := fun t => u (j + t) x)
    (C := 2 * (1 / 2) ^ j) (fun t => ?_) h1
  rw [dist_comm, dist_eq_norm]
  refine (h (j + t) (hj.trans (Nat.le_add_right j t))).trans_eq ?_
  rw [pow_add, one_div, inv_pow, inv_pow]
  field_simp

lemma Fast.step (h : Fast U u) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ x ∈ U, ‖u (j + 1) x - u j x‖ ≤ (1 / 2) ^ j := by
  obtain ⟨J, hJ⟩ := h 0
  exact ⟨J, fun j hj x hx => by simpa only [norm_iteratedFDeriv_zero] using hJ j hj x hx⟩

lemma Fast.exists_limit [CompleteSpace V] (h : Fast U u) :
    ∃ v : E 2 → V, ∀ x ∈ U, Tendsto (fun j => u j x) atTop (𝓝 (v x)) := by
  obtain ⟨J, hJ⟩ := h.step
  have h1 : ∀ x ∈ U, ∃ y, Tendsto (fun j => u j x) atTop (𝓝 y) := fun x hx => by
    have h2 : CauchySeq fun t => u (t + J) x := by
      refine cauchySeq_of_le_geometric_two (C := 2 * (1 / 2) ^ J) fun t => ?_
      rw [dist_comm, dist_eq_norm, add_right_comm]
      refine (hJ (t + J) (Nat.le_add_left J t) x hx).trans_eq ?_
      rw [pow_add, one_div, inv_pow, inv_pow]
      field_simp
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h2
    exact ⟨y, (tendsto_add_atTop_iff_nat (f := fun j => u j x) J).1 hy⟩
  choose! v hv using h1
  exact ⟨v, hv⟩

lemma Fast.tendstoUniformlyOn (h : Fast U u)
    (hv : ∀ x ∈ U, Tendsto (fun j => u j x) atTop (𝓝 (v x))) : TendstoUniformlyOn u v atTop U := by
  obtain ⟨J, hJ⟩ := h.step
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 : Tendsto (fun j : ℕ => 2 * (1 / 2 : ℝ) ^ j) atTop (𝓝 (2 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hε), eventually_ge_atTop J] with j h2 h3 x hx
  rw [dist_comm]
  exact (dist_limit_le (fun i hi => hJ i hi x hx) (hv x hx) h3).trans_lt h2

/-- The derivative of the limit is the limit of the derivatives. -/
lemma Fast.exists_hasFDerivAt [CompleteSpace V] (hU : IsOpen U) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) U)
    (h : Fast U u) (hv : ∀ x ∈ U, Tendsto (fun j => u j x) atTop (𝓝 (v x))) :
    ∀ x ∈ U, DifferentiableAt ℝ v x ∧
      Tendsto (fun j => _root_.fderiv ℝ (u j) x) atTop (𝓝 (_root_.fderiv ℝ v x)) := by
  have h1 := h.fderiv hU hu
  obtain ⟨v', hv'⟩ := h1.exists_limit
  intro x hx
  have h2 : HasFDerivAt v (v' x) x := hasFDerivAt_of_tendstoUniformlyOn hU
    (h1.tendstoUniformlyOn hv') (fun j y hy =>
      (((hu j).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt) hv hx
  exact ⟨h2.differentiableAt, by rw [h2.fderiv]; exact hv' x hx⟩

/-- The limit is `m` times continuously differentiable for every `m`. -/
lemma contDiffOn_limit_nat (hU : IsOpen U) (m : ℕ) : ∀ {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {u : ℕ → E 2 → V} {v : E 2 → V},
    (∀ j, ContDiffOn ℝ ∞ (u j) U) → Fast U u →
    (∀ x ∈ U, Tendsto (fun j => u j x) atTop (𝓝 (v x))) → ContDiffOn ℝ m v U := by
  induction m with
  | zero =>
    intro V _ _ _ u v hu h hv
    exact contDiffOn_zero.2 ((h.tendstoUniformlyOn hv).continuousOn
      (Frequently.of_forall fun j => (hu j).continuousOn))
  | succ m ih =>
    intro V _ _ _ u v hu h hv
    have h1 := h.exists_hasFDerivAt hU hu hv
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (h1 x hx).1.differentiableWithinAt, fun h2 => ?_, ?_⟩
    · exact absurd h2 (by simp)
    · exact ih (fun j => (hu j).fderiv_of_isOpen hU (by simp)) (h.fderiv hU hu)
        fun x hx => (h1 x hx).2

/-- The limit is smooth. -/
theorem contDiffOn_limit [CompleteSpace V] (hU : IsOpen U) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) U)
    (h : Fast U u) (hv : ∀ x ∈ U, Tendsto (fun j => u j x) atTop (𝓝 (v x))) : ContDiffOn ℝ ∞ v U :=
  contDiffOn_infty.2 fun m => contDiffOn_limit_nat hU m hu h hv

end Smooth

section Embedding

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- For an embedding, points at distance at least `r` from a point of a compact set have images at a
positive distance. -/
theorem exists_separation {L : X → Y} (hL : IsEmbedding L) {K : Set X} (hK : IsCompact K) {r : ℝ}
    (hr : 0 < r) : ∃ c > 0, ∀ p ∈ K, ∀ q, r ≤ dist p q → c ≤ dist (L p) (L q) := by
  refine hK.induction_on
    (p := fun S => ∃ c > 0, ∀ p ∈ S, ∀ q, r ≤ dist p q → c ≤ dist (L p) (L q)) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun p hp => absurd hp (notMem_empty p)⟩
  · rintro s t hst ⟨c, hc, h⟩
    exact ⟨c, hc, fun p hp => h p (hst hp)⟩
  · rintro s t ⟨c, hc, h⟩ ⟨c', hc', h'⟩
    refine ⟨min c c', lt_min hc hc', fun p hp q hq => ?_⟩
    rcases hp with hp | hp
    · exact (min_le_left _ _).trans (h p hp q hq)
    · exact (min_le_right _ _).trans (h' p hp q hq)
  · intro p _
    have h1 : Metric.ball p (r / 2) ∈ comap L (𝓝 (L p)) := by
      rw [← hL.isInducing.nhds_eq_comap]
      exact Metric.ball_mem_nhds p (half_pos hr)
    obtain ⟨δ, hδ, h2⟩ := (Metric.nhds_basis_ball.comap L).mem_iff.1 h1
    have h3 : ∀ᶠ y in 𝓝 p, dist (L y) (L p) < δ / 2 :=
      Metric.tendsto_nhds.1 hL.continuous.continuousAt _ (half_pos hδ)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (h3.and (Metric.ball_mem_nhds p (half_pos hr))), δ / 2,
      half_pos hδ, ?_⟩
    rintro y ⟨hy, hy'⟩ q hq
    by_contra hlt
    push Not at hlt
    have h4 : dist (L q) (L p) < δ := by
      have := dist_triangle (L q) (L y) (L p)
      rw [dist_comm (L q) (L y)] at this
      linarith
    have h5 : dist q p < r / 2 := h2 h4
    have h6 : dist y p < r / 2 := hy'
    have h7 := dist_triangle y p q
    rw [dist_comm p q] at h7
    linarith

/-- A continuous map that separates points from complements of balls is an embedding. -/
theorem isEmbedding_of_separation {L : X → Y} (hc : Continuous L)
    (h : ∀ p, ∀ r > 0, ∃ c > 0, ∀ q, r ≤ dist p q → c ≤ dist (L p) (L q)) : IsEmbedding L := by
  refine ⟨isInducing_iff_nhds.2 fun p => le_antisymm (hc.tendsto p).le_comap ?_, fun p q hpq => ?_⟩
  · intro S hS
    obtain ⟨r, hr, h1⟩ := Metric.mem_nhds_iff.1 hS
    obtain ⟨c, hc0, h2⟩ := h p r hr
    refine (Metric.nhds_basis_ball.comap L).mem_iff.2 ⟨c, hc0, fun q hq => h1 ?_⟩
    by_contra hcon
    have h3 : r ≤ dist p q := by
      rw [dist_comm]
      exact not_lt.1 hcon
    have h4 : dist (L q) (L p) < c := hq
    rw [dist_comm] at h4
    exact absurd (h2 q h3) (not_le.2 h4)
  · by_contra hne
    obtain ⟨c, hc0, h2⟩ := h p (dist p q) (dist_pos.2 hne)
    have h3 := h2 q le_rfl
    rw [hpq, dist_self] at h3
    exact absurd h3 (not_le.2 hc0)

/-- The limit of a fast sequence of maps, where `c j` separates the points of the compact set `K j`
from the points at distance at least `1 / (j + 1)`, is an embedding. -/
theorem isEmbedding_limit {L : ℕ → X → Y} {L' : X → Y} (hc : Continuous L') {K : ℕ → Set X}
    (hK : ∀ p, ∃ i, ∀ j ≥ i, p ∈ K j) {c : ℕ → ℝ} (h0 : ∀ j, 0 < c j)
    (hsep : ∀ j, ∀ p ∈ K j, ∀ q, 1 / ((j : ℝ) + 1) ≤ dist p q → c j ≤ dist (L j p) (L j q))
    (hd : ∀ j p, dist (L j p) (L' p) ≤ c j / 4) : IsEmbedding L' := by
  refine isEmbedding_of_separation hc fun p r hr => ?_
  obtain ⟨i, hi⟩ := hK p
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  set j := max i m
  have h1 : 1 / ((j : ℝ) + 1) ≤ r := by
    refine le_trans ?_ hm.le
    have h2 : (m : ℝ) ≤ j := by exact_mod_cast le_max_right i m
    gcongr
  refine ⟨c j / 2, half_pos (h0 j), fun q hq => ?_⟩
  have h3 := hsep j p (hi j (le_max_left i m)) q (h1.trans hq)
  have h4 := hd j p
  have h5 := hd j q
  have h6 := dist_triangle4 (L j p) (L' p) (L' q) (L j q)
  rw [dist_comm (L' q) (L j q)] at h6
  linarith

end Embedding

end SurfaceEmbedding.OpenLimit
