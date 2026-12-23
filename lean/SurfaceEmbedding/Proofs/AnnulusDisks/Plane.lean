-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Core
public import SurfaceEmbedding.Proofs.Decomposition.Triple

@[expose] public section

/-!
# Phases close to `r² / 2` in the plane

The phases `|w|² / 2 + (c + ℓ)·w` with `w = x - c` have the differential `x + ℓ`. For small `ℓ` and small
`x` their Hessian is positive for each metric that is the identity at the centre. Three vectors
`c + t rot c` with different `t` are pairwise independent, with a margin.
-/

namespace SurfaceEmbedding.AnnulusDisks

open Set Topology Filter Metric Manifold Decomposition Paper
open scoped ContDiff Manifold

section Hessian

/-- A lower bound for the Hessian of a phase with small differential. -/
lemma hessF_pos_of_bounds {ξ : Cov} {G : Bil} {D : Fin 2 → Bil} {m K : ℝ} (hm : 0 < m)
    (hξ : ∀ i, |ξ i| ≤ m) (hξ2 : m ^ 2 ≤ ξ 0 ^ 2 + ξ 1 ^ 2) (hG : ∀ i j, |G i j| ≤ 2)
    (hdet : 1 / 2 ≤ det2 G) (hD : ∀ k i j, |D k i j| ≤ K) (hK : 96 * m * K < 1) :
    0 < hessF ξ 1 G D := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hD 0 0 0)
  set v : Fin 2 → ℝ := ![-ξ 1, ξ 0] with hv
  have hvm : ∀ i, |v i| ≤ m := by
    intro i
    fin_cases i
    · simpa [hv] using hξ 1
    · simpa [hv] using hξ 0
  have hT : ∀ i j k a b, |v i * v j * D k a b| ≤ m * m * K := by
    intro i j k a b
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hvm i) (hvm j) (abs_nonneg _) hm.le) (hD k a b) (abs_nonneg _)
      (by positivity)
  have hk : ∀ u, |koszul v D u| ≤ 6 * (m * m * K) := by
    intro u
    simp only [koszul, Fin.sum_univ_two]
    have h1 := fun i j => abs_le.1 (hT i j i j u)
    have h2 := fun i j => abs_le.1 (hT i j u i j)
    rw [abs_le]
    constructor
    · linarith [(h1 0 0).1, (h1 0 1).1, (h1 1 0).1, (h1 1 1).1, (h2 0 0).2, (h2 0 1).2,
        (h2 1 0).2, (h2 1 1).2]
    · linarith [(h1 0 0).2, (h1 0 1).2, (h1 1 0).2, (h1 1 1).2, (h2 0 0).1, (h2 0 1).1,
        (h2 1 0).1, (h2 1 1).1]
  have hl : ∀ a b c d, |-ξ 1 * G a b + ξ 0 * G c d| ≤ 4 * m := by
    intro a b c d
    have h1 : |-ξ 1 * G a b| ≤ m * 2 := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul (hξ 1) (hG a b) (abs_nonneg _) hm.le
    have h2 : |ξ 0 * G c d| ≤ m * 2 := by
      rw [abs_mul]
      exact mul_le_mul (hξ 0) (hG c d) (abs_nonneg _) hm.le
    linarith [abs_add_le (-ξ 1 * G a b) (ξ 0 * G c d)]
  have hp : ∀ u a b c d, |koszul v D u * (-ξ 1 * G a b + ξ 0 * G c d)| ≤
      6 * (m * m * K) * (4 * m) := by
    intro u a b c d
    rw [abs_mul]
    exact mul_le_mul (hk u) (hl a b c d) (abs_nonneg _) (by positivity)
  set N := koszul v D 0 * (-ξ 1 * G 0 1 + ξ 0 * G 1 1) -
      koszul v D 1 * (-ξ 1 * G 0 0 + ξ 0 * G 1 0) with hN
  have hN1 : |N| ≤ 48 * (m * m * K) * m := by
    have h1 := abs_sub (koszul v D 0 * (-ξ 1 * G 0 1 + ξ 0 * G 1 1))
      (koszul v D 1 * (-ξ 1 * G 0 0 + ξ 0 * G 1 0))
    have h2 := hp 0 0 1 1 1
    have h3 := hp 1 0 0 1 0
    rw [← hN] at h1
    linarith
  have hdet0 : 0 < det2 G := by linarith
  have hq : N / det2 G ≤ 2 * |N| := by
    rw [div_le_iff₀ hdet0]
    nlinarith [le_abs_self N, abs_nonneg N]
  have hfin : 0 < m ^ 2 * (1 - 96 * m * K) := mul_pos (by positivity) (by linarith)
  change 0 < 1 * (ξ 0 ^ 2 + ξ 1 ^ 2) - N / det2 G
  nlinarith

/-- Near the centre of a metric that is the identity there, every small covector gives a positive
Hessian. -/
lemma exists_hess_radius {G : E 2 → Bil} (hG : ContDiffAt ℝ ∞ G 0) (h0 : G 0 = oneB) :
    ∃ s₀ > 0, ∀ x : E 2, ‖x‖ < s₀ → ∀ ξ : Cov, (∀ i, |ξ i| ≤ s₀) → ξ ≠ 0 →
      det2 (G x) ≠ 0 ∧ 0 < hessF ξ 1 (G x) (pdB G x) := by
  have hc : ContinuousAt (pdB G) 0 := continuousAt_pi.2 fun k =>
    (hG.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const
  set K : ℝ := ‖pdB G 0‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have h1 : ‖G 0‖ < 2 := by
    rw [h0]
    refine lt_of_le_of_lt (b := 1) ?_ one_lt_two
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    unfold oneB
    split_ifs <;> simp
  have h2 : (1 / 2 : ℝ) < det2 (G 0) := by
    rw [h0, det2_oneB]
    norm_num
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hc.norm.eventually_lt continuousAt_const (lt_add_one ‖pdB G 0‖)).and
      ((hG.continuousAt.norm.eventually_lt continuousAt_const h1).and
        (continuousAt_const.eventually_lt (continuousAt_det2 hG.continuousAt) h2)))
  refine ⟨min r (1 / (100 * K)), by positivity, fun x hx ξ hξ hξ0 => ?_⟩
  obtain ⟨k1, k2, k3⟩ := hball x (by simpa using hx.trans_le (min_le_left _ _))
  refine ⟨by linarith, ?_⟩
  have hm0 : 0 < max |ξ 0| |ξ 1| := by
    by_contra h
    have h3 := not_lt.1 h
    refine hξ0 (funext fun i => abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _)))
    fin_cases i
    · exact (le_max_left _ _).trans h3
    · exact (le_max_right _ _).trans h3
  have hentry : ∀ (H : Bil) i j, |H i j| ≤ ‖H‖ := fun H i j =>
    (norm_le_pi_norm (H i) j).trans (norm_le_pi_norm H i)
  refine hessF_pos_of_bounds (m := max |ξ 0| |ξ 1|) (K := K) hm0 ?_ ?_
    (fun i j => (hentry _ i j).trans k2.le) k3.le
    (fun k i j => ((hentry _ i j).trans (norm_le_pi_norm (pdB G x) k)).trans k1.le) ?_
  · intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · rcases max_choice |ξ 0| |ξ 1| with h | h <;> rw [h, sq_abs]
    · nlinarith [sq_nonneg (ξ 1)]
    · nlinarith [sq_nonneg (ξ 0)]
  · have h3 : max |ξ 0| |ξ 1| ≤ 1 / (100 * K) :=
      (max_le (hξ 0) (hξ 1)).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith

end Hessian

section Vectors

lemma sq_norm (u : E 2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma abs_coord_le (u : E 2) (i : Fin 2) : |u i| ≤ ‖u‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [sq_norm]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg (u 1))
  · exact le_add_of_nonneg_left (sq_nonneg (u 0))

/-- The determinant of two vectors. -/
noncomputable def crossE (u v : E 2) : ℝ := u 0 * v 1 - u 1 * v 0

lemma abs_crossE_le (u v : E 2) : |crossE u v| ≤ ‖u‖ * ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_norm, sq_norm, crossE]
  nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1)]

/-- The three linear parts at a centre `c`. -/
noncomputable def lin (η : ℝ) (c : E 2) (r : Fin 3) : E 2 := c + (![0, η, -η] : Fin 3 → ℝ) r • rot c

variable {η s : ℝ} {c c' α' x : E 2} {r r' : Fin 3}

lemma norm_rot (c : E 2) : ‖rot c‖ = ‖c‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [sq_norm, sq_norm]
  simp [rot]
  ring

lemma abs_coeff_le (hη : 0 < η) (r : Fin 3) : |(![0, η, -η] : Fin 3 → ℝ) r| ≤ η := by
  fin_cases r
  · simpa using hη.le
  · simp [abs_of_pos hη]
  · simp [abs_of_pos hη]

lemma norm_lin_sub (hη : 0 < η) : ‖lin η c r - c‖ ≤ η * ‖c‖ := by
  rw [lin, add_sub_cancel_left, norm_smul, norm_rot, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_coeff_le hη r) (norm_nonneg _)

lemma le_norm_lin : ‖c‖ ≤ ‖lin η c r‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq_norm, sq_norm]
  simp only [lin, rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  nlinarith [mul_nonneg (sq_nonneg ((![0, η, -η] : Fin 3 → ℝ) r))
    (add_nonneg (sq_nonneg (c 0)) (sq_nonneg (c 1)))]

lemma norm_lin_le (hη : 0 < η) (hη1 : η ≤ 1) : ‖lin η c r‖ ≤ 2 * ‖c‖ := by
  have h1 := norm_lin_sub (c := c) (r := r) hη
  have h2 := norm_le_insert' (lin η c r) c
  nlinarith [norm_nonneg c]

lemma crossE_lin : crossE (lin η c r) (lin η c r') =
    ((![0, η, -η] : Fin 3 → ℝ) r' - (![0, η, -η] : Fin 3 → ℝ) r) * ‖c‖ ^ 2 := by
  rw [sq_norm]
  simp only [crossE, lin, rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

lemma le_abs_crossE_lin (hη : 0 < η) (hr : r ≠ r') :
    η * ‖c‖ ^ 2 ≤ |crossE (lin η c r) (lin η c r')| := by
  rw [crossE_lin, abs_mul, abs_of_nonneg (sq_nonneg ‖c‖)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  fin_cases r <;> fin_cases r' <;> try exact absurd rfl hr
  all_goals simp
  all_goals first
    | exact (abs_of_pos hη).ge
    | (rw [le_abs]; first | (left; linarith) | (right; linarith))

/-- Small changes of the three linear parts keep them independent. -/
lemma crossE_ne_zero {u v : E 2} (hη : 0 < η) (hη1 : η ≤ 1) (hc : 0 < ‖c‖) (hr : r ≠ r')
    (hu : ‖u - lin η c r‖ ≤ η * ‖c‖ / 8) (hv : ‖v - lin η c r'‖ ≤ η * ‖c‖ / 8) :
    crossE u v ≠ 0 := by
  intro h0
  set l := lin η c r with hl
  set l' := lin η c r' with hl'
  have h1 : crossE l l' = -(crossE (u - l) l' + crossE l (v - l') + crossE (u - l) (v - l')) := by
    have h2 : crossE u v = crossE l l' + (crossE (u - l) l' + crossE l (v - l') +
        crossE (u - l) (v - l')) := by
      simp only [crossE, PiLp.sub_apply]
      ring
    linarith
  have k1 := (abs_crossE_le (u - l) l').trans
    (mul_le_mul hu (norm_lin_le hη hη1) (norm_nonneg _) (by positivity))
  have k2 := (abs_crossE_le l (v - l')).trans
    (mul_le_mul (norm_lin_le hη hη1) hv (norm_nonneg _) (by positivity))
  have k3 := (abs_crossE_le (u - l) (v - l')).trans
    (mul_le_mul hu hv (norm_nonneg _) (by positivity))
  have k4 := le_abs_crossE_lin (c := c) hη hr
  rw [← hl, ← hl', h1, abs_neg] at k4
  have k5 := abs_add_three (crossE (u - l) l') (crossE l (v - l')) (crossE (u - l) (v - l'))
  have k6 : 0 < η * ‖c‖ ^ 2 := by positivity
  have k7 : η * ‖c‖ / 8 * (η * ‖c‖ / 8) ≤ η * ‖c‖ ^ 2 / 64 := by
    have : η * (η * ‖c‖ ^ 2) ≤ 1 * (η * ‖c‖ ^ 2) := mul_le_mul_of_nonneg_right hη1 k6.le
    nlinarith
  nlinarith

/-- The estimates on one changed disk. -/
lemma phase_estimates (hs : 0 < s) (hη : 0 < η) (hη1 : η ≤ 1) (hc : 2 * s ≤ ‖c‖) (hc3 : ‖c‖ ≤ 3 * s)
    (hc' : ‖c' - c‖ ≤ η * s / 32) (hα : ‖α' - lin η c r‖ ≤ η * s / 32)
    (hx : ‖x - c'‖ ≤ η * s / 8 + η * s / 32) :
    ‖α' + (x - c') - lin η c r‖ ≤ η * ‖c‖ / 8 ∧ s < ‖x‖ ∧ ‖x‖ < 4 * s ∧ ‖α' - c'‖ ≤ 4 * η * s ∧
      α' + (x - c') ≠ 0 ∧ ‖α' + (x - c')‖ ≤ 8 * s := by
  have hηs : 0 < η * s := mul_pos hη hs
  have hηs1 : η * s ≤ s := by nlinarith
  have hηc : η * (2 * s) ≤ η * ‖c‖ := mul_le_mul_of_nonneg_left hc hη.le
  have h1 : ‖α' + (x - c') - lin η c r‖ ≤ 3 * (η * s) / 16 := by
    have : α' + (x - c') - lin η c r = (α' - lin η c r) + (x - c') := by abel
    rw [this]
    linarith [norm_add_le (α' - lin η c r) (x - c')]
  have h2 : ‖x - c‖ ≤ 3 * (η * s) / 16 := by
    have : x - c = (x - c') + (c' - c) := by abel
    rw [this]
    linarith [norm_add_le (x - c') (c' - c)]
  have h3 : ‖c‖ ≤ ‖lin η c r‖ := le_norm_lin
  have h4 : ‖lin η c r‖ ≤ 2 * ‖c‖ := norm_lin_le hη hη1
  have h5 := norm_sub_norm_le (lin η c r) (α' + (x - c'))
  rw [norm_sub_rev] at h5
  have h6 := norm_sub_norm_le (α' + (x - c')) (lin η c r)
  have h7 := norm_sub_norm_le x c
  have h8 := norm_sub_norm_le c x
  rw [norm_sub_rev] at h8
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, by linarith⟩
  · have : α' - c' = (α' - lin η c r) + (lin η c r - c) + (c - c') := by abel
    rw [this]
    have k1 := norm_add₃_le (a := α' - lin η c r) (b := lin η c r - c) (c := c - c')
    have k2 := norm_lin_sub (c := c) (r := r) hη
    have k3 : η * ‖c‖ ≤ η * (3 * s) := mul_le_mul_of_nonneg_left hc3 hη.le
    rw [norm_sub_rev c c'] at k1
    linarith
  · rw [← norm_pos_iff]
    linarith

lemma phaseC_one (β c x : E 2) : phaseC β 1 c x = fun i => (β + (x - c)) i := by
  ext i
  simp [phaseC]

/-- A vector in the kernel of the differential `x + ℓ` is almost angular. -/
lemma nearAngular_of_ker {θ : ℝ} {ℓ v : E 2} (hℓ : ‖ℓ‖ ≤ θ * ‖x‖)
    (h0 : (x + ℓ) 0 * v 0 + (x + ℓ) 1 * v 1 = 0) : NearAngular θ x v := by
  have h1 : inner ℝ v x = -inner ℝ v ℓ := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    simp only [PiLp.add_apply] at h0
    linarith
  rw [NearAngular, h1, abs_neg]
  refine (abs_real_inner_le_norm v ℓ).trans ?_
  have := mul_le_mul_of_nonneg_left hℓ (norm_nonneg v)
  linarith

end Vectors

section Span

/-- The squares of three pairwise independent linear forms span the symmetric forms. -/
lemma exists_sum_squares {A : Fin 3 → E 2 →L[ℝ] ℝ} (hA : Indep fun r i => A r (e i))
    (T : E 2 →L[ℝ] E 2 →L[ℝ] ℝ) (hT : ∀ v w, T v w = T w v) :
    ∃ k : Fin 3 → ℝ, T = ∑ r, k r • (A r).smulRight (A r) := by
  set H : Bil := fun i j => T (e i) (e j) with hH
  refine ⟨fun r => coef (fun r i => A r (e i)) r H, ?_⟩
  have h1 := sum_coef_sqF hA H
  rw [asymL_eq_zero fun i j => hT _ _, zero_add] at h1
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [bilin_apply T v w, bilin_apply _ v w]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
  have h2 := congrFun (congrFun h1 a) b
  refine h2.symm.trans ?_
  simp [Fin.sum_univ_three, sqF]

end Span

end SurfaceEmbedding.AnnulusDisks
