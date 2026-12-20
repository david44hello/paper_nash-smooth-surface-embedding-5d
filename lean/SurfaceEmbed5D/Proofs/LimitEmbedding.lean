-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbed5D.Defs.Geometry
import SurfaceEmbed5D.Proofs.VecMetricHelpers
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

namespace SurfaceEmbed5D.Core

open scoped BigOperators

/-! ### Section 2.4 ("Taking the limit"): Uniform limit embedding and inverse continuity -/

/-- Geometric tail bound: `∑_{k=0}^{t-1} (1/2)^(a + k) ≤ 2 * (1/2)^a`. -/
private lemma geom_tail_sum_le (a t : ℕ) :
    ∑ k ∈ Finset.range t, (1 / 2 : ℝ) ^ (a + k) ≤ 2 * (1 / 2 : ℝ) ^ a := by
  induction t with
  | zero =>
      simp
  | succ t ih =>
      -- Prove the sharper bound `∑_{k=0}^{t-1} (1/2)^(a+k) = 2*(1/2)^a - 2*(1/2)^(a+t)`
      have hexact : ∀ s : ℕ,
          ∑ k ∈ Finset.range s, (1 / 2 : ℝ) ^ (a + k) =
            2 * (1 / 2 : ℝ) ^ a - 2 * (1 / 2 : ℝ) ^ (a + s) := by
        intro s
        induction s with
        | zero => simp
        | succ s ihs =>
            rw [Finset.sum_range_succ, ihs]
            have hpow : (1 / 2 : ℝ) ^ (a + (s + 1)) = (1 / 2 : ℝ) ^ (a + s) * (1 / 2 : ℝ) := by
              rw [← add_assoc, pow_succ]
            rw [hpow]
            ring
      rw [hexact (t + 1)]
      have hpos : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (a + (t + 1)) := by positivity
      linarith

/-- Telescoping bound on `vecDist (L (a + t) p) (L a p)` from step bounds `c * (1/2)^(j + 3)`. -/
private lemma vecDist_telescope_le {M : Type*} {m : ℕ}
    (L : ℕ → M → Vec m) (c : ℝ) (hc : 0 ≤ c) (a : ℕ) (p : M)
    (hstep : ∀ j : ℕ, a ≤ j → vecDist (L (j + 1) p) (L j p) ≤ (1 / 2 : ℝ) ^ (j + 3) * c) :
    ∀ t : ℕ, vecDist (L (a + t) p) (L a p) ≤ 2 * (1 / 2 : ℝ) ^ (a + 3) * c := by
  have hsum : ∀ t : ℕ,
      vecDist (L (a + t) p) (L a p) ≤
        (∑ k ∈ Finset.range t, (1 / 2 : ℝ) ^ ((a + 3) + k)) * c := by
    intro t
    induction t with
    | zero =>
        simp [vecDist_self]
    | succ t ih =>
        have htri : vecDist (L (a + (t + 1)) p) (L a p) ≤
            vecDist (L (a + (t + 1)) p) (L (a + t) p) + vecDist (L (a + t) p) (L a p) :=
          vecDist_triangle _ _ _
        have hst : vecDist (L (a + (t + 1)) p) (L (a + t) p) ≤
            (1 / 2 : ℝ) ^ ((a + 3) + t) * c := by
          have := hstep (a + t) (Nat.le_add_right a t)
          have hidx : a + t + 3 = a + 3 + t := by omega
          simpa [Nat.add_assoc, hidx] using this
        rw [Finset.sum_range_succ, add_mul]
        linarith
  intro t
  have h1 := hsum t
  have h2 := mul_le_mul_of_nonneg_right (geom_tail_sum_le (a + 3) t) hc
  linarith

/-- Section 2.4 ("Taking the limit", Proposition 2.1):
A sequence of continuous maps `L_j : M → ℝ^m` on a metric space with exhaustion `K_r`,
separations `Δ_r > 0`, and step bounds `≤ 2^{-(j+3)} min(1, Δ_r)` converges uniformly to a
topological embedding `L_∞ : M → ℝ^m` preserving pairwise separations `Δ_r / 2`. -/
theorem prop_2_1_limit_embedding
    {M : Type*} [MetricSpace M] {m : ℕ}
    (K : ℕ → Set M) (hK : ∀ p : M, ∃ r : ℕ, p ∈ K r)
    (hKmono : ∀ r : ℕ, K r ⊆ K (r + 1))
    (Δ : ℕ → ℝ) (hΔpos : ∀ r : ℕ, 0 < Δ r)
    (L : ℕ → M → Vec m) (hLcont : ∀ j : ℕ, Continuous (L j))
    (hsep : ∀ (r : ℕ) (p q : M), p ∈ K r →
      (1 : ℝ) / ((r : ℝ) + 1) ≤ dist p q → Δ r ≤ vecDist (L r p) (L r q))
    (hstep1 : ∀ (j : ℕ) (p : M), vecDist (L (j + 1) p) (L j p) ≤ (1 / 2 : ℝ) ^ (j + 3))
    (hstepΔ : ∀ (j r : ℕ), r ≤ j → ∀ p : M,
      vecDist (L (j + 1) p) (L j p) ≤ (1 / 2 : ℝ) ^ (j + 3) * Δ r) :
    ∃ L_inf : M → Vec m,
      (∀ p : M, Filter.Tendsto (fun j => L j p) Filter.atTop (nhds (L_inf p))) ∧
      (∀ (a : ℕ) (p : M), vecDist (L_inf p) (L a p) ≤ 2 * (1 / 2 : ℝ) ^ (a + 3)) ∧
      (∀ (r : ℕ) (p q : M), p ∈ K r →
        (1 : ℝ) / ((r : ℝ) + 1) ≤ dist p q → Δ r / 2 ≤ vecDist (L_inf p) (L_inf q)) ∧
      Topology.IsEmbedding L_inf := by
  let e := vecHomeomorphEuc m
  -- Step 1: Uniform Cauchy property in `EuclideanSpace ℝ (Fin m)`.
  have htail1 : ∀ (a t : ℕ) (p : M),
      vecDist (L (a + t) p) (L a p) ≤ 2 * (1 / 2 : ℝ) ^ (a + 3) := by
    intro a t p
    have h := vecDist_telescope_le L 1 zero_le_one a p (fun j _ => by simpa using hstep1 j p) t
    simpa using h
  have hCauchy : ∀ p : M, CauchySeq (fun j => e (L j p)) := by
    intro p
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun a ha b hb => ?_⟩
    have hbd : ∀ k : ℕ, N ≤ k → dist (e (L k p)) (e (L N p)) ≤ 2 * (1 / 2 : ℝ) ^ (N + 3) := by
      intro k hk
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [← vecDist_eq_eucDist]
      exact htail1 N t p
    have ha' := hbd a ha
    have hb' := hbd b hb
    have hpow : 2 * (1 / 2 : ℝ) ^ (N + 3) < ε / 2 := by
      have h1 : (1 / 2 : ℝ) ^ (N + 3) = (1 / 2 : ℝ) ^ N * (1 / 8 : ℝ) := by
        rw [pow_add]
        norm_num
      rw [h1]
      linarith
    calc dist (e (L a p)) (e (L b p))
        ≤ dist (e (L a p)) (e (L N p)) + dist (e (L N p)) (e (L b p)) := dist_triangle _ _ _
      _ = dist (e (L a p)) (e (L N p)) + dist (e (L b p)) (e (L N p)) := by rw [dist_comm (e (L N p))]
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt ha' hpow) (lt_of_le_of_lt hb' hpow)
      _ = ε := add_halves ε
  -- Step 2: Define the pointwise limit `L_inf` via completeness of `EuclideanSpace ℝ (Fin m)`.
  have hex : ∀ p : M, ∃ y : EuclideanSpace ℝ (Fin m),
      Filter.Tendsto (fun j => e (L j p)) Filter.atTop (nhds y) :=
    fun p => cauchySeq_tendsto_of_complete (hCauchy p)
  choose y_inf hy_inf using hex
  let L_inf : M → Vec m := fun p => e.symm (y_inf p)
  have htend : ∀ p : M, Filter.Tendsto (fun j => L j p) Filter.atTop (nhds (L_inf p)) := by
    intro p
    have := (e.symm.continuous.tendsto (y_inf p)).comp (hy_inf p)
    simpa [Function.comp_def, L_inf] using this
  -- Step 3: Quantitative distance from `L a p` to `L_inf p` (for both `1` and `Δ r`).
  have hdist_lim_1 : ∀ (a : ℕ) (p : M),
      vecDist (L_inf p) (L a p) ≤ 2 * (1 / 2 : ℝ) ^ (a + 3) := by
    intro a p
    rw [vecDist_eq_eucDist]
    have hlim : Filter.Tendsto (fun t => dist (e (L (a + t) p)) (e (L a p)))
        Filter.atTop (nhds (dist (e (L_inf p)) (e (L a p)))) := by
      have hshift : Filter.Tendsto (fun t => e (L (a + t) p)) Filter.atTop (nhds (e (L_inf p))) := by
        have hcomp : Filter.Tendsto (fun t : ℕ => a + t) Filter.atTop Filter.atTop := by
          simpa [Nat.add_comm] using Filter.tendsto_add_atTop_nat a
        simpa [Function.comp_def, L_inf] using (hy_inf p).comp hcomp
      exact hshift.dist tendsto_const_nhds
    refine le_of_tendsto hlim (Filter.Eventually.of_forall (fun t => ?_))
    rw [← vecDist_eq_eucDist]
    exact htail1 a t p
  have hdist_lim_Δ : ∀ (r : ℕ) (p : M),
      vecDist (L_inf p) (L r p) ≤ 2 * (1 / 2 : ℝ) ^ (r + 3) * Δ r := by
    intro r p
    rw [vecDist_eq_eucDist]
    have hlim : Filter.Tendsto (fun t => dist (e (L (r + t) p)) (e (L r p)))
        Filter.atTop (nhds (dist (e (L_inf p)) (e (L r p)))) := by
      have hshift : Filter.Tendsto (fun t => e (L (r + t) p)) Filter.atTop (nhds (e (L_inf p))) := by
        have hcomp : Filter.Tendsto (fun t : ℕ => r + t) Filter.atTop Filter.atTop := by
          simpa [Nat.add_comm] using Filter.tendsto_add_atTop_nat r
        simpa [Function.comp_def, L_inf] using (hy_inf p).comp hcomp
      exact hshift.dist tendsto_const_nhds
    refine le_of_tendsto hlim (Filter.Eventually.of_forall (fun t => ?_))
    rw [← vecDist_eq_eucDist]
    exact vecDist_telescope_le L (Δ r) (hΔpos r).le r p (fun j hj => hstepΔ j r hj p) t
  -- Step 4: Separation `Δ r / 2 ≤ vecDist (L_inf p) (L_inf q)`.
  have hsep_inf : ∀ (r : ℕ) (p q : M), p ∈ K r →
      (1 : ℝ) / ((r : ℝ) + 1) ≤ dist p q → Δ r / 2 ≤ vecDist (L_inf p) (L_inf q) := by
    intro r p q hpK hd
    have h0 := hsep r p q hpK hd
    have hp := hdist_lim_Δ r p
    have hq := hdist_lim_Δ r q
    have hpow : 2 * (1 / 2 : ℝ) ^ (r + 3) ≤ 1 / 4 := by
      have h1 : (1 / 2 : ℝ) ^ (r + 3) = (1 / 2 : ℝ) ^ r * (1 / 8 : ℝ) := by
        rw [pow_add]; norm_num
      have h2 : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [h1]
      linarith
    have hp4 : vecDist (L_inf p) (L r p) ≤ Δ r / 4 := by
      have := mul_le_mul_of_nonneg_right hpow (hΔpos r).le
      linarith
    have hq4 : vecDist (L_inf q) (L r q) ≤ Δ r / 4 := by
      have := mul_le_mul_of_nonneg_right hpow (hΔpos r).le
      linarith
    have htri1 : vecDist (L r p) (L r q) ≤
        vecDist (L r p) (L_inf p) + vecDist (L_inf p) (L r q) := vecDist_triangle _ _ _
    have htri2 : vecDist (L_inf p) (L r q) ≤
        vecDist (L_inf p) (L_inf q) + vecDist (L_inf q) (L r q) := vecDist_triangle _ _ _
    rw [vecDist_comm (L r p) (L_inf p)] at htri1
    linarith
  -- Step 5: Continuity of `L_inf` from uniform convergence of continuous maps `e ∘ L j`.
  have hcont_e : Continuous (fun p => e (L_inf p)) := by
    rw [Metric.continuous_iff]
    intro p ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 3) (by norm_num : (1 / 2 : ℝ) < 1)
    have hNbd : 2 * (1 / 2 : ℝ) ^ (N + 3) < ε / 3 := by
      have h1 : (1 / 2 : ℝ) ^ (N + 3) = (1 / 2 : ℝ) ^ N * (1 / 8 : ℝ) := by
        rw [pow_add]; norm_num
      rw [h1]
      linarith
    have hLNcont : Continuous (fun q => e (L N q)) := e.continuous.comp (hLcont N)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuous_iff.mp hLNcont p (ε / 3) (by positivity)
    refine ⟨δ, hδpos, fun q hq => ?_⟩
    have h1 : dist (e (L_inf q)) (e (L N q)) < ε / 3 := by
      rw [← vecDist_eq_eucDist]
      exact lt_of_le_of_lt (hdist_lim_1 N q) hNbd
    have h2 : dist (e (L N q)) (e (L N p)) < ε / 3 := hδ q hq
    have h3 : dist (e (L N p)) (e (L_inf p)) < ε / 3 := by
      rw [dist_comm, ← vecDist_eq_eucDist]
      exact lt_of_le_of_lt (hdist_lim_1 N p) hNbd
    have ht1 := dist_triangle (e (L_inf q)) (e (L N q)) (e (L_inf p))
    have ht2 := dist_triangle (e (L N q)) (e (L N p)) (e (L_inf p))
    linarith
  have hcont : Continuous L_inf := by
    have := e.symm.continuous.comp hcont_e
    simpa [Function.comp_def] using this
  -- Step 6: Injectivity and inducing (`Topology.IsEmbedding L_inf`) from `hsep_inf` + `hKmono`.
  have hK_le : ∀ {r s : ℕ}, r ≤ s → K r ⊆ K s := by
    intro r s hrs
    induction hrs with
    | refl => exact Set.Subset.rfl
    | @step t _ ih => exact ih.trans (hKmono t)
  have hlocal_sep : ∀ (p : M) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ q : M, vecDist (L_inf p) (L_inf q) < δ → dist p q < ε := by
    intro p ε hε
    obtain ⟨r₀, hr₀⟩ := hK p
    obtain ⟨r₁, hr₁⟩ := exists_nat_one_div_lt hε
    let r := max r₀ r₁
    have hpr : p ∈ K r := hK_le (le_max_left r₀ r₁) hr₀
    have hinv : (1 : ℝ) / ((r : ℝ) + 1) < ε := by
      have hle : (r₁ : ℝ) + 1 ≤ (r : ℝ) + 1 := by
        have : r₁ ≤ r := le_max_right r₀ r₁
        exact_mod_cast Nat.add_le_add_right this 1
      have hpos : (0 : ℝ) < (r₁ : ℝ) + 1 := by positivity
      exact lt_of_le_of_lt (one_div_le_one_div_of_le hpos hle) hr₁
    refine ⟨Δ r / 2, half_pos (hΔpos r), fun q hq => ?_⟩
    by_contra hge
    push Not at hge
    have hge_inv : (1 : ℝ) / ((r : ℝ) + 1) ≤ dist p q := le_trans hinv.le hge
    have hsep_pq := hsep_inf r p q hpr hge_inv
    linarith
  have hinj : Function.Injective L_inf := by
    intro p q hpq
    by_contra hne
    have hpos : 0 < dist p q := dist_pos.mpr hne
    obtain ⟨δ, hδpos, hδ⟩ := hlocal_sep p (dist p q) hpos
    have hlt : vecDist (L_inf p) (L_inf q) < δ := by
      simpa [hpq, vecDist_self] using hδpos
    exact lt_irrefl (dist p q) (hδ q hlt)
  have hemb : Topology.IsEmbedding L_inf := by
    refine ⟨?_, hinj⟩
    refine Topology.isInducing_iff_nhds.mpr (fun p => ?_)
    refine le_antisymm (hcont.tendsto p).le_comap ?_
    intro U hU
    rw [Metric.mem_nhds_iff] at hU
    obtain ⟨ε, hεpos, hball⟩ := hU
    obtain ⟨δ, hδpos, hδ⟩ := hlocal_sep p ε hεpos
    rw [Filter.mem_comap]
    refine ⟨{y : Vec m | vecDist (L_inf p) y < δ}, ?_, ?_⟩
    · have hopenB : IsOpen {y : Vec m | vecDist y (L_inf p) < δ} := isOpen_vecDist_ball (L_inf p) δ
      have hEq : {y : Vec m | vecDist (L_inf p) y < δ} = {y : Vec m | vecDist y (L_inf p) < δ} := by
        ext y; simp [vecDist_comm]
      rw [hEq]
      exact hopenB.mem_nhds (by simpa [vecDist_self] using hδpos)
    · intro q hq
      exact hball (by simpa [Metric.mem_ball, dist_comm] using hδ q hq)
  exact ⟨L_inf, htend, hdist_lim_1, hsep_inf, hemb⟩

end SurfaceEmbed5D.Core
