-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.RealizationCq.SlowSteps

@[expose] public section

/-!
# The start and the induction of the slow correction
-/

namespace SurfaceEmbedding.RealizationCq

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] {d : CoordDisk M} {N : Set PosJet}
  {F : M → E 4} {A : ℕ → JetOp d N (Fin 2 → Fin 2 → ℝ)} {n Q p : ℕ}

theorem gam_const_smul (hF : Smooth F) (c : ℝ) : gam (fun p => c • F p) = c ^ 2 • gam F := by
  funext p
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [gam_apply, hF.dmap_const_mul]
  change inner ℝ (c • dmap F p v) (c • dmap F p w) = c ^ 2 * inner ℝ (dmap F p v) (dmap F p w)
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

theorem ten_sum_apply {ι : Type*} (s : Finset ι) (c : ι → ℝ) (W : ι → Ten M) (p : M)
    (v w : TangentSpace (𝓡 2) p) : (∑ i ∈ s, c i • W i) p v w = ∑ i ∈ s, c i * W i p v w := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

/-- The factor `(1 - z^(1/2))^(1/2)` of the start. -/
noncomputable def startFactor (z : ℝ) : ℝ := √(1 - pw (1 / 2) z)

theorem startFactor_spec {z : ℝ} (hz : 0 < z ∧ z < 1) : startFactor z ^ 2 = 1 - pw (1 / 2) z ∧
    |startFactor z| ≤ 1 ∧ |startFactor z - 1| ≤ pw (1 / 2) z := by
  have h1 := pw_pos (1 / 2) hz.1
  have h2 : pw (1 / 2) z ≤ 1 := Real.rpow_le_one hz.1.le hz.2.le (by norm_num)
  have h3 : 0 ≤ 1 - pw (1 / 2) z := by linarith
  have h4 : startFactor z ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have h5 : 0 ≤ startFactor z := Real.sqrt_nonneg _
  have h6 : 1 - pw (1 / 2) z ≤ startFactor z := Real.le_sqrt_of_sq_le (by nlinarith)
  refine ⟨Real.sq_sqrt h3, by rwa [abs_of_nonneg h5], ?_⟩
  rw [abs_le]
  constructor <;> linarith

theorem slow_start (hF : Smooth F) :
    SlowFam F (pw 0) (fun z p => startFactor z • F p) ∧
      TendstoCq Q (fun z p => startFactor z • F p) F univ := by
  have hc : ∀ q, TendstoCq q (fun z p => startFactor z • F p) F univ := by
    intro q
    have h1 := tendstoCq_add (tendstoCq_self (q := q) F univ) hF (.of_forall fun _ => hF)
      ((mfam_fixed (m := ⊤) hF).smul fun z => startFactor z - 1) le_top fun k _ => by
        refine squeeze_zero' (.of_forall fun z => by simp [one])
          (eventually_unit.mono fun z hz => ?_) (tendsto_pw (a := 1 / 2) (by norm_num))
        simpa [one] using (startFactor_spec hz).2.2
    have h2 : (fun z p => startFactor z • F p) = fun z p => F p + (startFactor z - 1) • F p := by
      funext z p
      module
    rwa [h2]
  refine ⟨⟨.of_forall fun z => hF.const_mul _, ?_, hc 2⟩, hc Q⟩
  refine (((mfam_fixed (m := ⊤) hF).smul startFactor).mono (A := fun _ => 1) le_rfl fun k _ => ?_).bound
  filter_upwards [eventually_unit] with z hz
  rw [jetWt, pw_zero, one]
  simpa using (startFactor_spec hz).2.1

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

/-- The first stage. -/
theorem stage_zero (hF : Smooth F) (hN : IsOpen N) (B : Box d N F) (hA : ∀ r, (A r).IsSym) :
    ∃ T, Stage F A n Q 0 (1 / 4) (1 / 2) (fun z p => startFactor z • F p) T := by
  obtain ⟨hs, hc⟩ := slow_start (Q := Q) hF
  have h0 : Scale (pw 0) := scale_pw le_rfl
  set W : ℕ → ℝ → Ten M := fun r z =>
    d.toTen ((A r).ext (fun p => startFactor z • F p) fun _ => 0) with hW
  refine ⟨fun z => ∑ r ∈ Finset.Icc 1 n, (-(z ^ r * pw (-(1 / 2)) z)) • W r z, hs, hc, ?_, ?_,
    by norm_num, ?_⟩
  · filter_upwards [(Finset.eventually_all (Finset.Icc 1 n)).2 fun r _ =>
      hs.tensor_smooth hF hN B h0 (hA r)] with z hz
    exact isSmoothSym_sum fun r hr => isSmoothSym_const_smul (hz r hr) _
  · have hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ k, 0 ≤ wt (pw 0) (pw (1 / 2)) k z :=
      wt_nonneg h0 (eventually_unit.mono fun z hz => (pw_pos _ hz.1).le)
    refine (TFam.sum hb fun r hr => ((hs.tensor hF hN B h0 (A r)).smul fun z =>
      -(z ^ r * pw (-(1 / 2)) z)).mono (A := fun _ => 1) le_rfl fun k _ => ?_).bound
    filter_upwards [eventually_unit] with z hz
    have h1 : 0 < z ^ r * pw (-(1 / 2)) z := mul_pos (pow_pos hz.1 _) (pw_pos _ hz.1)
    rw [abs_neg, abs_of_pos h1, sw, wt, pw_zero]
    simp only [one_pow, inv_one, mul_one, div_one, one_mul]
    refine ⟨h1.le, ?_⟩
    rw [← pw_natCast, ← pw_add _ _ hz.1]
    refine pw_le ?_ hz.1 hz.2.le
    have h2 : (1 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.1 hr).1
    linarith
  · filter_upwards [eventually_unit] with z hz
    funext p
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    have h1 : pw (2 * (1 / 4)) z = pw (1 / 2) z := by congr 1; norm_num
    have h2 : pw (1 / 2) z * pw (-(1 / 2)) z = 1 := by
      rw [← pw_add _ _ hz.1, add_neg_cancel, pw_zero]
    have h3 := gam_const_smul hF (startFactor z)
    rw [(startFactor_spec hz).1] at h3
    have h4 : pertMetric A n z (fun p => startFactor z • F p) p v w =
        (1 - pw (1 / 2) z) * gam F p v w + ∑ r ∈ Finset.Icc 1 n, z ^ r * W r z p v w := by
      rw [← ten_sum_apply (Finset.Icc 1 n) (fun r => z ^ r) (fun r => W r z) p v w]
      exact congrArg (· + _) (congrArg (fun S : Ten M => S p v w) h3)
    have h5 : (gam F - pw (2 * (1 / 4)) z • (gam F +
        ∑ r ∈ Finset.Icc 1 n, (-(z ^ r * pw (-(1 / 2)) z)) • W r z)) p v w =
        gam F p v w - pw (1 / 2) z * (gam F p v w +
          ∑ r ∈ Finset.Icc 1 n, -(z ^ r * pw (-(1 / 2)) z) * W r z p v w) := by
      rw [← ten_sum_apply (Finset.Icc 1 n) (fun r => -(z ^ r * pw (-(1 / 2)) z)) (fun r => W r z) p v w,
        h1]
      rfl
    rw [h4, h5, mul_add, Finset.mul_sum]
    have h6 : ∀ r, pw (1 / 2) z * (-(z ^ r * pw (-(1 / 2)) z) * W r z p v w) =
        -(z ^ r * W r z p v w) := fun r => by
      linear_combination -(z ^ r * W r z p v w) * h2
    simp only [h6, Finset.sum_neg_distrib]
    ring

/-- The induction over the slow steps. -/
theorem exists_stage (hp : StepAt F A n p) (hF : Smooth F) (hN : IsOpen N) (B : Box d N F)
    (hA : ∀ r, (A r).IsSym) (hQ : 2 ≤ Q) {σ : ℝ} (hσ : 0 < σ) (h1 : σ * p ≤ 1 / 2)
    (h2 : σ * (Q + 1) < 1 / 4) (h3 : σ < 3 / 20) {L : ℕ} (hL : 0 < L) (l : ℕ) (hl : l ≤ L) :
    ∃ μ G T, Stage F A n Q (l * (σ / L)) (1 / 4 * (6 / 5) ^ l) μ G T := by
  induction l with
  | zero =>
    obtain ⟨T, hT⟩ := stage_zero (n := n) (Q := Q) hF hN B hA
    exact ⟨_, _, T, by simpa using hT⟩
  | succ l ih =>
    obtain ⟨μ, G, T, h⟩ := ih (by omega)
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have hρ : 0 < σ / L := by positivity
    have h4 : ((l + 1 : ℕ) : ℝ) * (σ / L) ≤ σ := by
      rw [mul_div_assoc', div_le_iff₀ hL', mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hσ.le
    have h5 : (1 : ℝ) / 4 ≤ 1 / 4 * (6 / 5) ^ l := by
      have := one_le_pow₀ (n := l) (show (1 : ℝ) ≤ 6 / 5 by norm_num)
      linarith
    have h6 : 1 / 4 * (6 / 5 : ℝ) ^ (l + 1) = 6 / 5 * (1 / 4 * (6 / 5) ^ l) := by ring
    rw [h6]
    refine h.step hp hF hN B hA hQ (by positivity) ?_ ?_ ?_ ?_
    · push_cast
      linarith
    · exact (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg p)).trans h1
    · exact ((mul_le_mul_of_nonneg_right h4 (by positivity)).trans_lt h2).trans_le h5
    · linarith

/-- The slow correction: for every small `σ` there is a slow family with the scale `z^σ`, convergent in
`C^Q`, whose perturbed metric is `γ(F)` up to `z^(2D)` for a prescribed `D`. -/
theorem exists_slow [SecondCountableTopology M] [CompactSpace M] (h : SmallIncrement.{u}) (hF : Imm F)
    (hnz : NonzeroOn F univ) (hN : IsOpen N) (hNt : ∀ j ∈ N, j.1 ∈ d.coord.target)
    (hj : ∀ p ∈ d.closedDisk, (d.coord p, jet (d.read F) (d.coord p)) ∈ N) (B : Box d N F)
    (hA : ∀ r, (A r).IsSym) (n : ℕ) (hQ : 2 ≤ Q) (P : ℝ) :
    ∃ σ₀ > 0, ∀ σ, 0 < σ → σ ≤ σ₀ → ∃ D ≥ P, ∃ μ G T, Stage F A n Q σ D μ G T := by
  obtain ⟨p, hp⟩ := h M F (gam F) d N A n hF hnz (isSmoothSym_gam hF.1) hF.isPos_gam hN hNt hj hA
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (4 * P) (show (1 : ℝ) < 6 / 5 by norm_num)
  refine ⟨1 / (20 * (p + Q + 1)), by positivity, fun σ hσ hσ0 => ?_⟩
  have h1 : σ * (20 * (p + Q + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hσ0
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have h2 : 0 ≤ σ * p := by positivity
  have h3 : 0 ≤ σ * Q := by positivity
  obtain ⟨μ, G, T, hS⟩ := exists_stage (Q := Q) (L := L + 1) hp hF.1 hN B hA hQ hσ (by nlinarith)
    (by nlinarith) (by nlinarith) (Nat.succ_pos L) (L + 1) le_rfl
  have h4 : ((L + 1 : ℕ) : ℝ) * (σ / (L + 1 : ℕ)) = σ := by field_simp
  rw [h4] at hS
  refine ⟨1 / 4 * (6 / 5) ^ (L + 1), ?_, μ, G, T, hS⟩
  have h5 : (6 / 5 : ℝ) ^ L ≤ (6 / 5) ^ (L + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ L)
  change P ≤ _
  linarith

end SurfaceEmbedding.RealizationCq
