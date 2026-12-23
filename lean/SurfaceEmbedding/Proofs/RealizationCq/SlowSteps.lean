-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.RealizationCq.SlowFamily

@[expose] public section

/-!
# The slow correction of the mean error

Finitely many small increments change the start `(1 - z^(1/2))^(1/2) F` to a family `G` with
`P_z(G) = γ(F) - z^(2D) (γ(F) + o(1))` for a prescribed large `D`. The amplitudes are `z^D` with
`D = 1/4, 6/20, …`, and the scales are small powers `z^a`.
-/

namespace SurfaceEmbedding.RealizationCq

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

section Weights

theorem wt_nonneg {s b : ℝ → ℝ} (hs : Scale s) (hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 ≤ b z) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ k, 0 ≤ wt s b k z := by
  filter_upwards [hs, hb] with z h1 h2 k using div_nonneg h2 (pow_nonneg h1.1.le _)

/-- The comparison of the weights for two amplitudes and two scales. -/
theorem wt_le {s s' b b' : ℝ → ℝ} {C : ℝ} (hs' : Scale s') (hss : ∀ᶠ z in 𝓝[>] (0 : ℝ), s' z ≤ s z)
    (hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 ≤ b z ∧ b z ≤ C * b' z) (k : ℕ) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 ≤ wt s b k z ∧ wt s b k z ≤ C * wt s' b' k z := by
  filter_upwards [hs', hss, hb] with z h1 h2 h3
  have h4 : 0 < s z := h1.1.trans_le h2
  refine ⟨div_nonneg h3.1 (pow_nonneg h4.le _), ?_⟩
  rw [wt, wt, ← mul_div_assoc]
  exact div_le_div₀ (h3.1.trans h3.2) h3.2 (pow_pos h1.1 _) (pow_le_pow_left₀ h1.1.le h2 _)

/-- The weights of a fixed smooth object times a small factor. -/
theorem one_le_wt {s b c : ℝ → ℝ} {A : ℝ} (hs : Scale s)
    (hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), |c z| ≤ A * b z) (k : ℕ) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 ≤ |c z| * one k z ∧ |c z| * one k z ≤ A * wt s b k z := by
  filter_upwards [hs, hb] with z h1 h2
  rw [one, mul_one, wt]
  refine ⟨abs_nonneg _, h2.trans ?_⟩
  rw [← mul_div_assoc]
  exact le_div_self ((abs_nonneg _).trans h2) (pow_pos h1.1 _) (pow_le_one₀ h1.1.le h1.2)

end Weights

/-- The algebra of one step in a vector space of tensors. -/
theorem step_algebra {V : Type*} [AddCommGroup V] [Module ℝ V] {g T P P' H r : V} {c₁ c₂ c₃ c₄ : ℝ}
    (h1 : P = g - c₁ • (g + T)) (h2 : H = g + (T + (-c₂) • g)) (h3 : r = P' - P - c₁ • H)
    (h4 : c₃ = c₁ * c₂) (h5 : c₃ * c₄ = 1) : P' = g - c₃ • (g + (-c₄) • r) := by
  have h6 : c₃ • (g + (-c₄) • r) = c₃ • g - (c₃ * c₄) • r := by module
  rw [h6, h5, h3, h2, h1, h4]
  module

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] {d : CoordDisk M} {N : Set PosJet}

/-- A stage of the slow correction: a slow family with the scale `zᵃ` whose perturbed metric is
`γ(F) - z^(2D) (γ(F) + T)` with a small tensor `T`. -/
structure Stage (F : M → E 4) (A : ℕ → JetOp d N (Fin 2 → Fin 2 → ℝ)) (n Q : ℕ) (a D μ : ℝ)
    (G : ℝ → M → E 4) (T : ℝ → Ten M) : Prop where
  slow : SlowFam F (pw a) G
  conv : TendstoCq Q G F univ
  smooth : ∀ᶠ z in 𝓝[>] (0 : ℝ), IsSmoothSym (T z)
  small : TenBound ⊤ (wt (pw a) (pw μ)) T
  pos : 0 < μ
  eq : ∀ᶠ z in 𝓝[>] (0 : ℝ), pertMetric A n z (G z) = gam F - pw (2 * D) z • (gam F + T z)

/-- The conclusion of the small increment for the reference tensor `γ(F)` and the exponent `p`. -/
def StepAt (F : M → E 4) (A : ℕ → JetOp d N (Fin 2 → Fin 2 → ℝ)) (n p : ℕ) : Prop :=
  ∀ (q : ℕ) (G : ℝ → M → E 4) (H : ℝ → Ten M) (s τ δ ε : ℝ → ℝ), 1 ≤ q →
    (∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G z) ∧ IsSmoothSym (H z)) →
    (∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < τ z ∧ τ z ≤ s z ∧ s z ≤ 1 ∧ 0 < δ z ∧ 0 ≤ ε z ∧ ε z ≤ 1) →
    TendstoCq 2 G F univ → TenTendsto H (gam F) →
    MapBound ⊤ (jetWt s) G → TenBound ⊤ (wt s fun _ => 1) H →
    Tendsto (fun z => τ z / s z + ε z / τ z ^ p) (𝓝[>] 0) (𝓝 0) →
    Tendsto (fun z => δ z / τ z) (𝓝[>] 0) (𝓝 0) →
    ∃ U : ℝ → M → E 4, (∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (U z)) ∧
      MapBound ⊤ (wt τ fun z => δ z * τ z) U ∧
      TenBound ⊤ (wt τ fun z => δ z * (τ z / s z + ε z / τ z ^ p) ^ q + δ z ^ 3 / τ z)
        fun z => pertMetric A n (ε z) (G z + U z) - pertMetric A n (ε z) (G z) - δ z ^ 2 • H z

section Step

variable {F : M → E 4} {A : ℕ → JetOp d N (Fin 2 → Fin 2 → ℝ)} {n Q p : ℕ} {a a' D μ : ℝ}
  {G : ℝ → M → E 4} {T : ℝ → Ten M}

/-- An increment of amplitude `z^D` at the scale `z^a'` keeps a family slow. -/
theorem slow_add (hF : Smooth F) (ha' : 0 ≤ a') (haa : a ≤ a') (hD : a' * (Q + 1) < D) (hQ : 2 ≤ Q)
    (hs : SlowFam F (pw a) G) (hc : TendstoCq Q G F univ) {U : ℝ → M → E 4}
    (hUs : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (U z))
    (hU : MapBound ⊤ (wt (pw a') fun z => pw D z * pw a' z) U) :
    SlowFam F (pw a') (fun z p => G z p + U z p) ∧ TendstoCq Q (fun z p => G z p + U z p) F univ := by
  have hU' := mfam_of_bound hUs hU
  have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h1 : ∀ q ≤ Q, TendstoCq q G F univ → TendstoCq q (fun z p => G z p + U z p) F univ := by
    intro q hq hcq
    refine tendstoCq_add hcq hF hs.smooth hU' le_top fun k hk => ?_
    have h2 : (k : ℝ) ≤ Q := by exact_mod_cast hk.trans hq
    have h3 : 0 < D + a' - a' * k := by nlinarith
    refine (tendsto_pw h3).congr' ?_
    filter_upwards [eventually_unit] with z hz
    rw [wt, pw_pow _ _ hz.1, pw_sub _ _ hz.1, pw_add _ _ hz.1]
  refine ⟨⟨?_, ?_, h1 2 hQ hs.conv⟩, h1 Q le_rfl hc⟩
  · filter_upwards [hs.smooth, hUs] with z h2 h3 using h2.add h3
  · have hG : MFam ⊤ (jetWt (pw a')) G := by
      refine (mfam_of_bound hs.smooth hs.bound).mono (A := fun _ => 1) le_rfl fun k _ => ?_
      filter_upwards [eventually_unit] with z hz
      rw [jetWt, jetWt, one_mul]
      refine ⟨div_nonneg zero_le_one (pow_nonneg (pw_pos a hz.1).le _), ?_⟩
      exact one_div_le_one_div_of_le (pow_pos (pw_pos a' hz.1) _)
        (pow_le_pow_left₀ (pw_pos a' hz.1).le (pw_le haa hz.1 hz.2.le) _)
    have hU'' : MFam ⊤ (jetWt (pw a')) U := by
      refine hU'.mono (A := fun _ => 1) le_rfl fun k _ => ?_
      filter_upwards [eventually_unit, scale_pw ha'] with z hz hz'
      have h2 := pw_pos a' hz.1
      have h3 := pw_pos D hz.1
      refine ⟨div_nonneg (mul_nonneg h3.le h2.le) (pow_nonneg h2.le _), ?_⟩
      rw [wt, jetWt, one_mul, div_le_div_iff₀ (pow_pos h2 _) (pow_pos h2 _), one_mul]
      have h4 : pw D z ≤ pw a' z := pw_le (by nlinarith) hz.1 hz.2.le
      calc pw D z * pw a' z * pw a' z ^ (k - 2) ≤ pw a' z * pw a' z * pw a' z ^ (k - 2) := by
            gcongr
        _ = pw a' z ^ (k - 2 + 2) := by ring
        _ ≤ pw a' z ^ k := pow_le_pow_of_le_one h2.le hz'.2 (by omega)
    exact (hG.add hU'').bound

omit [TopologicalSpace M] [ChartedSpace (E 2) M] in
theorem eta_eq {z : ℝ} (hz : 0 < z) : pw a' z / pw a z + id z / pw a' z ^ p =
    pw (a' - a) z + pw (1 - a' * p) z := by
  rw [pw_sub _ _ hz, pw_sub _ _ hz, pw_pow _ _ hz, pw_one]

omit [TopologicalSpace M] [ChartedSpace (E 2) M] in
/-- The weights of the new error tensor. -/
theorem step_weight (ha' : 0 < a') (hap : a' * p ≤ 1 / 2) {κ : ℝ} (hκ : κ ≤ a' - a) (hκ' : κ ≤ 1 / 2)
    (hD0 : 0 < D) {q : ℕ} (hq' : 2 * (6 / 5 * D) ≤ κ * q) {z : ℝ} (hz : 0 < z ∧ z < 1) (k : ℕ) :
    0 ≤ |-pw (-(2 * (6 / 5 * D))) z| * wt (pw a') (fun z => pw D z *
        (pw a' z / pw a z + id z / pw a' z ^ p) ^ q + pw D z ^ 3 / pw a' z) k z ∧
      |-pw (-(2 * (6 / 5 * D))) z| * wt (pw a') (fun z => pw D z *
        (pw a' z / pw a z + id z / pw a' z ^ p) ^ q + pw D z ^ 3 / pw a' z) k z ≤
      (2 ^ q + 1) * wt (pw a') (pw (3 / 5 * D - a')) k z := by
  have h2 := pw_pos a' hz.1
  have h3 := pw_pos D hz.1
  have h4 := pw_pos (-(2 * (6 / 5 * D))) hz.1
  rw [abs_neg, abs_of_pos h4, wt, wt, eta_eq hz.1]
  have h5 : pw (a' - a) z + pw (1 - a' * p) z ≤ 2 * pw κ z := by
    have h6 : pw (a' - a) z ≤ pw κ z := pw_le hκ hz.1 hz.2.le
    have h7 : pw (1 - a' * p) z ≤ pw κ z := pw_le (hκ'.trans (by linarith)) hz.1 hz.2.le
    linarith
  have h6 : 0 ≤ pw (a' - a) z + pw (1 - a' * p) z := (add_pos (pw_pos _ hz.1) (pw_pos _ hz.1)).le
  have h7 : pw D z * (pw (a' - a) z + pw (1 - a' * p) z) ^ q ≤ 2 ^ q * pw (D + κ * q) z := by
    rw [pw_add _ _ hz.1, ← pw_pow _ _ hz.1]
    calc _ ≤ pw D z * (2 * pw κ z) ^ q :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h6 h5 q) h3.le
      _ = _ := by rw [mul_pow]; ring
  have h8 : pw D z ^ 3 / pw a' z = pw (D * (3 : ℕ) - a') z := by
    rw [pw_sub _ _ hz.1, pw_pow _ _ hz.1]
  refine ⟨mul_nonneg h4.le (div_nonneg (add_nonneg (mul_nonneg h3.le (pow_nonneg h6 _))
    (div_nonneg (pow_nonneg h3.le _) h2.le)) (pow_nonneg h2.le _)), ?_⟩
  rw [← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg h2.le _)
  rw [h8]
  have h9 : pw (-(2 * (6 / 5 * D))) z * pw (D + κ * q) z ≤ pw (3 / 5 * D - a') z := by
    rw [← pw_add _ _ hz.1]
    exact pw_le (by linarith) hz.1 hz.2.le
  have h10 : pw (-(2 * (6 / 5 * D))) z * pw (D * (3 : ℕ) - a') z = pw (3 / 5 * D - a') z := by
    rw [← pw_add _ _ hz.1]
    congr 1
    push_cast
    ring
  calc _ ≤ pw (-(2 * (6 / 5 * D))) z * (2 ^ q * pw (D + κ * q) z + pw (D * (3 : ℕ) - a') z) :=
        mul_le_mul_of_nonneg_left (add_le_add_left h7 _) h4.le
    _ = 2 ^ q * (pw (-(2 * (6 / 5 * D))) z * pw (D + κ * q) z) +
          pw (-(2 * (6 / 5 * D))) z * pw (D * (3 : ℕ) - a') z := by ring
    _ ≤ 2 ^ q * pw (3 / 5 * D - a') z + pw (3 / 5 * D - a') z := by
        rw [h10]
        exact add_le_add_left (mul_le_mul_of_nonneg_left h9 (by positivity)) _
    _ = _ := by ring

/-- The perturbed metric after one step. -/
theorem step_eq {z : ℝ} (hz : 0 < z) {G : M → E 4} {T : Ten M}
    (h1 : pertMetric A n z G = gam F - pw (2 * D) z • (gam F + T)) (U : M → E 4) :
    pertMetric A n z (G + U) = gam F - pw (2 * (6 / 5 * D)) z • (gam F +
      (-pw (-(2 * (6 / 5 * D))) z) • (pertMetric A n (id z) (G + U) - pertMetric A n (id z) G -
        pw D z ^ 2 • (gam F + (T + (-pw (2 / 5 * D) z) • gam F)))) := by
  have h2 : pw D z ^ 2 = pw (2 * D) z := by
    rw [pw_pow _ _ hz]
    congr 1
    push_cast
    ring
  have h3 : pw (2 * (6 / 5 * D)) z = pw (2 * D) z * pw (2 / 5 * D) z := by
    rw [← pw_add _ _ hz]
    congr 1
    ring
  have h4 : pw (2 * (6 / 5 * D)) z * pw (-(2 * (6 / 5 * D))) z = 1 := by
    rw [← pw_add _ _ hz, add_neg_cancel, pw_zero]
  rw [h2]
  funext p
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have h5 : pertMetric A n z G p v w =
      gam F p v w - pw (2 * D) z * (gam F p v w + T p v w) :=
    congrArg (fun S : Ten M => S p v w) h1
  exact step_algebra (V := ℝ) h5 rfl rfl h3 h4

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

/-- One step of the slow correction. -/
theorem Stage.step (hp : StepAt F A n p) (hF : Smooth F) (hN : IsOpen N) (B : Box d N F)
    (hA : ∀ r, (A r).IsSym) (hQ : 2 ≤ Q) (h : Stage F A n Q a D μ G T) (ha : 0 ≤ a) (haa : a < a')
    (hap : a' * p ≤ 1 / 2) (hD : a' * (Q + 1) < D) (hD' : a' < 3 / 5 * D) :
    ∃ (μ' : ℝ) (G' : ℝ → M → E 4) (T' : ℝ → Ten M), Stage F A n Q a' (6 / 5 * D) μ' G' T' := by
  have ha' : 0 < a' := ha.trans_lt haa
  have hD0 : 0 < D := by linarith
  have hs := scale_pw ha
  have hs' := scale_pw ha'.le
  have hgs : IsSmoothSym (gam F) := isSmoothSym_gam hF
  -- the target tensor of the step
  set ν := min μ (2 / 5 * D) with hν
  have hν0 : 0 < ν := lt_min h.pos (by linarith)
  set T₁ : ℝ → Ten M := fun z => T z + (-pw (2 / 5 * D) z) • gam F with hT₁
  set H : ℝ → Ten M := fun z => gam F + T₁ z with hH
  have hT₁b : TFam ⊤ (wt (pw a) (pw ν)) T₁ := by
    refine ((tfam_of_bound h.smooth h.small).mono (A := fun _ => 1) le_rfl fun k _ => ?_).add
      (((tfam_fixed hgs).smul fun z => -pw (2 / 5 * D) z).mono (A := fun _ => 1) le_rfl fun k _ => ?_)
    · refine wt_le hs (.of_forall fun _ => le_rfl) ?_ k
      filter_upwards [eventually_unit] with z hz
      exact ⟨(pw_pos _ hz.1).le, by rw [one_mul]; exact pw_le (min_le_left _ _) hz.1 hz.2.le⟩
    · refine one_le_wt (c := fun z => -pw (2 / 5 * D) z) hs ?_ k
      filter_upwards [eventually_unit] with z hz
      rw [abs_neg, abs_of_pos (pw_pos _ hz.1), one_mul]
      exact pw_le (min_le_right _ _) hz.1 hz.2.le
  have hHb : TFam ⊤ (wt (pw a) fun _ => 1) H := by
    refine ((tfam_fixed hgs).mono (A := fun _ => 1) le_rfl fun k _ => ?_).add
      (hT₁b.mono (A := fun _ => 1) le_rfl fun k _ => ?_)
    · filter_upwards [hs] with z hz
      rw [one, wt, one_mul]
      exact ⟨zero_le_one, (one_le_div (pow_pos hz.1 _)).2 (pow_le_one₀ hz.1.le hz.2)⟩
    · refine wt_le hs (.of_forall fun _ => le_rfl) ?_ k
      filter_upwards [scale_pw hν0.le] with z hz
      exact ⟨hz.1.le, by rw [one_mul]; exact hz.2⟩
  have hHs : ∀ᶠ z in 𝓝[>] (0 : ℝ), IsSmoothSym (H z) := by
    filter_upwards [h.smooth] with z hz
    exact hgs.add (hz.add (isSmoothSym_const_smul hgs _))
  have hHt : TenTendsto H (gam F) := by
    refine tenTendsto_of_bound hT₁b.bound ?_ (.of_forall fun _ => rfl)
    have h1 : wt (pw a) (pw ν) 0 = pw ν := funext fun z => by simp [wt]
    rw [h1]
    exact tendsto_pw hν0
  -- the small quantities of the step
  set κ := min (a' - a) (1 / 2) with hκ
  have hκ0 : 0 < κ := lt_min (by linarith) (by norm_num)
  have hηt : Tendsto (fun z => pw a' z / pw a z + id z / pw a' z ^ p) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_pw (a := a' - a) (by linarith)).add
      (tendsto_pw (a := 1 - a' * p) (by linarith))
    rw [add_zero] at h1
    exact h1.congr' (eventually_unit.mono fun _ hz => (eta_eq hz.1).symm)
  have hδt : Tendsto (fun z => pw D z / pw a' z) (𝓝[>] 0) (𝓝 0) := by
    have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
    refine (tendsto_pw (a := D - a') (by nlinarith)).congr' ?_
    filter_upwards [eventually_unit] with z hz using pw_sub _ _ hz.1
  obtain ⟨q, hq⟩ := exists_nat_gt (2 * (6 / 5 * D) / κ)
  have hq' : 2 * (6 / 5 * D) ≤ κ * q := by
    rw [div_lt_iff₀ hκ0] at hq
    linarith
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | h1
    · simp at hq'
      linarith
    · exact h1
  obtain ⟨U, hUs, hUb, hr⟩ := hp q G H (pw a) (pw a') (pw D) id hq1
    (h.slow.smooth.and hHs) (by
      filter_upwards [eventually_unit, hs] with z hz hz'
      exact ⟨pw_pos _ hz.1, pw_le haa.le hz.1 hz.2.le, hz'.2, pw_pos _ hz.1, hz.1.le, hz.2.le⟩)
    h.slow.conv hHt h.slow.bound hHb.bound hηt hδt
  obtain ⟨hG', hc'⟩ := slow_add hF ha'.le haa.le hD hQ h.slow h.conv hUs hUb
  set r : ℝ → Ten M := fun z =>
    pertMetric A n (id z) (G z + U z) - pertMetric A n (id z) (G z) - pw D z ^ 2 • H z with hrdef
  have hrs : ∀ᶠ z in 𝓝[>] (0 : ℝ), IsSmoothSym (r z) := by
    filter_upwards [hG'.pert_smooth hF hN B hs' hA n id, h.slow.pert_smooth hF hN B hs hA n id, hHs]
      with z h1 h2 h3
    exact (h1.sub h2).sub (isSmoothSym_const_smul h3 _)
  refine ⟨3 / 5 * D - a', fun z p => G z p + U z p, fun z => (-pw (-(2 * (6 / 5 * D))) z) • r z,
    hG', hc', hrs.mono fun z hz => isSmoothSym_const_smul hz _, ?_, by linarith, ?_⟩
  · refine (((tfam_of_bound hrs hr).smul fun z => -pw (-(2 * (6 / 5 * D))) z).mono
      (A := fun _ => 2 ^ q + 1) le_rfl fun k _ => ?_).bound
    filter_upwards [eventually_unit] with z hz
    exact step_weight ha' hap (min_le_left _ _) (min_le_right _ _) hD0 hq' hz k
  · filter_upwards [eventually_unit, h.eq] with z hz h1 using step_eq hz.1 h1 (U z)

end Step

end SurfaceEmbedding.RealizationCq
