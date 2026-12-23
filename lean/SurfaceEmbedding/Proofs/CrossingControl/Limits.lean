-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CrossingControl.Algebra

@[expose] public section

/-!
# The second form along a limit with a fast variable

Along a filter the coefficients `Z`, `A` of the second form converge, while `R` grows like `V / z`. The
component of `R` along `A` stays bounded by the Gauss equation. If `V = 0` the limit is a turn, and a
quadratic expression in the limits is assumed positive there.
-/

namespace SurfaceEmbedding.CrossingControl

open Set Topology Filter

variable {α : Type*}

/-- The convergence of the coefficients of the second form, with the scaled coefficient `z R`. -/
structure FrameLim (l : Filter α) (z : α → ℝ) (R Z A : α → E 4) (Z₀ A₀ V : E 4) (k₀ : ℝ) : Prop where
  pos : ∀ᶠ a in l, 0 < z a
  tz : Tendsto z l (𝓝 0)
  tR : Tendsto (fun a => z a • R a) l (𝓝 V)
  tZ : Tendsto Z l (𝓝 Z₀)
  tA : Tendsto A l (𝓝 A₀)
  orth : inner ℝ V A₀ = 0
  ne : A₀ ≠ 0
  gauss : Tendsto (fun a => inner ℝ (R a) (A a) - ‖Z a‖ ^ 2) l (𝓝 k₀)

/-- The limit of `⟨B(Y, Y), A⟩` for `Y = (b, c)`. -/
noncomputable def quad (Z₀ A₀ : E 4) (k₀ b c : ℝ) : ℝ :=
  b ^ 2 * (k₀ + ‖Z₀‖ ^ 2) + 2 * b * c * inner ℝ Z₀ A₀ + c ^ 2 * ‖A₀‖ ^ 2

variable {l : Filter α} {z : α → ℝ} {R Z A : α → E 4} {Z₀ A₀ V : E 4} {k₀ : ℝ}
  {b c b' c' : α → ℝ} {b₀ c₀ b₀' c₀' : ℝ}

theorem FrameLim.tendsto_inner_form (h : FrameLim l z R Z A Z₀ A₀ V k₀) (hb : Tendsto b l (𝓝 b₀))
    (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun a => inner ℝ (form (R a) (Z a) (A a) (b a) (c a) (b a) (c a)) (A a)) l
      (𝓝 (quad Z₀ A₀ k₀ b₀ c₀)) := by
  simp only [inner_form_pure]
  have h1 : Tendsto (fun a => inner ℝ (R a) (A a)) l (𝓝 (k₀ + ‖Z₀‖ ^ 2)) := by
    simpa using h.gauss.add (h.tZ.norm.pow 2)
  exact (((hb.pow 2).mul h1).add (((hb.const_mul 2).mul hc).mul (h.tZ.inner h.tA))).add
    ((hc.pow 2).mul (h.tA.norm.pow 2))

theorem FrameLim.tendsto_smul_form (h : FrameLim l z R Z A Z₀ A₀ V k₀) (hb : Tendsto b l (𝓝 b₀))
    (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun a => z a • form (R a) (Z a) (A a) (b a) (c a) (b a) (c a)) l
      (𝓝 ((b₀ * b₀) • V)) := by
  have h1 : ∀ a, z a • form (R a) (Z a) (A a) (b a) (c a) (b a) (c a) =
      (b a * b a) • (z a • R a) + z a • ((b a * c a + c a * b a) • Z a + (c a * c a) • A a) := by
    intro a
    simp only [form]
    module
  simp only [h1]
  have h2 := h.tz.smul ((((hb.mul hc).add (hc.mul hb)).smul h.tZ).add ((hc.mul hc).smul h.tA))
  rw [zero_smul] at h2
  simpa using ((hb.mul hb).smul h.tR).add h2

theorem quad_pos_of_zero (hA : A₀ ≠ 0) (hbc : b₀ ≠ 0 ∨ c₀ ≠ 0) (hb : b₀ = 0) :
    0 < quad Z₀ A₀ k₀ b₀ c₀ := by
  have hc : c₀ ≠ 0 := hbc.resolve_left (not_not.mpr hb)
  have hn : 0 < ‖A₀‖ := norm_pos_iff.mpr hA
  rw [quad, hb]
  have : 0 < c₀ ^ 2 * ‖A₀‖ ^ 2 := by positivity
  simpa using this

/-- A pure vector is not a nonpositive multiple of `A`. -/
theorem FrameLim.not_opposite [l.NeBot] (h : FrameLim l z R Z A Z₀ A₀ V k₀)
    (hb : Tendsto b l (𝓝 b₀)) (hc : Tendsto c l (𝓝 c₀)) (hbc : b₀ ≠ 0 ∨ c₀ ≠ 0)
    (hturn : V = 0 → 0 < quad Z₀ A₀ k₀ b₀ c₀) :
    ¬ ∀ᶠ a in l, ∃ s : ℝ, 0 ≤ s ∧
      form (R a) (Z a) (A a) (b a) (c a) (b a) (c a) = -(s • A a) := by
  intro hbad
  have h1 := h.tendsto_inner_form hb hc
  have h2 := h.tendsto_smul_form hb hc
  have hne : ∀ᶠ a in l, A a ≠ 0 := h.tA.eventually_ne h.ne
  have h3 : quad Z₀ A₀ k₀ b₀ c₀ ≤ 0 := by
    refine le_of_tendsto h1 ?_
    filter_upwards [hbad] with a ⟨s, hs, ha⟩
    rw [ha, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have : 0 ≤ s * ‖A a‖ ^ 2 := by positivity
    linarith
  rcases eq_or_ne b₀ 0 with hb0 | hb0
  · exact absurd h3 (not_le.mpr (quad_pos_of_zero h.ne hbc hb0))
  have hn : ‖A₀‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr h.ne)
  have h4 : Tendsto (fun a => (z a * (inner ℝ (form (R a) (Z a) (A a) (b a) (c a) (b a) (c a)) (A a) /
      ‖A a‖ ^ 2)) • A a) l (𝓝 0) := by
    have h5 := (h.tz.mul (h1.div (h.tA.norm.pow 2) hn)).smul h.tA
    rwa [zero_mul, zero_smul] at h5
  have h6 : (b₀ * b₀) • V = 0 := by
    refine tendsto_nhds_unique h2 (h4.congr' ?_)
    filter_upwards [hbad, hne] with a ⟨s, hs, ha⟩ hA
    have hA' : ‖A a‖ ≠ 0 := norm_ne_zero_iff.mpr hA
    rw [ha, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_smul]
    congr 1
    rw [neg_div, mul_div_assoc, div_self (pow_ne_zero 2 hA'), mul_one, neg_smul]
  have h7 : V = 0 := (smul_eq_zero.mp h6).resolve_left (mul_ne_zero hb0 hb0)
  exact absurd h3 (not_le.mpr (hturn h7))

/-- At a crossing one vector has positive products with `A` and with all pure vectors. -/
theorem FrameLim.exists_test (h : FrameLim l z R Z A Z₀ A₀ V k₀) :
    ∃ u : α → E 4, (∀ᶠ a in l, 0 < inner ℝ (u a) (A a)) ∧
      ∀ (b c : α → ℝ) (b₀ c₀ : ℝ), Tendsto b l (𝓝 b₀) → Tendsto c l (𝓝 c₀) → b₀ ≠ 0 →
        (V = 0 → 0 < quad Z₀ A₀ k₀ b₀ c₀) →
        ∀ᶠ a in l, 0 < inner ℝ (u a) (form (R a) (Z a) (A a) (b a) (c a) (b a) (c a)) := by
  have hA2 : 0 < inner ℝ A₀ A₀ := real_inner_self_pos.mpr h.ne
  by_cases hV : V = 0
  · refine ⟨A, (h.tA.inner h.tA).eventually_const_lt hA2, fun b c b₀ c₀ hb hc _ hq => ?_⟩
    filter_upwards [(h.tendsto_inner_form hb hc).eventually_const_lt (hq hV)] with a ha
    rwa [real_inner_comm]
  · refine ⟨fun _ => V + A₀, ?_, fun b c b₀ c₀ hb hc hb0 _ => ?_⟩
    · have h1 : Tendsto (fun a => inner ℝ (V + A₀) (A a)) l (𝓝 (inner ℝ (V + A₀) A₀)) :=
        tendsto_const_nhds.inner h.tA
      rw [inner_add_left, h.orth, zero_add] at h1
      exact h1.eventually_const_lt hA2
    · have h1 : Tendsto (fun a => inner ℝ (V + A₀)
          (z a • form (R a) (Z a) (A a) (b a) (c a) (b a) (c a))) l
          (𝓝 (inner ℝ (V + A₀) ((b₀ * b₀) • V))) :=
        tendsto_const_nhds.inner (h.tendsto_smul_form hb hc)
      have h2 : 0 < inner ℝ (V + A₀) ((b₀ * b₀) • V) := by
        rw [real_inner_smul_right, inner_add_left, real_inner_comm V A₀, h.orth, add_zero]
        exact mul_pos (mul_self_pos.mpr hb0) (real_inner_self_pos.mpr hV)
      filter_upwards [h1.eventually_const_lt h2, h.pos] with a ha hz
      rw [real_inner_smul_right] at ha
      exact (pos_iff_pos_of_mul_pos ha).mp hz

/-- The crossing test is positive near the limit. -/
theorem FrameLim.eventually_crossVal_pos (h : FrameLim l z R Z A Z₀ A₀ V k₀)
    (hb : Tendsto b l (𝓝 b₀)) (hc : Tendsto c l (𝓝 c₀)) (hb' : Tendsto b' l (𝓝 b₀'))
    (hc' : Tendsto c' l (𝓝 c₀')) (hb0 : b₀ ≠ 0) (hb0' : b₀' ≠ 0)
    (hturn : V = 0 → |b₀ * c₀' - c₀ * b₀'| * (‖b₀ • Z₀ + c₀ • A₀‖ + |b₀| * (1 + |k₀|)) <
      |b₀'| * (quad Z₀ A₀ k₀ b₀ c₀ / ‖A₀‖)) :
    ∀ᶠ a in l, 0 < crossVal (form (R a) (Z a) (A a) (b a) (c a) (b a) (c a))
      (form (R a) (Z a) (A a) (b' a) (c' a) (b' a) (c' a))
      (form (R a) (Z a) (A a) (b a) (c a) (b' a) (c' a)) := by
  have hL : Tendsto (fun a => |b a * c' a - c a * b' a| * (‖b a • Z a + c a • A a‖ +
      |b a| * (1 + |inner ℝ (R a) (A a) - ‖Z a‖ ^ 2|))) l
      (𝓝 (|b₀ * c₀' - c₀ * b₀'| * (‖b₀ • Z₀ + c₀ • A₀‖ + |b₀| * (1 + |k₀|)))) :=
    ((hb.mul hc').sub (hc.mul hb')).abs.mul ((((hb.smul h.tZ).add (hc.smul h.tA)).norm).add
      (hb.abs.mul (h.gauss.abs.const_add 1)))
  suffices hmain : ∀ᶠ a in l, |b a * c' a - c a * b' a| * (‖b a • Z a + c a • A a‖ +
      |b a| * (1 + |inner ℝ (R a) (A a) - ‖Z a‖ ^ 2|)) <
        |b' a| * ‖form (R a) (Z a) (A a) (b a) (c a) (b a) (c a)‖ by
    filter_upwards [hmain, hb.eventually_ne hb0] with a ha hba
    exact crossVal_form_pos hba ha
  by_cases hV : V = 0
  · have hn : ‖A₀‖ ≠ 0 := norm_ne_zero_iff.mpr h.ne
    have h1 := hb'.abs.mul ((h.tendsto_inner_form hb hc).div h.tA.norm hn)
    filter_upwards [hL.eventually_lt h1 (hturn hV), h.tA.eventually_ne h.ne] with a ha hA
    refine ha.trans_le (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [Pi.div_apply, div_le_iff₀ (norm_pos_iff.mpr hA)]
    exact real_inner_le_norm _ _
  · have h1 := h.tz.mul hL
    rw [zero_mul] at h1
    have h2 := hb'.abs.mul (h.tendsto_smul_form hb hc).norm
    have h3 : 0 < |b₀'| * ‖(b₀ * b₀) • V‖ :=
      mul_pos (abs_pos.mpr hb0') (norm_pos_iff.mpr (smul_ne_zero (mul_ne_zero hb0 hb0) hV))
    filter_upwards [h1.eventually_lt h2 h3, h.pos] with a ha hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hz, mul_left_comm |b' a|] at ha
    exact lt_of_mul_lt_mul_left ha hz.le

end SurfaceEmbedding.CrossingControl
