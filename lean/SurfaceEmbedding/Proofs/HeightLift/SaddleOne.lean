-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.HeightLift.SaddleTwo

@[expose] public section

/-!
# The lift at an orientable saddle

Each of the two arcs joins a half axis of one coordinate to a half axis of the other one. The level is
sent to a figure eight. On one side of the level it opens to one circle, and on the other side to two
circles.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

/-- The two loops of the figure eight. -/
noncomputable def arcI : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![fun t => (Real.sin (Real.pi * t), Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)),
    fun t => (-Real.sin (Real.pi * t), Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))]

/-- The lift near the saddle. -/
noncomputable def xiI (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin (Real.pi * (z.1 - z.2)), Real.cos (2 * Real.pi * (z.1 + z.2)),
    Real.sin (2 * Real.pi * (z.1 + z.2)))

theorem contDiff_arcI (k : Fin 2) : ContDiff ℝ ∞ (arcI k) := by
  fin_cases k <;> simp only [arcI, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> fun_prop

theorem contDiff_xiI : ContDiff ℝ ∞ xiI := by unfold xiI; fun_prop

/-- The inequality behind the star shape of the outer curve. -/
theorem outer_ineq {S D : ℝ} (hS : 0 < S) (hS4 : S < Real.pi / 4) (hD : |D| < S) :
    2 * |Real.sin D| * Real.cos (2 * S) < Real.cos D * Real.sin (2 * S) := by
  have hpi := Real.pi_pos
  have hsS : 0 < Real.sin S := Real.sin_pos_of_pos_of_lt_pi hS (by linarith)
  have hcS : 0 < Real.cos S := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1 : |Real.sin D| < Real.sin S := by
    rw [abs_lt] at hD ⊢
    constructor
    · rw [← Real.sin_neg]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hD.1
    · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hD.2
  have h2 : Real.cos S < Real.cos D := by
    rw [← Real.cos_abs D]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (abs_nonneg D) (by linarith) hD
  have h3 : 0 < Real.cos (2 * S) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h4 : Real.cos (2 * S) < Real.cos S * Real.cos S := by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq S]
  calc 2 * |Real.sin D| * Real.cos (2 * S) < 2 * Real.sin S * Real.cos (2 * S) := by nlinarith
    _ < 2 * Real.sin S * (Real.cos S * Real.cos S) := by nlinarith
    _ < Real.cos D * Real.sin (2 * S) := by
        rw [Real.sin_two_mul]
        have : 0 < 2 * Real.sin S * Real.cos S := by positivity
        nlinarith

theorem abs_sin_eq {u : ℝ} (hu : |u| ≤ Real.pi) : |Real.sin u| = Real.sin |u| := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h] at hu ⊢
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hu)
  · rw [abs_of_nonpos h] at hu ⊢
    rw [Real.sin_neg]
    exact abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith))

/-- The slope of the outer curve. -/
noncomputable def slope (z : ℝ × ℝ) : ℝ :=
  Real.sin (Real.pi * (z.1 - z.2)) / Real.sin (2 * (Real.pi * (z.1 + z.2)))

theorem slope_swap (x y : ℝ) : slope (y, x) = -slope (x, y) := by
  simp only [slope]
  rw [show Real.pi * (y - x) = -(Real.pi * (x - y)) by ring, Real.sin_neg, add_comm y x, neg_div]

theorem slope_neg (x y : ℝ) : slope (-x, -y) = slope (x, y) := by
  simp only [slope]
  rw [show Real.pi * (-x - -y) = -(Real.pi * (x - y)) by ring,
    show 2 * (Real.pi * (-x + -y)) = -(2 * (Real.pi * (x + y))) by ring, Real.sin_neg, Real.sin_neg,
    neg_div_neg_eq]

theorem slope_bounds {x y r : ℝ} (hr : r ≤ 1 / 16) (hx : x ∈ Ioo 0 r) (hy : y ∈ Ioo 0 r) :
    0 < Real.pi * (x + y) ∧ Real.pi * (x + y) < Real.pi / 4 ∧
      |Real.pi * (x - y)| < Real.pi * (x + y) := by
  have hpi := Real.pi_pos
  refine ⟨by have := hx.1; have := hy.1; positivity, by nlinarith [hx.2, hy.2], ?_⟩
  rw [abs_mul, abs_of_pos hpi]
  refine mul_lt_mul_of_pos_left ?_ hpi
  rw [abs_lt]; constructor <;> linarith [hx.1, hy.1]

theorem slope_mono {x x' y r : ℝ} (hr : r ≤ 1 / 16) (hx : x ∈ Ioo 0 r) (hx' : x' ∈ Ioo 0 r)
    (hy : y ∈ Ioo 0 r) (h : x < x') : slope (x, y) < slope (x', y) := by
  have hpi := Real.pi_pos
  have hd : ∀ u ∈ Ioo 0 r, HasDerivAt (fun u => slope (u, y))
      ((Real.cos (Real.pi * (u - y)) * Real.pi * Real.sin (2 * (Real.pi * (u + y))) -
        Real.sin (Real.pi * (u - y)) * (Real.cos (2 * (Real.pi * (u + y))) * (2 * Real.pi))) /
          Real.sin (2 * (Real.pi * (u + y))) ^ 2) u ∧ 0 < Real.sin (2 * (Real.pi * (u + y))) := by
    intro u hu
    obtain ⟨b1, b2, b3⟩ := slope_bounds hr hu hy
    have hs : 0 < Real.sin (2 * (Real.pi * (u + y))) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    refine ⟨?_, hs⟩
    have a1 : HasDerivAt (fun u : ℝ => Real.pi * (u - y)) Real.pi u := by
      have := ((hasDerivAt_id u).sub_const y).const_mul Real.pi
      rw [mul_one] at this
      exact this
    have a2 : HasDerivAt (fun u : ℝ => 2 * (Real.pi * (u + y))) (2 * Real.pi) u := by
      have := (((hasDerivAt_id u).add_const y).const_mul Real.pi).const_mul 2
      rw [mul_one] at this
      exact this
    exact a1.sin.div a2.sin hs.ne'
  have hm : StrictMonoOn (fun u => slope (u, y)) (Ioo 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun u hu => (hd u hu).1.continuousAt.continuousWithinAt) fun u hu => ?_
    rw [interior_Ioo] at hu
    rw [(hd u hu).1.deriv]
    obtain ⟨b1, b2, b3⟩ := slope_bounds hr hu hy
    have h1 := outer_ineq b1 b2 b3
    have h3 : 0 < Real.cos (2 * (Real.pi * (u + y))) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h2 : 2 * Real.sin (Real.pi * (u - y)) * Real.cos (2 * (Real.pi * (u + y))) ≤
        2 * |Real.sin (Real.pi * (u - y))| * Real.cos (2 * (Real.pi * (u + y))) := by
      have := le_abs_self (Real.sin (Real.pi * (u - y)))
      nlinarith
    refine div_pos ?_ (pow_pos (hd u hu).2 2)
    nlinarith
  exact hm hx hx' h

/-- The slope is injective on each branch of a level. -/
theorem slope_inj {x y x' y' r : ℝ} (hr : r ≤ 1 / 16) (hx : x ∈ Ioo 0 r) (hx' : x' ∈ Ioo 0 r)
    (hy : y ∈ Ioo 0 r) (hy' : y' ∈ Ioo 0 r) (h : x < x') (hyy : y' < y) :
    slope (x, y) < slope (x', y') := by
  have h1 := slope_mono hr hx hx' hy h
  have h2 := slope_mono hr hy' hy hx' hyy
  rw [slope_swap x' y', slope_swap x' y] at h2
  linarith

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

section Main

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] {h : M → ℝ} {c : ℝ} {s : M}
  {x y : M → ℝ} {A B : ℝ → ℝ} {σ : ℝ} {K₀ : Set M} {β : Fin 2 → ℝ → M}

/-- The side of the level with one circle. -/
theorem sideI_one (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) (D : SadData h c s x y A B σ K₀ β)
    (hreg : ∀ q, h q = c → q ≠ s → Reg h q) {X : M → ℝ × ℝ × ℝ} (hX : ∀ p, SmF (fun _ => X) 0 p)
    (hXa : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, X (β k t) = arcI k t)
    (hXs : ∀ᶠ q in 𝓝 s, X q = xiI (x q, y q)) {s' : ℝ} (hs' : s' * σ = 1) :
    SideOK h c s' K₀ X ∧ (∀ p ∈ K₀, p ≠ s → Nice h (fun _ q => nrm (projA 0 (X q))) 0 p) ∧
      ∀ p ∈ K₀, ∀ p' ∈ K₀, p ≠ s → p' ≠ s → nrm (projA 0 (X p)) = nrm (projA 0 (X p')) → p = p' := by
  have hpi := Real.pi_pos
  obtain ⟨r, hr, hr16, ⟨A1, A2, A3, A4⟩, ⟨B1, B2, B3, B4⟩, hbox⟩ := D.near
  set e : M → ℝ × ℝ := fun q => nrm (projA 0 (X q)) with he
  have hproj : ∀ v : ℝ × ℝ × ℝ, projA 0 v = (v.1, v.2.2) := fun v => by simp [projA]
  set P : M → Prop := fun q => (x q ∈ Ioo (-r) r ∧ y q ∈ Ioo (-r) r) ∧
    h q - c = σ * (A (x q) * B (y q)) ∧ X q = xiI (x q, y q) with hP
  have hPs : ∀ᶠ q in 𝓝 s, P q := (hbox r hr).and (D.height.and hXs)
  have hsg : ∀ q, P q → 0 < s' * (h q - c) → (0 < x q ∧ 0 < y q ∧ 0 < A (x q) ∧ 0 < B (y q)) ∨
      (x q < 0 ∧ y q < 0 ∧ A (x q) < 0 ∧ B (y q) < 0) := by
    intro q hq hside
    have h1 := signs_of_pos (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) ⟨A3, A4⟩ D.A0 ⟨B3, B4⟩ D.B0
      hq.1.1 hq.1.2 (by rw [hq.2.1, ← mul_assoc, hs'] at hside; exact hside)
    simpa only [one_mul] using h1
  -- the angles on this side
  have hang : ∀ q, P q → 0 < s' * (h q - c) →
      |Real.pi * (x q + y q)| < Real.pi / 4 ∧ |Real.pi * (x q - y q)| < |Real.pi * (x q + y q)| := by
    intro q hq hside
    obtain ⟨b1, -⟩ := angle_bounds (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) hr16 hq.1.1 hq.1.2
    rw [one_mul] at b1
    refine ⟨b1, ?_⟩
    rw [abs_mul, abs_mul, abs_of_pos hpi]
    refine mul_lt_mul_of_pos_left ?_ hpi
    rcases hsg q hq hside with h1 | h1
    · rw [abs_of_pos (by linarith [h1.1, h1.2.1] : 0 < x q + y q), abs_lt]
      constructor <;> linarith [h1.1, h1.2.1]
    · rw [abs_of_neg (by linarith [h1.1, h1.2.1] : x q + y q < 0), abs_lt]
      constructor <;> linarith [h1.1, h1.2.1]
  have hsinne : ∀ q, P q → 0 < s' * (h q - c) → Real.sin (2 * (Real.pi * (x q + y q))) ≠ 0 := by
    intro q hq hside
    obtain ⟨b1, b2⟩ := hang q hq hside
    have h1 : 0 < |Real.pi * (x q + y q)| := lt_of_le_of_lt (abs_nonneg _) b2
    have h2 : Real.pi * (x q + y q) ≠ 0 := abs_pos.mp h1
    obtain ⟨b3, b4⟩ := abs_lt.mp b1
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hwval : ∀ q, P q → projA 0 (X q) = (Real.sin (Real.pi * (x q - y q)),
      Real.sin (2 * (Real.pi * (x q + y q)))) := by
    intro q hq
    rw [hproj, hq.2.2]
    simp only [xiI, mul_assoc]
  have hval0 : ∀ q, P q → 0 < s' * (h q - c) → projA 0 (X q) ≠ 0 := by
    intro q hq hside h0
    rw [hwval q hq] at h0
    exact hsinne q hq hside (congrArg Prod.snd h0)
  -- along the arcs
  have harc : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ (k = 0 ↔ η = 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, projA 0 (X (β k t)) = (η * Real.sin (Real.pi * t),
        2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t)) := by
    intro k _ _
    have h2 : ∀ t : ℝ, Real.sin (2 * Real.pi * t) = 2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) :=
      fun t => by rw [mul_assoc, Real.sin_two_mul]
    fin_cases k
    · refine ⟨1, Or.inl rfl, by simp, fun t ht => ?_⟩
      change projA 0 (X (β 0 t)) = _
      rw [hproj, hXa 0 t ht]
      simp [arcI, h2]
    · refine ⟨-1, Or.inr rfl, by norm_num, fun t ht => ?_⟩
      change projA 0 (X (β 1 t)) = _
      rw [hproj, hXa 1 t ht]
      simp [arcI, h2]
  have hX1 : ∀ p ∈ K₀, p ≠ s → (X p).1 ≠ 0 := by
    intro p hp hps
    obtain ⟨k, t, ht, rfl⟩ := D.cover p hp hps
    obtain ⟨η, hη, -, hv⟩ := harc k t ht
    have h1 : (X (β k t)).1 = η * Real.sin (Real.pi * t) := congrArg Prod.fst (hv t ht)
    rw [h1]
    refine mul_ne_zero ?_ (sin_pi_pos ht).ne'
    rcases hη with h | h <;> rw [h] <;> norm_num
  have hne : ∀ p ∈ K₀, p ≠ s → projA 0 (X p) ≠ 0 := fun p hp hps h0 => by
    rw [hproj] at h0
    exact hX1 p hp hps (congrArg Prod.fst h0)
  have hesm : ∀ p, projA 0 (X p) ≠ 0 → SmF (fun _ => e) 0 p := fun p hp =>
    (hX p).comp_smooth (eventually_contDiffAt_nrm_projA hp)
  have hXc : ∀ p, ContinuousAt X p := fun p => (hX p).of_const.self_of_nhds.continuousAt
  have hratio : ∀ {q}, projA 0 (X q) ≠ 0 → (e q).2 / (e q).1 = (X q).2.2 / (X q).1 ∧
      (e q).1 / (e q).2 = (X q).1 / (X q).2.2 := by
    intro q hq
    have h1 := (Real.sqrt_pos.mpr (sq_add_sq_pos hq)).ne'
    simp only [he, nrm]
    rw [div_div_div_cancel_right₀ h1, div_div_div_cancel_right₀ h1, hproj]
    exact ⟨rfl, rfl⟩
  have c1 : ∀ p ∈ K₀, p ≠ s → Nice h (fun _ => e) 0 p := by
    intro p hp hps
    have hsm := hesm p (hne p hp hps)
    have hp1 := hX1 p hp hps
    have hu : SmF (fun _ q => (X q).2.2 / (X q).1) 0 p := by
      refine (hX p).comp_smooth (f := fun v : ℝ × ℝ × ℝ => v.2.2 / v.1) ?_
      filter_upwards [continuousAt_fst.eventually_ne hp1] with v hv
      exact ContDiffAt.div (by fun_prop) (by fun_prop) hv
    have hN : Nice h (fun _ q => (X q).2.2 / (X q).1) 0 p := by
      obtain ⟨k, t, ht, rfl⟩ := D.cover p hp hps
      obtain ⟨η, hη, -, hv⟩ := harc k t ht
      have hη0 : η ≠ 0 := by rcases hη with h | h <;> rw [h] <;> norm_num
      refine D.nice_arc hh hreg ht hu (f := fun t => 2 / η * Real.cos (Real.pi * t)) (fun t ht => ?_)
        ((hasDerivAt_pi_mul t).cos.const_mul (2 / η)) ?_
      · have h1 : (X (β k t)).1 = η * Real.sin (Real.pi * t) := congrArg Prod.fst (hv t ht)
        have h2 := hv t ht
        rw [hproj] at h2
        have h3 : (X (β k t)).2.2 = 2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) :=
          congrArg Prod.snd h2
        have h4 := (sin_pi_pos ht).ne'
        rw [h1, h3]
        field_simp
      · exact mul_ne_zero (div_ne_zero two_ne_zero hη0)
          (mul_ne_zero (neg_ne_zero.mpr (sin_pi_pos ht).ne') hpi.ne')
    have he1 : (e p).1 ≠ 0 := by
      have h1 := (Real.sqrt_pos.mpr (sq_add_sq_pos (hne p hp hps))).ne'
      exact div_ne_zero hp1 h1
    refine Nice.recover hN hsm (R := fun v => v.2.2.2 / v.2.2.1) ?_ ?_
    · have h1 : ∀ᶠ v : ℝ × ℝ × (ℝ × ℝ) in 𝓝 (0, h p, e p), v.2.2.1 ≠ 0 :=
        (by fun_prop : ContinuousAt (fun v : ℝ × ℝ × (ℝ × ℝ) => v.2.2.1) (0, h p, e p)).eventually_ne he1
      filter_upwards [h1] with v hv
      exact ContDiffAt.div (by fun_prop) (by fun_prop) hv
    · refine eventually_snd (P := fun q => (e q).2 / (e q).1 = (X q).2.2 / (X q).1) ?_
      filter_upwards [(hXc p).fst.eventually_ne hp1] with q hq
      exact (hratio fun h0 => hq (by rw [hproj] at h0; exact congrArg Prod.fst h0)).1
  have c2 : ∀ p ∈ K₀, ∀ p' ∈ K₀, p ≠ s → p' ≠ s → e p = e p' → p = p' := by
    intro p hp p' hp' hps hps' hee
    obtain ⟨k, hk, k1, k2⟩ := exists_pos_of_nrm_eq (hne p hp hps) (hne p' hp' hps') hee
    obtain ⟨i, t, ht, rfl⟩ := D.cover p hp hps
    obtain ⟨i', t', ht', rfl⟩ := D.cover p' hp' hps'
    obtain ⟨η, hη, hi, hv⟩ := harc i t ht
    obtain ⟨η', hη', hi', hv'⟩ := harc i' t' ht'
    rw [hv t ht, hv' t' ht'] at k1 k2
    simp only at k1 k2
    have s1 := sin_pi_pos ht
    have s2 := sin_pi_pos ht'
    have hηη : η = η' := by
      have := mul_pos hk s1
      rcases hη with h | h <;> rcases hη' with h' | h' <;> rw [h, h'] at k1 ⊢ <;> nlinarith
    have hii : i = i' := by
      have h1 : i = 0 ↔ i' = 0 := by rw [hi, hi', hηη]
      omega
    subst hii
    rw [hηη] at k1
    have hη0 : η' ≠ 0 := by rcases hη' with h | h <;> rw [h] <;> norm_num
    have k3 : Real.sin (Real.pi * t') = k * Real.sin (Real.pi * t) :=
      mul_left_cancel₀ hη0 (by linarith)
    rw [k3] at k2
    have k4 : Real.cos (Real.pi * t) = Real.cos (Real.pi * t') := by
      refine mul_left_cancel₀ (mul_pos (mul_pos two_pos hk) s1).ne' ?_
      linarith
    rw [cos_pi_inj ht ht' k4]
  refine ⟨Or.inl ⟨0, ?_, sideData_of hh c1 c2 ?_ ?_ ?_⟩, c1, c2⟩
  · intro p hp
    by_cases hps : p = s
    · rw [hps]
      filter_upwards [hPs] with q hq hside using hval0 q hq hside
    · have h1 : ContinuousAt (fun q => projA 0 (X q)) p :=
        (contDiff_projA 0).continuous.continuousAt.comp (hXc p)
      filter_upwards [h1.eventually_ne (hne p hp hps)] with q hq _ using hq
  · -- an immersion near the saddle
    filter_upwards [hPs.eventually_nhds, D.nice_jac hh] with q hq hjac hside
    have hq0 := hq.self_of_nhds
    have hsideo : ∀ᶠ q' in 𝓝 q, 0 < s' * (h q' - c) :=
      (continuous_const.mul (hh.continuous.sub continuous_const)).continuousAt.eventually_mem
        (Ioi_mem_nhds hside)
    obtain ⟨b1, b2⟩ := hang q hq0 hside
    have hs0 := hsinne q hq0 hside
    set S := Real.pi * (x q + y q) with hS
    set δ := Real.pi * (x q - y q) with hδ
    have hUd : HasFDerivAt slope
        ((Real.pi / Real.sin (2 * S) ^ 2 * (Real.cos δ * Real.sin (2 * S) -
          2 * Real.sin δ * Real.cos (2 * S))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-(Real.pi / Real.sin (2 * S) ^ 2 * (Real.cos δ * Real.sin (2 * S) +
          2 * Real.sin δ * Real.cos (2 * S)))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x q, y q) := by
      have l1 : HasFDerivAt (fun z : ℝ × ℝ => Real.pi * (z.1 - z.2))
          (Real.pi • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) (x q, y q) :=
        (hasFDerivAt_fst.sub hasFDerivAt_snd).const_mul Real.pi
      have l2 : HasFDerivAt (fun z : ℝ × ℝ => 2 * (Real.pi * (z.1 + z.2)))
          ((2 : ℝ) • (Real.pi • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)))
            (x q, y q) :=
        ((hasFDerivAt_fst.add hasFDerivAt_snd).const_mul Real.pi).const_mul 2
      have l3 := (l1.sin.mul (HasDerivAt.comp_hasFDerivAt (x q, y q) (hasDerivAt_inv hs0)
        l2.sin)).congr_of_eventuallyEq (f₁ := slope)
        (Eventually.of_forall fun z => div_eq_mul_inv _ _)
      refine l3.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      change Real.sin δ * (-(Real.sin (2 * S) ^ 2)⁻¹ * (Real.cos (2 * S) *
          (2 * (Real.pi * (v.1 + v.2))))) + (Real.sin (2 * S))⁻¹ *
          (Real.cos δ * (Real.pi * (v.1 - v.2))) =
        Real.pi / Real.sin (2 * S) ^ 2 * (Real.cos δ * Real.sin (2 * S) -
          2 * Real.sin δ * Real.cos (2 * S)) * v.1 +
        -(Real.pi / Real.sin (2 * S) ^ 2 * (Real.cos δ * Real.sin (2 * S) +
          2 * Real.sin δ * Real.cos (2 * S))) * v.2
      field_simp
      ring
    have hUs : ∀ᶠ z in 𝓝 (x q, y q), ContDiffAt ℝ ∞ slope z := by
      have h1 : ContinuousAt (fun z : ℝ × ℝ => Real.sin (2 * (Real.pi * (z.1 + z.2)))) (x q, y q) := by
        fun_prop
      filter_upwards [h1.eventually_ne hs0] with z hz
      exact ContDiffAt.div (by fun_prop) (by fun_prop) hz
    have hdet : deriv A (x q) * B (y q) * (-(Real.pi / Real.sin (2 * S) ^ 2 *
          (Real.cos δ * Real.sin (2 * S) + 2 * Real.sin δ * Real.cos (2 * S)))) -
        A (x q) * deriv B (y q) * (Real.pi / Real.sin (2 * S) ^ 2 * (Real.cos δ * Real.sin (2 * S) -
          2 * Real.sin δ * Real.cos (2 * S))) ≠ 0 := by
      have hk : 0 < Real.pi / Real.sin (2 * S) ^ 2 := by positivity
      have a1 := A2 _ hq0.1.1
      have a2 := B2 _ hq0.1.2
      have e1 : deriv A (x q) * B (y q) * (-(Real.pi / Real.sin (2 * S) ^ 2 *
          (Real.cos δ * Real.sin (2 * S) + 2 * Real.sin δ * Real.cos (2 * S)))) -
          A (x q) * deriv B (y q) * (Real.pi / Real.sin (2 * S) ^ 2 * (Real.cos δ * Real.sin (2 * S) -
          2 * Real.sin δ * Real.cos (2 * S))) =
          -((Real.pi / Real.sin (2 * S) ^ 2) * (deriv A (x q) * (B (y q) *
            (Real.cos δ * Real.sin (2 * S) + 2 * Real.sin δ * Real.cos (2 * S))) +
            deriv B (y q) * (A (x q) *
            (Real.cos δ * Real.sin (2 * S) - 2 * Real.sin δ * Real.cos (2 * S))))) := by ring
      rw [e1]
      refine neg_ne_zero.mpr (mul_ne_zero hk.ne' (ne_of_gt ?_))
      obtain ⟨b3, b4⟩ := abs_lt.mp b1
      rcases hsg q hq0 hside with h1 | h1
      · have hSp : 0 < S := by have := h1.1; have := h1.2.1; positivity
        rw [abs_of_pos hSp] at b2
        have g := outer_ineq hSp b4 b2
        have hc2 : 0 < Real.cos (2 * S) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        have g1 := abs_le.mp (le_refl |Real.sin δ|)
        have p1 : 0 < Real.cos δ * Real.sin (2 * S) + 2 * Real.sin δ * Real.cos (2 * S) := by
          nlinarith [g1.1]
        have p2 : 0 < Real.cos δ * Real.sin (2 * S) - 2 * Real.sin δ * Real.cos (2 * S) := by
          nlinarith [g1.2]
        have := mul_pos a1 (mul_pos h1.2.2.2 p1)
        have := mul_pos a2 (mul_pos h1.2.2.1 p2)
        linarith
      · have hSn : S < 0 := by
          have := h1.1; have := h1.2.1
          exact mul_neg_of_pos_of_neg hpi (by linarith)
        rw [abs_of_neg hSn] at b2
        have g := outer_ineq (S := -S) (D := δ) (by linarith) (by linarith) b2
        rw [show 2 * -S = -(2 * S) by ring, Real.sin_neg, Real.cos_neg] at g
        have hc2 : 0 < Real.cos (2 * S) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        have g1 := abs_le.mp (le_refl |Real.sin δ|)
        have p1 : Real.cos δ * Real.sin (2 * S) + 2 * Real.sin δ * Real.cos (2 * S) < 0 := by
          nlinarith [g1.2]
        have p2 : Real.cos δ * Real.sin (2 * S) - 2 * Real.sin δ * Real.cos (2 * S) < 0 := by
          nlinarith [g1.1]
        have := mul_pos a1 (mul_pos_of_neg_of_neg h1.2.2.2 p1)
        have := mul_pos a2 (mul_pos_of_neg_of_neg h1.2.2.1 p2)
        linarith
    have hN := hjac _ _ _ hUs hUd hdet
    have hw := hval0 q hq0 hside
    have he2 : (e q).2 ≠ 0 := by
      have h1 := (Real.sqrt_pos.mpr (sq_add_sq_pos hw)).ne'
      refine div_ne_zero ?_ h1
      rw [hwval q hq0]
      exact hs0
    refine Nice.recover hN (hesm q hw) (R := fun v => v.2.2.1 / v.2.2.2) ?_ ?_
    · have h1 : ∀ᶠ v : ℝ × ℝ × (ℝ × ℝ) in 𝓝 (0, h q, e q), v.2.2.2 ≠ 0 :=
        (by fun_prop : ContinuousAt (fun v : ℝ × ℝ × (ℝ × ℝ) => v.2.2.2) (0, h q, e q)).eventually_ne he2
      filter_upwards [h1] with v hv
      exact ContDiffAt.div (by fun_prop) (by fun_prop) hv
    · refine eventually_snd (P := fun q' => (e q').1 / (e q').2 = slope (x q', y q')) ?_
      filter_upwards [hq, hsideo] with q' h1 h2
      have h3 := hwval q' h1
      rw [(hratio (hval0 q' h1 h2)).2]
      rw [hproj] at h3
      have h4 : (X q').1 = Real.sin (Real.pi * (x q' - y q')) := congrArg Prod.fst h3
      have h5 : (X q').2.2 = Real.sin (2 * (Real.pi * (x q' + y q'))) := congrArg Prod.snd h3
      rw [h4, h5]
      rfl
  · -- injective near the saddle
    filter_upwards [(continuous_fst.tendsto (s, s)).eventually hPs,
      (continuous_snd.tendsto (s, s)).eventually hPs, D.inj] with z h1 h2 h3 hside hz he'
    have hside2 : 0 < s' * (h z.2 - c) := by rw [← hz]; exact hside
    obtain ⟨k, hk, k1, k2⟩ := exists_pos_of_nrm_eq (hval0 _ h1 hside) (hval0 _ h2 hside2) he'
    rw [hwval _ h1, hwval _ h2] at k1 k2
    simp only at k1 k2
    have n1 := hsinne _ h1 hside
    have hsl : slope (x z.1, y z.1) = slope (x z.2, y z.2) := by
      simp only [slope, k1, k2]
      rw [mul_div_mul_left _ _ hk.ne']
    have hσ0 : σ ≠ 0 := by rcases D.sgn with h | h <;> rw [h] <;> norm_num
    have hAB : A (x z.1) * B (y z.1) = A (x z.2) * B (y z.2) := by
      refine mul_left_cancel₀ hσ0 ?_
      rw [← h1.2.1, ← h2.2.1, hz]
    have sgnS : ∀ q, P q → 0 < s' * (h q - c) → (0 < x q ∧ 0 < y q → 0 < Real.sin (2 * (Real.pi * (x q + y q)))) ∧
        (x q < 0 ∧ y q < 0 → Real.sin (2 * (Real.pi * (x q + y q))) < 0) := by
      intro q hq hs
      obtain ⟨b3, b4⟩ := abs_lt.mp (hang q hq hs).1
      refine ⟨fun ⟨m1, m2⟩ => Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith),
        fun ⟨m1, m2⟩ => Real.sin_neg_of_neg_of_neg_pi_lt ?_ (by linarith)⟩
      have := mul_neg_of_pos_of_neg hpi (by linarith : x q + y q < 0)
      linarith
    have t1 := sgnS _ h1 hside
    have t2 := sgnS _ h2 hside2
    have one : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
    have hxx : x z.1 = x z.2 := by
      rcases hsg _ h1 hside with g1 | g1 <;> rcases hsg _ h2 hside2 with g2 | g2
      · have ix1 : x z.1 ∈ Ioo 0 r := ⟨g1.1, h1.1.1.2⟩
        have iy1 : y z.1 ∈ Ioo 0 r := ⟨g1.2.1, h1.1.2.2⟩
        have ix2 : x z.2 ∈ Ioo 0 r := ⟨g2.1, h2.1.1.2⟩
        have iy2 : y z.2 ∈ Ioo 0 r := ⟨g2.2.1, h2.1.2.2⟩
        rcases lt_trichotomy (x z.1) (x z.2) with hl | hl | hl
        · exfalso
          have := branch_anti one A1 B1 h1.1.1 h1.1.2 h2.1.1 h2.1.2
            (Or.inl ⟨g1.2.2.1, by linarith [g1.2.2.2], g2.2.2.1, by linarith [g2.2.2.2]⟩) hAB hl
          rw [one_mul, one_mul] at this
          exact (slope_inj hr16 ix1 ix2 iy1 iy2 hl this).ne hsl
        · exact hl
        · exfalso
          have := branch_anti one A1 B1 h2.1.1 h2.1.2 h1.1.1 h1.1.2
            (Or.inl ⟨g2.2.2.1, by linarith [g2.2.2.2], g1.2.2.1, by linarith [g1.2.2.2]⟩) hAB.symm hl
          rw [one_mul, one_mul] at this
          exact (slope_inj hr16 ix2 ix1 iy2 iy1 hl this).ne hsl.symm
      · exfalso
        have m1 := t1.1 ⟨g1.1, g1.2.1⟩
        have m2 := t2.2 ⟨g2.1, g2.2.1⟩
        rw [k2] at m2
        exact absurd m2 (not_lt.mpr (mul_pos hk m1).le)
      · exfalso
        have m1 := t1.2 ⟨g1.1, g1.2.1⟩
        have m2 := t2.1 ⟨g2.1, g2.2.1⟩
        rw [k2] at m2
        exact absurd m2 (not_lt.mpr (mul_neg_of_pos_of_neg hk m1).le)
      · have ix1 : -x z.1 ∈ Ioo 0 r := ⟨by linarith [g1.1], by linarith [h1.1.1.1]⟩
        have iy1 : -y z.1 ∈ Ioo 0 r := ⟨by linarith [g1.2.1], by linarith [h1.1.2.1]⟩
        have ix2 : -x z.2 ∈ Ioo 0 r := ⟨by linarith [g2.1], by linarith [h2.1.1.1]⟩
        have iy2 : -y z.2 ∈ Ioo 0 r := ⟨by linarith [g2.2.1], by linarith [h2.1.2.1]⟩
        rw [← slope_neg (x z.1), ← slope_neg (x z.2)] at hsl
        rcases lt_trichotomy (x z.1) (x z.2) with hl | hl | hl
        · exfalso
          have := branch_anti one A1 B1 h1.1.1 h1.1.2 h2.1.1 h2.1.2
            (Or.inr ⟨g1.2.2.1, by linarith [g1.2.2.2], g2.2.2.1, by linarith [g2.2.2.2]⟩) hAB hl
          rw [one_mul, one_mul] at this
          exact (slope_inj hr16 ix2 ix1 iy2 iy1 (by linarith) (by linarith)).ne hsl.symm
        · exact hl
        · exfalso
          have := branch_anti one A1 B1 h2.1.1 h2.1.2 h1.1.1 h1.1.2
            (Or.inr ⟨g2.2.2.1, by linarith [g2.2.2.2], g1.2.2.1, by linarith [g1.2.2.2]⟩) hAB.symm hl
          rw [one_mul, one_mul] at this
          exact (slope_inj hr16 ix1 ix2 iy1 iy2 (by linarith) (by linarith)).ne hsl
    refine h3 hxx ?_
    have hA0 : A (x z.1) ≠ 0 := by
      rcases hsg _ h1 hside with g | g
      · exact g.2.2.1.ne'
      · exact g.2.2.1.ne
    rw [← hxx] at hAB
    exact B1.injOn h1.1.2 h2.1.2 (mul_left_cancel₀ hA0 hAB)
  · -- the saddle and another point
    intro p hp hps
    obtain ⟨ρ, hρ1, hρ2⟩ : ∃ ρ < 1, |(X p).2.2| < 2 * ρ * |(X p).1| := by
      obtain ⟨k, t, ht, rfl⟩ := D.cover p hp hps
      obtain ⟨η, hη, -, hv⟩ := harc k t ht
      have h2 := hv t ht
      rw [hproj] at h2
      have h3 : (X (β k t)).1 = η * Real.sin (Real.pi * t) := congrArg Prod.fst h2
      have h4 : (X (β k t)).2.2 = 2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) :=
        congrArg Prod.snd h2
      have hsc := sin_pi_pos ht
      have hηa : |η| = 1 := by rcases hη with h | h <;> rw [h] <;> norm_num
      have hcos : |Real.cos (Real.pi * t)| < 1 := by
        rw [← sq_lt_one_iff_abs_lt_one]
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
      refine ⟨(1 + |Real.cos (Real.pi * t)|) / 2, by linarith, ?_⟩
      rw [h3, h4, abs_mul, abs_mul, abs_mul, hηa, one_mul, abs_two, abs_of_pos hsc]
      nlinarith
    have h1 : ∀ᶠ q in 𝓝 p, |(X q).2.2| < 2 * ρ * |(X q).1| ∧ (X q).1 ≠ 0 := by
      have h2 : ContinuousAt (fun q => 2 * ρ * |(X q).1| - |(X q).2.2|) p :=
        (continuousAt_const.mul (hXc p).fst.abs).sub (hXc p).snd.snd.abs
      filter_upwards [h2.eventually_mem (Ioi_mem_nhds (by change (0 : ℝ) < _; linarith)),
        (hXc p).fst.eventually_ne (hX1 p hp hps)] with q a b
      exact ⟨by have : (0 : ℝ) < 2 * ρ * |(X q).1| - |(X q).2.2| := a; linarith, b⟩
    have h2 : ∀ᶠ q in 𝓝 s, ρ < Real.cos (Real.pi * (x q + y q)) := by
      have h4 : Continuous fun z : ℝ × ℝ => Real.cos (Real.pi * (z.1 + z.2)) := by fun_prop
      have h5 := (h4.tendsto 0).comp D.tendsto
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero, mul_zero, Real.cos_zero] at h5
      exact h5.eventually_mem (Ioi_mem_nhds hρ1)
    filter_upwards [(continuous_fst.tendsto (s, p)).eventually (hPs.and h2),
      (continuous_snd.tendsto (s, p)).eventually h1] with z k1 k2 hside hee
    have hw2 : projA 0 (X z.2) ≠ 0 := fun h0 => k2.2 (by rw [hproj] at h0; exact congrArg Prod.fst h0)
    obtain ⟨k, hk, m1, m2⟩ := exists_pos_of_nrm_eq (hval0 _ k1.1 hside) hw2 hee
    rw [hwval _ k1.1, hproj] at m1 m2
    simp only at m1 m2
    obtain ⟨b1, b2⟩ := hang _ k1.1 hside
    set S := Real.pi * (x z.1 + y z.1) with hS
    set δ := Real.pi * (x z.1 - y z.1) with hδ
    have hρc : ρ < Real.cos S := k1.2
    have hcS := cos_pos_of_abs b1
    have hsS : |Real.sin δ| ≤ |Real.sin S| := by
      rw [abs_sin_eq (by linarith : |δ| ≤ Real.pi), abs_sin_eq (by linarith : |S| ≤ Real.pi)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg δ]) (by linarith) b2.le
    have h7 := k2.1
    rw [m1, m2, Real.sin_two_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hk, abs_two,
      abs_of_pos hcS] at h7
    have h8 : ρ * |Real.sin δ| ≤ |Real.sin S| * Real.cos S := by
      rcases le_or_gt ρ 0 with h9 | h9
      · have := abs_nonneg (Real.sin δ)
        have := mul_nonneg (abs_nonneg (Real.sin S)) hcS.le
        nlinarith
      · calc ρ * |Real.sin δ| ≤ ρ * |Real.sin S| := mul_le_mul_of_nonneg_left hsS h9.le
          _ ≤ Real.cos S * |Real.sin S| := mul_le_mul_of_nonneg_right hρc.le (abs_nonneg _)
          _ = _ := mul_comm _ _
    nlinarith

end Main

end SurfaceEmbedding.HeightLift
