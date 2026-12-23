-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.HeightLift.Coords

@[expose] public section

/-!
# The lift at a nonorientable saddle

Each of the two arcs joins the two halves of one axis. The level is sent to two circles in different
planes that touch at the saddle. On both sides of the level one projection of the lift is star-shaped.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

theorem nrm_scaled {a b k : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hk : k ≠ 0) :
    nrm (k * a, k * b) = (k / |k| * a, k / |k| * b) := by
  have h1 : √((k * a) ^ 2 + (k * b) ^ 2) = |k| := by
    rw [show (k * a) ^ 2 + (k * b) ^ 2 = k ^ 2 * (a ^ 2 + b ^ 2) by ring, hab, mul_one, Real.sqrt_sq_eq_abs]
  simp only [nrm, h1]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem nrm_scaled_pos {a b k : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hk : 0 < k) :
    nrm (k * a, k * b) = (a, b) := by
  rw [nrm_scaled hab hk.ne', abs_of_pos hk, div_self hk.ne', one_mul, one_mul]

theorem nrm_scaled_neg {a b k : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hk : k < 0) :
    nrm (k * a, k * b) = (-a, -b) := by
  rw [nrm_scaled hab hk.ne, abs_of_neg hk, div_neg, div_self hk.ne, neg_one_mul, neg_one_mul]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

theorem SmF.comp_smooth {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {X : M → V} {f : V → W} {τ : ℝ} {p : M} (hX : SmF (fun _ => X) τ p)
    (hf : ∀ᶠ v in 𝓝 (X p), ContDiffAt ℝ ∞ f v) : SmF (fun _ q => f (X q)) τ p := by
  have h1 := hX.of_const
  have h2 : ContinuousAt X p := h1.self_of_nhds.continuousAt
  refine smF_const ?_
  filter_upwards [h1, h2.eventually hf] with q a b
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, V)) q (g := f) (f := X) b.contMDiffAt a

omit [ChartedSpace (E 2) M] in
theorem eventually_snd {P : M → Prop} {τ : ℝ} {p : M} (h : ∀ᶠ q in 𝓝 p, P q) :
    ∀ᶠ z : ℝ × M in 𝓝 (τ, p), P z.2 :=
  (continuous_snd.tendsto (τ, p)).eventually h

theorem eventually_contDiffAt_nrm_projA {μ : ℝ} {v : ℝ × ℝ × ℝ} (hv : projA μ v ≠ 0) :
    ∀ᶠ w in 𝓝 v, ContDiffAt ℝ ∞ (fun w => nrm (projA μ w)) w := by
  filter_upwards [(contDiff_projA μ).continuous.continuousAt.eventually_ne hv] with w hw
  exact (contDiffAt_nrm hw).comp w (contDiff_projA μ).contDiffAt

/-- The angle of the parameter `t` of an arc. -/
theorem sin_pi_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < Real.sin (Real.pi * t) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])

theorem cos_pi_inj {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (h : Real.cos (Real.pi * t) = Real.cos (Real.pi * t')) : t = t' := by
  have hpi := Real.pi_pos
  have h1 := Real.injOn_cos (⟨(mul_pos hpi ht.1).le, by nlinarith [ht.2]⟩ : Real.pi * t ∈ Icc 0 Real.pi)
    (⟨(mul_pos hpi ht'.1).le, by nlinarith [ht'.2]⟩ : Real.pi * t' ∈ Icc 0 Real.pi) h
  exact mul_left_cancel₀ hpi.ne' h1

theorem hasDerivAt_pi_mul (t : ℝ) : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi t := by
  have := (hasDerivAt_id t).const_mul Real.pi
  rw [mul_one] at this
  exact this

/-- The two circles. -/
noncomputable def arcII : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![fun t => (1 - Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0),
    fun t => (Real.cos (2 * Real.pi * t) - 1, 0, Real.sin (2 * Real.pi * t))]

/-- The lift near the saddle. -/
noncomputable def xiII (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (2 * Real.pi * z.2) - Real.cos (2 * Real.pi * z.1), Real.sin (2 * Real.pi * z.1),
    Real.sin (2 * Real.pi * z.2))

theorem contDiff_arcII (k : Fin 2) : ContDiff ℝ ∞ (arcII k) := by
  fin_cases k <;> simp only [arcII, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> fun_prop

theorem contDiff_xiII : ContDiff ℝ ∞ xiII := by unfold xiII; fun_prop

/-- The projections of the two circles. -/
theorem nrm_arcII {ν t : ℝ} (hν : ν = 1 ∨ ν = -1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    projA ν (arcII 0 t) ≠ 0 ∧ projA ν (arcII 1 t) ≠ 0 ∧
    nrm (projA ν (arcII 0 t)) = (Real.sin (Real.pi * t), ν * Real.cos (Real.pi * t)) ∧
      nrm (projA ν (arcII 1 t)) = (-Real.sin (Real.pi * t), Real.cos (Real.pi * t)) := by
  have hs := sin_pi_pos ht
  have hsq := Real.sin_sq_add_cos_sq (Real.pi * t)
  have hν2 : ν ^ 2 = 1 := by rcases hν with h | h <;> rw [h] <;> norm_num
  have e0 : projA ν (arcII 0 t) = (2 * Real.sin (Real.pi * t) * Real.sin (Real.pi * t),
      2 * Real.sin (Real.pi * t) * (ν * Real.cos (Real.pi * t))) := by
    simp only [projA, arcII, Matrix.cons_val_zero]
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul, Real.sin_two_mul]
    refine Prod.ext ?_ ?_ <;> simp only
    · linear_combination -2 * hsq
    · ring
  have e1 : projA ν (arcII 1 t) = (2 * Real.sin (Real.pi * t) * (-Real.sin (Real.pi * t)),
      2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t)) := by
    simp only [projA, arcII, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul, Real.sin_two_mul]
    refine Prod.ext ?_ ?_ <;> simp only
    · linear_combination 2 * hsq
    · ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0]; intro h
    have := congrArg Prod.fst h
    simp only [Prod.fst_zero] at this
    nlinarith
  · rw [e1]; intro h
    have := congrArg Prod.fst h
    simp only [Prod.fst_zero] at this
    nlinarith
  · rw [e0]; exact nrm_scaled_pos (by nlinarith) (by linarith)
  · rw [e1]; exact nrm_scaled_pos (by nlinarith) (by linarith)

theorem projA_xiII {ν : ℝ} (hν : ν = 1 ∨ ν = -1) (x y : ℝ) : projA ν (xiII (x, y)) =
    (2 * Real.sin (Real.pi * (x + ν * y)) * Real.sin (Real.pi * (x - ν * y)),
      2 * Real.sin (Real.pi * (x + ν * y)) * (ν * Real.cos (Real.pi * (x - ν * y)))) := by
  simp only [projA, xiII]
  rw [show 2 * Real.pi * x = Real.pi * (x + ν * y) + Real.pi * (x - ν * y) by ring]
  rcases hν with rfl | rfl
  · rw [show 2 * Real.pi * y = Real.pi * (x + 1 * y) - Real.pi * (x - 1 * y) by ring,
      Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  · rw [show 2 * Real.pi * y = Real.pi * (x - -1 * y) - Real.pi * (x + -1 * y) by ring,
      Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- Bounds for the angles in a small box. -/
theorem angle_bounds {ν x y r : ℝ} (hν : ν = 1 ∨ ν = -1) (hr : r ≤ 1 / 16) (hx : x ∈ Ioo (-r) r)
    (hy : y ∈ Ioo (-r) r) : |Real.pi * (x + ν * y)| < Real.pi / 4 ∧
      |Real.pi * (x - ν * y)| < Real.pi / 4 := by
  have hpi := Real.pi_pos
  have h1 : |x + ν * y| < 1 / 4 ∧ |x - ν * y| < 1 / 4 := by
    rcases hν with rfl | rfl <;> constructor <;> rw [abs_lt] <;> constructor <;>
      linarith [hx.1, hx.2, hy.1, hy.2]
  rw [abs_mul, abs_mul, abs_of_pos hpi]
  constructor <;> nlinarith [h1.1, h1.2]

theorem cos_pos_of_abs {a : ℝ} (h : |a| < Real.pi / 4) : 0 < Real.cos a :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp h).1, Real.pi_pos], by
    linarith [(abs_lt.mp h).2, Real.pi_pos]⟩

theorem nrm_xiII {ν x y r : ℝ} (hν : ν = 1 ∨ ν = -1) (hr : r ≤ 1 / 16) (hx : x ∈ Ioo (-r) r)
    (hy : y ∈ Ioo (-r) r) :
    (0 < x ∧ 0 < ν * y → projA ν (xiII (x, y)) ≠ 0 ∧ nrm (projA ν (xiII (x, y))) =
      (Real.sin (Real.pi * (x - ν * y)), ν * Real.cos (Real.pi * (x - ν * y)))) ∧
    (x < 0 ∧ ν * y < 0 → projA ν (xiII (x, y)) ≠ 0 ∧ nrm (projA ν (xiII (x, y))) =
      (-Real.sin (Real.pi * (x - ν * y)), -(ν * Real.cos (Real.pi * (x - ν * y))))) := by
  have hpi := Real.pi_pos
  obtain ⟨b1, b2⟩ := angle_bounds hν hr hx hy
  have hc := cos_pos_of_abs b2
  have hν2 : ν ^ 2 = 1 := by rcases hν with h | h <;> rw [h] <;> norm_num
  have hν0 : ν ≠ 0 := by rintro rfl; norm_num at hν2
  have hsq : Real.sin (Real.pi * (x - ν * y)) ^ 2 + (ν * Real.cos (Real.pi * (x - ν * y))) ^ 2 = 1 := by
    rw [mul_pow, hν2, one_mul]; exact Real.sin_sq_add_cos_sq _
  have hne : ∀ k : ℝ, k ≠ 0 → ((k * Real.sin (Real.pi * (x - ν * y)),
      k * (ν * Real.cos (Real.pi * (x - ν * y)))) : ℝ × ℝ) ≠ 0 := by
    intro k hk h
    exact mul_ne_zero hk (mul_ne_zero hν0 hc.ne') (congrArg Prod.snd h)
  rw [projA_xiII hν]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have hs : 0 < Real.sin (Real.pi * (x + ν * y)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [(abs_lt.mp b1).2])
    exact ⟨hne _ (by positivity), nrm_scaled_pos hsq (by positivity)⟩
  · have hs : Real.sin (Real.pi * (x + ν * y)) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by linarith [(abs_lt.mp b1).1])
    exact ⟨hne _ (by linarith : 2 * Real.sin (Real.pi * (x + ν * y)) < 0).ne,
      nrm_scaled_neg hsq (by linarith)⟩

theorem angle_eq {a b : ℝ} (ha : |a| < Real.pi / 4) (hb : |b| < Real.pi / 4)
    (h : Real.sin a = Real.sin b) : a = b := by
  have hpi := Real.pi_pos
  exact Real.injOn_sin ⟨by linarith [(abs_lt.mp ha).1], by linarith [(abs_lt.mp ha).2]⟩
    ⟨by linarith [(abs_lt.mp hb).1], by linarith [(abs_lt.mp hb).2]⟩ h

section Main

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] {h : M → ℝ} {c : ℝ} {s : M}
  {x y : M → ℝ} {A B : ℝ → ℝ} {σ : ℝ} {K₀ : Set M} {β : Fin 2 → ℝ → M}

omit [T2Space M] in
/-- A map that is nice near a point of an arc if it moves along the arc. -/
theorem SadData.nice_arc (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) (D : SadData h c s x y A B σ K₀ β)
    (hreg : ∀ q, h q = c → q ≠ s → Reg h q) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : M → W} {k : Fin 2} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (he : SmF (fun _ => e) 0 (β k t)) {f : ℝ → W} {f' : W} (hf : ∀ t ∈ Ioo (0 : ℝ) 1, e (β k t) = f t)
    (hd : HasDerivAt f f' t) (hf' : f' ≠ 0) : Nice h (fun _ => e) 0 (β k t) := by
  have h1 := D.βmem k t ht
  refine nice_of_curve hh (hreg _ (D.sub _ h1.1) h1.2) he (γ := β k) (x₀ := t) rfl (D.βs k t) ?_ ?_
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
    rw [D.sub _ (D.βmem k t' ht').1, D.sub _ h1.1]
  · have h2 : HasDerivAt (fun t => e (β k t)) f' t := by
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht' using hf t' ht'
    rw [h2.deriv]
    exact hf'

/-- Each side of the level at a nonorientable saddle. -/
theorem sideII (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) (D : SadData h c s x y A B σ K₀ β)
    (hreg : ∀ q, h q = c → q ≠ s → Reg h q) {X : M → ℝ × ℝ × ℝ} (hX : ∀ p, SmF (fun _ => X) 0 p)
    (hXa : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, X (β k t) = arcII k t)
    (hXs : ∀ᶠ q in 𝓝 s, X q = xiII (x q, y q)) {ν s' : ℝ} (hν : ν = 1 ∨ ν = -1) (hs' : s' * σ = ν) :
    SideOK h c s' K₀ X ∧ (∀ p ∈ K₀, p ≠ s → Nice h (fun _ q => nrm (projA ν (X q))) 0 p) ∧
      ∀ p ∈ K₀, ∀ p' ∈ K₀, p ≠ s → p' ≠ s → nrm (projA ν (X p)) = nrm (projA ν (X p')) → p = p' := by
  have hpi := Real.pi_pos
  have hν2 : ν * ν = 1 := by rcases hν with h | h <;> rw [h] <;> norm_num
  have hν0 : ν ≠ 0 := by rintro rfl; norm_num at hν2
  obtain ⟨r, hr, hr16, ⟨A1, A2, A3, A4⟩, ⟨B1, B2, B3, B4⟩, hbox⟩ := D.near
  set e : M → ℝ × ℝ := fun q => nrm (projA ν (X q)) with he
  -- what holds near the saddle
  set P : M → Prop := fun q => (x q ∈ Ioo (-r) r ∧ y q ∈ Ioo (-r) r) ∧
    h q - c = σ * (A (x q) * B (y q)) ∧ X q = xiII (x q, y q) with hP
  have hPs : ∀ᶠ q in 𝓝 s, P q := (hbox r hr).and (D.height.and hXs)
  have hsg : ∀ q, P q → 0 < s' * (h q - c) → (0 < x q ∧ 0 < ν * y q ∧ 0 < A (x q) ∧ 0 < ν * B (y q)) ∨
      (x q < 0 ∧ ν * y q < 0 ∧ A (x q) < 0 ∧ ν * B (y q) < 0) := by
    intro q hq hside
    refine signs_of_pos hν ⟨A3, A4⟩ D.A0 ⟨B3, B4⟩ D.B0 hq.1.1 hq.1.2 ?_
    rw [hq.2.1, ← mul_assoc, hs'] at hside
    exact hside
  have hval : ∀ q, P q → 0 < s' * (h q - c) → projA ν (X q) ≠ 0 ∧
      ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ (η = 1 → 0 < x q ∧ 0 < ν * y q ∧ 0 < A (x q) ∧ 0 < ν * B (y q)) ∧
        (η = -1 → x q < 0 ∧ ν * y q < 0 ∧ A (x q) < 0 ∧ ν * B (y q) < 0) ∧
        e q = (η * Real.sin (Real.pi * (x q - ν * y q)),
          η * (ν * Real.cos (Real.pi * (x q - ν * y q)))) := by
    intro q hq hside
    obtain ⟨n1, n2⟩ := nrm_xiII hν hr16 hq.1.1 hq.1.2
    simp only [he, hq.2.2]
    rcases hsg q hq hside with h1 | h1
    · obtain ⟨m1, m2⟩ := n1 ⟨h1.1, h1.2.1⟩
      refine ⟨m1, 1, Or.inl rfl, fun _ => h1, fun h => by norm_num at h, ?_⟩
      rw [m2]; simp
    · obtain ⟨m1, m2⟩ := n2 ⟨h1.1, h1.2.1⟩
      refine ⟨m1, -1, Or.inr rfl, fun h => by norm_num at h, fun _ => h1, ?_⟩
      rw [m2]; simp
  -- along the arcs
  have harc0 : ∀ t ∈ Ioo (0 : ℝ) 1, projA ν (X (β 0 t)) ≠ 0 ∧
      e (β 0 t) = (Real.sin (Real.pi * t), ν * Real.cos (Real.pi * t)) := fun t ht => by
    simp only [he, hXa 0 t ht]
    exact ⟨(nrm_arcII hν ht).1, (nrm_arcII hν ht).2.2.1⟩
  have harc1 : ∀ t ∈ Ioo (0 : ℝ) 1, projA ν (X (β 1 t)) ≠ 0 ∧
      e (β 1 t) = (-Real.sin (Real.pi * t), Real.cos (Real.pi * t)) := fun t ht => by
    simp only [he, hXa 1 t ht]
    exact ⟨(nrm_arcII hν ht).2.1, (nrm_arcII hν ht).2.2.2⟩
  have hne : ∀ p ∈ K₀, p ≠ s → projA ν (X p) ≠ 0 := by
    intro p hp hps
    obtain ⟨k, t, ht, rfl⟩ := D.cover p hp hps
    fin_cases k
    · exact (harc0 t ht).1
    · exact (harc1 t ht).1
  have hesm : ∀ p, projA ν (X p) ≠ 0 → SmF (fun _ => e) 0 p := fun p hp =>
    (hX p).comp_smooth (eventually_contDiffAt_nrm_projA hp)
  have c1 : ∀ p ∈ K₀, p ≠ s → Nice h (fun _ => e) 0 p := by
    intro p hp hps
    have hsm := hesm p (hne p hp hps)
    obtain ⟨k, t, ht, rfl⟩ := D.cover p hp hps
    have hpt := hasDerivAt_pi_mul t
    have hsc := sin_pi_pos ht
    fin_cases k
    · refine D.nice_arc hh hreg ht hsm (fun t ht => (harc0 t ht).2)
        (hpt.sin.prodMk (hpt.cos.const_mul ν)) fun h0 => ?_
      have := congrArg Prod.snd h0
      simp only [Prod.snd_zero] at this
      exact mul_ne_zero hν0 (mul_ne_zero (neg_ne_zero.mpr hsc.ne') hpi.ne') this
    · refine D.nice_arc hh hreg ht hsm (fun t ht => (harc1 t ht).2)
        (hpt.sin.neg.prodMk hpt.cos) fun h0 => ?_
      have := congrArg Prod.snd h0
      simp only [Prod.snd_zero] at this
      exact mul_ne_zero (neg_ne_zero.mpr hsc.ne') hpi.ne' this
  have c2 : ∀ p ∈ K₀, ∀ p' ∈ K₀, p ≠ s → p' ≠ s → e p = e p' → p = p' := by
    intro p hp p' hp' hps hps' hee
    obtain ⟨k, t, ht, rfl⟩ := D.cover p hp hps
    obtain ⟨k', t', ht', rfl⟩ := D.cover p' hp' hps'
    have hsc := sin_pi_pos ht
    have hsc' := sin_pi_pos ht'
    fin_cases k <;> fin_cases k'
    · change e (β 0 t) = e (β 0 t') at hee
      rw [(harc0 t ht).2, (harc0 t' ht').2] at hee
      have := cos_pi_inj ht ht' (mul_left_cancel₀ hν0 (congrArg Prod.snd hee))
      rw [this]
    · change e (β 0 t) = e (β 1 t') at hee
      rw [(harc0 t ht).2, (harc1 t' ht').2] at hee
      have : Real.sin (Real.pi * t) = -Real.sin (Real.pi * t') := congrArg Prod.fst hee
      linarith
    · change e (β 1 t) = e (β 0 t') at hee
      rw [(harc1 t ht).2, (harc0 t' ht').2] at hee
      have : -Real.sin (Real.pi * t) = Real.sin (Real.pi * t') := congrArg Prod.fst hee
      linarith
    · change e (β 1 t) = e (β 1 t') at hee
      rw [(harc1 t ht).2, (harc1 t' ht').2] at hee
      have := cos_pi_inj ht ht' (congrArg Prod.snd hee)
      rw [this]
  refine ⟨Or.inl ⟨ν, ?_, sideData_of hh c1 c2 ?_ ?_ ?_⟩, c1, c2⟩
  · intro p hp
    by_cases hps : p = s
    · rw [hps]
      filter_upwards [hPs] with q hq hside using (hval q hq hside).1
    · have h1 : ContinuousAt (fun q => projA ν (X q)) p :=
        (contDiff_projA ν).continuous.continuousAt.comp (hX p).of_const.self_of_nhds.continuousAt
      filter_upwards [h1.eventually_ne (hne p hp hps)] with q hq _ using hq
  · -- an immersion near the saddle
    filter_upwards [hPs.eventually_nhds, D.nice_jac hh] with q hq hjac hside
    have hq0 := hq.self_of_nhds
    have hsideo : ∀ᶠ q' in 𝓝 q, 0 < s' * (h q' - c) :=
      (continuous_const.mul (hh.continuous.sub continuous_const)).continuousAt.eventually_mem
        (Ioi_mem_nhds hside)
    obtain ⟨b1, b2⟩ := angle_bounds hν hr16 hq0.1.1 hq0.1.2
    have hcos := cos_pos_of_abs b2
    set δ := Real.pi * (x q - ν * y q) with hδ
    have hL : HasFDerivAt (fun z : ℝ × ℝ => Real.pi * (z.1 - ν * z.2))
        (Real.pi • (ContinuousLinearMap.fst ℝ ℝ ℝ - ν • ContinuousLinearMap.snd ℝ ℝ ℝ)) (x q, y q) :=
      (hasFDerivAt_fst.sub (hasFDerivAt_snd.const_mul ν)).const_mul Real.pi
    have hUd : HasFDerivAt (fun z : ℝ × ℝ => Real.tan (Real.pi * (z.1 - ν * z.2)))
        ((1 / Real.cos δ ^ 2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-(1 / Real.cos δ ^ 2 * Real.pi * ν)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x q, y q) := by
      have h1 := HasDerivAt.comp_hasFDerivAt (x q, y q) (h₂ := Real.tan)
        (f := fun z : ℝ × ℝ => Real.pi * (z.1 - ν * z.2)) (Real.hasDerivAt_tan hcos.ne') hL
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      change 1 / Real.cos δ ^ 2 * (Real.pi * (v.1 - ν * v.2)) =
        1 / Real.cos δ ^ 2 * Real.pi * v.1 + -(1 / Real.cos δ ^ 2 * Real.pi * ν) * v.2
      ring
    have hUs : ∀ᶠ z in 𝓝 (x q, y q), ContDiffAt ℝ ∞
        (fun z : ℝ × ℝ => Real.tan (Real.pi * (z.1 - ν * z.2))) z := by
      have h1 : ContinuousAt (fun z : ℝ × ℝ => Real.cos (Real.pi * (z.1 - ν * z.2))) (x q, y q) := by
        fun_prop
      filter_upwards [h1.eventually_ne hcos.ne'] with z hz
      exact ContDiffAt.comp z (g := Real.tan) (Real.contDiffAt_tan.mpr hz) (by fun_prop)
    have hdet : deriv A (x q) * B (y q) * (-(1 / Real.cos δ ^ 2 * Real.pi * ν)) -
        A (x q) * deriv B (y q) * (1 / Real.cos δ ^ 2 * Real.pi) ≠ 0 := by
      have hk : 0 < 1 / Real.cos δ ^ 2 * Real.pi := by positivity
      have a1 := A2 _ hq0.1.1
      have a2 := B2 _ hq0.1.2
      have e1 : deriv A (x q) * B (y q) * (-(1 / Real.cos δ ^ 2 * Real.pi * ν)) -
          A (x q) * deriv B (y q) * (1 / Real.cos δ ^ 2 * Real.pi) =
          -((1 / Real.cos δ ^ 2 * Real.pi) * (deriv A (x q) * (ν * B (y q)) + A (x q) * deriv B (y q))) := by
        ring
      rw [e1]
      refine neg_ne_zero.mpr (mul_ne_zero hk.ne' ?_)
      rcases hsg q hq0 hside with h1 | h1
      · have := mul_pos a1 h1.2.2.2
        have := mul_pos h1.2.2.1 a2
        linarith
      · have := mul_neg_of_pos_of_neg a1 h1.2.2.2
        have := mul_neg_of_neg_of_pos h1.2.2.1 a2
        linarith
    have hN := hjac _ _ _ hUs hUd hdet
    have hw := (hval q hq0 hside).1
    have he2 : (e q).2 ≠ 0 := by
      obtain ⟨-, η, hη, -, -, hv⟩ := hval q hq0 hside
      rw [hv]
      have : η ≠ 0 := by rcases hη with h | h <;> rw [h] <;> norm_num
      exact mul_ne_zero this (mul_ne_zero hν0 hcos.ne')
    refine Nice.recover hN (hesm q hw) (R := fun v => ν * (v.2.2.1 / v.2.2.2)) ?_ ?_
    · have h1 : ∀ᶠ v : ℝ × ℝ × (ℝ × ℝ) in 𝓝 (0, h q, e q), v.2.2.2 ≠ 0 :=
        (by fun_prop : ContinuousAt (fun v : ℝ × ℝ × (ℝ × ℝ) => v.2.2.2) (0, h q, e q)).eventually_ne he2
      filter_upwards [h1] with v hv
      exact contDiffAt_const.mul (ContDiffAt.div (by fun_prop) (by fun_prop) hv)
    · refine eventually_snd (P := fun q' => ν * ((e q').1 / (e q').2) =
        Real.tan (Real.pi * (x q' - ν * y q'))) ?_
      filter_upwards [hq, hsideo] with q' h1 h2
      obtain ⟨-, η, hη, -, -, hv⟩ := hval q' h1 h2
      have hcos' := cos_pos_of_abs (angle_bounds hν hr16 h1.1.1 h1.1.2).2
      rw [hv, Real.tan_eq_sin_div_cos]
      have hη0 : η ≠ 0 := by rcases hη with h | h <;> rw [h] <;> norm_num
      field_simp
  · -- injective near the saddle
    filter_upwards [(continuous_fst.tendsto (s, s)).eventually hPs,
      (continuous_snd.tendsto (s, s)).eventually hPs, D.inj] with z h1 h2 h3 hside hz he'
    obtain ⟨-, η, hη, hp, hn, hv⟩ := hval z.1 h1 hside
    obtain ⟨-, η', hη', hp', hn', hv'⟩ := hval z.2 h2 (by rw [← hz]; exact hside)
    have b1 := (angle_bounds hν hr16 h1.1.1 h1.1.2).2
    have b2 := (angle_bounds hν hr16 h2.1.1 h2.1.2).2
    have k1 := cos_pos_of_abs b1
    have k2 := cos_pos_of_abs b2
    change e z.1 = e z.2 at he'
    rw [hv, hv'] at he'
    have e1 : η * Real.sin (Real.pi * (x z.1 - ν * y z.1)) =
      η' * Real.sin (Real.pi * (x z.2 - ν * y z.2)) := congrArg Prod.fst he'
    have e2 : η * (ν * Real.cos (Real.pi * (x z.1 - ν * y z.1))) =
      η' * (ν * Real.cos (Real.pi * (x z.2 - ν * y z.2))) := congrArg Prod.snd he'
    have e3 : η * Real.cos (Real.pi * (x z.1 - ν * y z.1)) =
      η' * Real.cos (Real.pi * (x z.2 - ν * y z.2)) := mul_left_cancel₀ hν0 (by linarith)
    have hηη : η = η' := by
      rcases hη with h | h <;> rcases hη' with h' | h' <;> rw [h, h'] at e3 ⊢ <;> linarith
    have hη0 : η ≠ 0 := by rcases hη with h | h <;> rw [h] <;> norm_num
    rw [← hηη] at e1
    have hδ := angle_eq b1 b2 (mul_left_cancel₀ hη0 e1)
    have hδ' : x z.1 - ν * y z.1 = x z.2 - ν * y z.2 := mul_left_cancel₀ hpi.ne' hδ
    have hσ0 : σ ≠ 0 := by rcases D.sgn with h | h <;> rw [h] <;> norm_num
    have hAB : A (x z.1) * B (y z.1) = A (x z.2) * B (y z.2) := by
      refine mul_left_cancel₀ hσ0 ?_
      rw [← h1.2.1, ← h2.2.1, hz]
    have hq1 : (0 < A (x z.1) ∧ 0 < ν * B (y z.1) ∧ 0 < A (x z.2) ∧ 0 < ν * B (y z.2)) ∨
        (A (x z.1) < 0 ∧ ν * B (y z.1) < 0 ∧ A (x z.2) < 0 ∧ ν * B (y z.2) < 0) := by
      rcases hη with h | h
      · exact Or.inl ⟨(hp h).2.2.1, (hp h).2.2.2, (hp' (hηη ▸ h)).2.2.1, (hp' (hηη ▸ h)).2.2.2⟩
      · exact Or.inr ⟨(hn h).2.2.1, (hn h).2.2.2, (hn' (hηη ▸ h)).2.2.1, (hn' (hηη ▸ h)).2.2.2⟩
    have hq2 : (0 < A (x z.2) ∧ 0 < ν * B (y z.2) ∧ 0 < A (x z.1) ∧ 0 < ν * B (y z.1)) ∨
        (A (x z.2) < 0 ∧ ν * B (y z.2) < 0 ∧ A (x z.1) < 0 ∧ ν * B (y z.1) < 0) := by
      rcases hq1 with h | h
      · exact Or.inl ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
      · exact Or.inr ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
    have hxx : x z.1 = x z.2 := by
      rcases lt_trichotomy (x z.1) (x z.2) with h | h | h
      · have := branch_anti hν A1 B1 h1.1.1 h1.1.2 h2.1.1 h2.1.2 hq1 hAB h
        linarith
      · exact h
      · have := branch_anti hν A1 B1 h2.1.1 h2.1.2 h1.1.1 h1.1.2 hq2 hAB.symm h
        linarith
    refine h3 hxx (mul_left_cancel₀ hν0 ?_)
    linarith
  · -- the saddle and another point
    intro p hp hps
    have hp1 : (e p).1 ≠ 0 := by
      obtain ⟨k, t, ht, rfl⟩ := D.cover p hp hps
      have hsc := sin_pi_pos ht
      fin_cases k
      · change (e (β 0 t)).1 ≠ 0
        rw [(harc0 t ht).2]; exact hsc.ne'
      · change (e (β 1 t)).1 ≠ 0
        rw [(harc1 t ht).2]; exact neg_ne_zero.mpr hsc.ne'
    set ε := |(e p).1| / 2 with hε
    have hε0 : 0 < ε := by have := abs_pos.mpr hp1; positivity
    have h1 : ∀ᶠ q in 𝓝 p, ε < |(e q).1| := by
      have h2 : ContinuousAt (fun q => |(e q).1|) p :=
        (c1 p hp hps).1.of_const.self_of_nhds.continuousAt.fst.abs
      exact h2.eventually_mem (Ioi_mem_nhds (by change ε < |(e p).1|; linarith))
    have h2 : ∀ᶠ q in 𝓝 s, |Real.pi * (x q - ν * y q)| < ε := by
      have h3 : Tendsto (fun q => |Real.pi * (x q - ν * y q)|) (𝓝 s) (𝓝 0) := by
        have h4 : Continuous fun z : ℝ × ℝ => |Real.pi * (z.1 - ν * z.2)| := by fun_prop
        have h5 := (h4.tendsto 0).comp D.tendsto
        simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, abs_zero] at h5
        exact h5
      exact h3.eventually_mem (Iio_mem_nhds hε0)
    filter_upwards [(continuous_fst.tendsto (s, p)).eventually (hPs.and h2),
      (continuous_snd.tendsto (s, p)).eventually h1] with z k1 k2 hside hee
    obtain ⟨-, η, hη, -, -, hv⟩ := hval z.1 k1.1 hside
    change e z.1 = e z.2 at hee
    rw [← hee, hv] at k2
    have k3 : |η * Real.sin (Real.pi * (x z.1 - ν * y z.1))| ≤ |Real.pi * (x z.1 - ν * y z.1)| := by
      have : |η| = 1 := by rcases hη with h | h <;> rw [h] <;> norm_num
      rw [abs_mul, this, one_mul]
      exact Real.abs_sin_le_abs
    have k4 := k1.2
    simp only at k2 k4
    linarith

/-- The singular part at a nonorientable saddle. -/
theorem singPart_II [SecondCountableTopology M] (hm : IsMorse h)
    (D : SadData h c s x y A B σ K₀ β) (hN : NearII h c s x y β)
    (hreg : ∀ q, h q = c → q ≠ s → Reg h q) : SingPart h c K₀ := by
  have hh := hm.1
  have hpi := Real.pi_pos
  have htwo : ∀ u : ℝ, Real.cos (2 * Real.pi * (1 + u)) = Real.cos (2 * Real.pi * u) ∧
      Real.sin (2 * Real.pi * (1 + u)) = Real.sin (2 * Real.pi * u) := fun u => by
    rw [show 2 * Real.pi * (1 + u) = 2 * Real.pi * u + 2 * Real.pi by ring]
    exact ⟨Real.cos_add_two_pi _, Real.sin_add_two_pi _⟩
  obtain ⟨X, hX, hXa, hXs⟩ := D.exists_map contDiff_arcII contDiff_xiII (by
    filter_upwards [hN] with q hq k t ht he
    have h1 := D.βmem k t ht
    rw [he] at h1
    have ho : ∀ u : ℝ, u ∈ Ioo (-1 : ℝ) 0 → 1 + u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rcases hq (D.sub _ h1.1) h1.2 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · obtain ⟨rfl, rfl⟩ := D.βinj k 0 t ht _ a2 (he.trans a3.symm)
      simp [arcII, xiII, a1]
    · obtain ⟨rfl, rfl⟩ := D.βinj k 0 t ht _ (ho _ a2) (he.trans a3.symm)
      simp [arcII, xiII, a1, (htwo _).1, (htwo _).2]
    · obtain ⟨rfl, rfl⟩ := D.βinj k 1 t ht _ a2 (he.trans a3.symm)
      simp [arcII, xiII, a1]
    · obtain ⟨rfl, rfl⟩ := D.βinj k 1 t ht _ (ho _ a2) (he.trans a3.symm)
      simp [arcII, xiII, a1, (htwo _).1, (htwo _).2])
  have hσσ : σ * σ = 1 := by rcases D.sgn with h | h <;> rw [h] <;> norm_num
  obtain ⟨S1, n1, i1⟩ := sideII hh D hreg hX hXa hXs (ν := σ) (s' := 1) D.sgn (one_mul σ)
  obtain ⟨S2, -, -⟩ := sideII hh D hreg hX hXa hXs (ν := -σ) (s' := -1)
    (by rcases D.sgn with h | h <;> rw [h] <;> norm_num) (by ring)
  have hXs0 : X s = 0 := by
    rw [hXs.self_of_nhds, D.x0, D.y0]
    simp [xiII]
  have hX1 : ∀ p ∈ K₀, p ≠ s → (X p).1 ≠ 0 ∧ (X p).1 < 4 ∧ projA σ (X p) ≠ 0 := by
    intro p hp hps
    obtain ⟨k, t, ht, rfl⟩ := D.cover p hp hps
    have hsc := sin_pi_pos ht
    have h1 : 1 - Real.cos (2 * Real.pi * t) = 2 * Real.sin (Real.pi * t) ^ 2 := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul]
      linear_combination -2 * Real.sin_sq_add_cos_sq (Real.pi * t)
    have h2 : 0 < 2 * Real.sin (Real.pi * t) ^ 2 := by positivity
    have h3 := Real.neg_one_le_cos (2 * Real.pi * t)
    rw [hXa k t ht]
    fin_cases k
    · refine ⟨?_, ?_, (nrm_arcII D.sgn ht).1⟩
      · change 1 - Real.cos (2 * Real.pi * t) ≠ 0
        rw [h1]; exact h2.ne'
      · change 1 - Real.cos (2 * Real.pi * t) < 4
        linarith
    · refine ⟨?_, ?_, (nrm_arcII D.sgn ht).2.1⟩
      · change Real.cos (2 * Real.pi * t) - 1 ≠ 0
        intro h4; rw [← h1] at h2; linarith
      · change Real.cos (2 * Real.pi * t) - 1 < 4
        linarith [Real.cos_le_one (2 * Real.pi * t)]
  refine singPart_of_sides hh D.compact (X := X) (fun p hp => ?_) ?_ (fun p hp => ?_) (fun p hp => ?_)
    S1 S2
  · by_cases hps : p = s
    · subst hps
      obtain ⟨φ, hφ, hsφ, G, hG, hGφ⟩ := D.chart
      set R : ℝ × ℝ × ℝ → ℝ × ℝ := fun v =>
        (Real.arcsin v.2.1 / (2 * Real.pi), Real.arcsin v.2.2 / (2 * Real.pi)) with hR
      have hR0 : R 0 = 0 := by simp [hR]
      have hRs : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ × ℝ), ContDiffAt ℝ ∞ R v := by
        have a1 : ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝 0, v.2.1 ∈ Ioo (-1 : ℝ) 1 :=
          (by fun_prop : ContinuousAt (fun v : ℝ × ℝ × ℝ => v.2.1) 0).eventually_mem
            (Ioo_mem_nhds (by norm_num) (by norm_num))
        have a2 : ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝 0, v.2.2 ∈ Ioo (-1 : ℝ) 1 :=
          (by fun_prop : ContinuousAt (fun v : ℝ × ℝ × ℝ => v.2.2) 0).eventually_mem
            (Ioo_mem_nhds (by norm_num) (by norm_num))
        filter_upwards [a1, a2] with v b1 b2
        have d1 := ContDiffAt.comp v (g := Real.arcsin) (f := fun v : ℝ × ℝ × ℝ => v.2.1)
          (Real.contDiffAt_arcsin (n := ∞) b1.1.ne' b1.2.ne) (by fun_prop)
        have d2 := ContDiffAt.comp v (g := Real.arcsin) (f := fun v : ℝ × ℝ × ℝ => v.2.2)
          (Real.contDiffAt_arcsin (n := ∞) b2.1.ne' b2.2.ne) (by fun_prop)
        exact (d1.div_const _).prodMk (d2.div_const _)
      refine ⟨hX p, φ, hφ, hsφ, fun v => G (R v.2.2), ?_, ?_⟩
      · have c1 : Tendsto (fun v : ℝ × ℝ × (ℝ × ℝ × ℝ) => v.2.2) (𝓝 (0, h p, X p)) (𝓝 0) := by
          rw [← hXs0]
          exact Continuous.continuousAt (by fun_prop)
        have c2 : Tendsto R (𝓝 0) (𝓝 0) := by
          have := hRs.self_of_nhds.continuousAt.tendsto
          rwa [hR0] at this
        filter_upwards [c1.eventually hRs, (c2.comp c1).eventually hG] with v a1 a2
        exact ContDiffAt.comp v (g := G) a2 (ContDiffAt.comp v (g := R) a1 (by fun_prop))
      · refine eventually_snd (P := fun q => G (R (X q)) = φ q) ?_
        obtain ⟨r, hr, hr16, -, -, hbox⟩ := D.near
        filter_upwards [hXs, hGφ, hbox r hr] with q a1 a2 a3
        have key : ∀ u ∈ Ioo (-r) r, Real.arcsin (Real.sin (2 * Real.pi * u)) / (2 * Real.pi) = u := by
          intro u hu
          rw [Real.arcsin_sin]
          · field_simp
          · nlinarith [hu.1]
          · nlinarith [hu.2]
        have h1 : R (X q) = (x q, y q) := by
          simp only [a1, hR, xiII, key _ a3.1, key _ a3.2]
        rw [h1, a2]
    · refine Nice.recover (n1 p hp hps) (hX p) (R := fun v => nrm (projA σ v.2.2)) ?_ ?_
      · have c1 : Tendsto (fun v : ℝ × ℝ × (ℝ × ℝ × ℝ) => v.2.2) (𝓝 (0, h p, X p)) (𝓝 (X p)) :=
          Continuous.continuousAt (by fun_prop)
        filter_upwards [c1.eventually (eventually_contDiffAt_nrm_projA (hX1 p hp hps).2.2)] with v hv
        exact ContDiffAt.comp v (g := fun w => nrm (projA σ w)) hv (by fun_prop)
      · exact Eventually.of_forall fun z => rfl
  · intro p hp p' hp' he
    by_cases hps : p = s <;> by_cases hps' : p' = s
    · rw [hps, hps']
    · exfalso
      rw [hps, hXs0] at he
      exact (hX1 p' hp' hps').1 (congrArg Prod.fst he).symm
    · exfalso
      rw [hps', hXs0] at he
      exact (hX1 p hp hps).1 (congrArg Prod.fst he)
    · exact i1 p hp p' hp' hps hps' (by rw [he])
  · by_cases hps : p = s
    · rw [hps, hXs0]; norm_num
    · exact (hX1 p hp hps).2.1
  · filter_upwards [eventually_reg hm p] with q hq hqc
    exact hq fun h1 => hqc (by rw [h1, D.sub p hp])

end Main

end SurfaceEmbedding.HeightLift
