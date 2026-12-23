-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.HeightLift.SaddleOne

@[expose] public section

/-!
# The side with two circles at an orientable saddle, and the singular part
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

theorem nrm_unit (u : ℝ) : nrm (Real.cos u, Real.sin u) = (Real.cos u, Real.sin u) := by
  have := nrm_scaled_pos (a := Real.cos u) (b := Real.sin u) (k := 1)
    (by rw [add_comm]; exact Real.sin_sq_add_cos_sq u) one_pos
  simpa using this

theorem unit_ne (u : ℝ) : ((Real.cos u, Real.sin u) : ℝ × ℝ) ≠ 0 := by
  intro h
  have h1 : Real.cos u = 0 := congrArg Prod.fst h
  have h2 : Real.sin u = 0 := congrArg Prod.snd h
  have := Real.sin_sq_add_cos_sq u
  rw [h1, h2] at this
  norm_num at this

section Main

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] {h : M → ℝ} {c : ℝ} {s : M}
  {x y : M → ℝ} {A B : ℝ → ℝ} {σ : ℝ} {K₀ : Set M} {β : Fin 2 → ℝ → M}

/-- The side of the level with two circles. -/
theorem sideI_two (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) (D : SadData h c s x y A B σ K₀ β)
    (hreg : ∀ q, h q = c → q ≠ s → Reg h q) {X : M → ℝ × ℝ × ℝ} (hX : ∀ p, SmF (fun _ => X) 0 p)
    (hXa : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, X (β k t) = arcI k t)
    (hXs : ∀ᶠ q in 𝓝 s, X q = xiI (x q, y q)) {s' : ℝ} (hs' : s' * σ = -1) :
    SideOK h c s' K₀ X := by
  have hpi := Real.pi_pos
  have hν : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  obtain ⟨r, hr, hr16, ⟨A1, A2, A3, A4⟩, ⟨B1, B2, B3, B4⟩, hbox⟩ := D.near
  set e : M → ℝ × (ℝ × ℝ) := fun q => invB (X q) with he
  set P : M → Prop := fun q => (x q ∈ Ioo (-r) r ∧ y q ∈ Ioo (-r) r) ∧
    h q - c = σ * (A (x q) * B (y q)) ∧ X q = xiI (x q, y q) with hP
  have hPs : ∀ᶠ q in 𝓝 s, P q := (hbox r hr).and (D.height.and hXs)
  have hsg : ∀ q, P q → 0 < s' * (h q - c) →
      (0 < x q ∧ 0 < -1 * y q ∧ 0 < A (x q) ∧ 0 < -1 * B (y q)) ∨
      (x q < 0 ∧ -1 * y q < 0 ∧ A (x q) < 0 ∧ -1 * B (y q) < 0) := by
    intro q hq hside
    exact signs_of_pos hν ⟨A3, A4⟩ D.A0 ⟨B3, B4⟩ D.B0
      hq.1.1 hq.1.2 (by rw [hq.2.1, ← mul_assoc, hs'] at hside; exact hside)
  have hang : ∀ q, P q → |Real.pi * (x q + y q)| < Real.pi / 4 ∧
      |Real.pi * (x q - y q)| < Real.pi / 4 := by
    intro q hq
    obtain ⟨b1, b2⟩ := angle_bounds (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) hr16 hq.1.1 hq.1.2
    rw [one_mul] at b1 b2
    exact ⟨b1, b2⟩
  have hX2 : ∀ q, P q → (X q).2 = (Real.cos (2 * (Real.pi * (x q + y q))),
      Real.sin (2 * (Real.pi * (x q + y q)))) := fun q hq => by
    rw [hq.2.2]; simp only [xiI, mul_assoc]
  have hval : ∀ q, P q → 0 < s' * (h q - c) → (X q).1 ≠ 0 ∧ (X q).2 ≠ 0 ∧
      ∃ η : ℝ, (η = 1 ∨ η = -1) ∧
        (η = 1 → 0 < x q ∧ 0 < -1 * y q ∧ 0 < A (x q) ∧ 0 < -1 * B (y q)) ∧
        (η = -1 → x q < 0 ∧ -1 * y q < 0 ∧ A (x q) < 0 ∧ -1 * B (y q) < 0) ∧
        e q = (η, (Real.cos (2 * (Real.pi * (x q + y q))), Real.sin (2 * (Real.pi * (x q + y q))))) := by
    intro q hq hside
    obtain ⟨b3, b4⟩ := abs_lt.mp (hang q hq).2
    have hX1 : (X q).1 = Real.sin (Real.pi * (x q - y q)) := by rw [hq.2.2, xiI]
    have h2 : (X q).2 ≠ 0 := by rw [hX2 q hq]; exact unit_ne _
    have h3 : e q = ((X q).1 / |(X q).1|, (Real.cos (2 * (Real.pi * (x q + y q))),
        Real.sin (2 * (Real.pi * (x q + y q))))) := by
      simp only [he, invB]
      rw [hX2 q hq, nrm_unit]
    rcases hsg q hq hside with h1 | h1
    · have h4 : 0 < (X q).1 := by
        rw [hX1]
        refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi ?_) (by linarith)
        linarith [h1.1, h1.2.1]
      refine ⟨h4.ne', h2, 1, Or.inl rfl, fun _ => h1, fun h => by norm_num at h, ?_⟩
      rw [h3, abs_of_pos h4, div_self h4.ne']
    · have h4 : (X q).1 < 0 := by
        rw [hX1]
        refine Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hpi ?_) (by linarith)
        linarith [h1.1, h1.2.1]
      refine ⟨h4.ne, h2, -1, Or.inr rfl, fun h => by norm_num at h, fun _ => h1, ?_⟩
      rw [h3, abs_of_neg h4, div_neg, div_self h4.ne]
  -- along the arcs
  have harc : ∀ k, ∃ η : ℝ, (k = 0 ↔ η = 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, (X (β k t)).1 ≠ 0 ∧
      (X (β k t)).2 ≠ 0 ∧
      e (β k t) = (η, (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) := by
    intro k
    fin_cases k
    · refine ⟨1, by simp, fun t ht => ?_⟩
      have hsc := sin_pi_pos ht
      change (X (β 0 t)).1 ≠ 0 ∧ (X (β 0 t)).2 ≠ 0 ∧ invB (X (β 0 t)) = _
      rw [hXa 0 t ht]
      refine ⟨hsc.ne', unit_ne _, ?_⟩
      simp only [arcI, invB, Matrix.cons_val_zero, nrm_unit, abs_of_pos hsc, div_self hsc.ne']
    · refine ⟨-1, by norm_num, fun t ht => ?_⟩
      have hsc := sin_pi_pos ht
      change (X (β 1 t)).1 ≠ 0 ∧ (X (β 1 t)).2 ≠ 0 ∧ invB (X (β 1 t)) = _
      rw [hXa 1 t ht]
      refine ⟨neg_ne_zero.mpr hsc.ne', unit_ne _, ?_⟩
      simp only [arcI, invB, Matrix.cons_val_one, Matrix.cons_val_fin_one, nrm_unit, abs_neg,
        abs_of_pos hsc, neg_div, div_self hsc.ne']
  have hne : ∀ p ∈ K₀, p ≠ s → (X p).1 ≠ 0 ∧ (X p).2 ≠ 0 := by
    intro p hp hps
    obtain ⟨k, t, ht, rfl⟩ := D.cover p hp hps
    obtain ⟨η, -, hv⟩ := harc k
    exact ⟨(hv t ht).1, (hv t ht).2.1⟩
  have hXc : ∀ p, ContinuousAt X p := fun p => (hX p).of_const.self_of_nhds.continuousAt
  have hesm : ∀ p, (X p).1 ≠ 0 → (X p).2 ≠ 0 → SmF (fun _ => e) 0 p := fun p hp hp' => by
    refine (hX p).comp_smooth (f := invB) ?_
    filter_upwards [continuousAt_fst.eventually_ne hp, continuousAt_snd.eventually_ne hp'] with v h1 h2
    exact contDiffAt_invB h1 h2
  have c1 : ∀ p ∈ K₀, p ≠ s → Nice h (fun _ => e) 0 p := by
    intro p hp hps
    have hsm := hesm p (hne p hp hps).1 (hne p hp hps).2
    obtain ⟨k, t, ht, rfl⟩ := D.cover p hp hps
    obtain ⟨η, -, hv⟩ := harc k
    have hpt : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      have := (hasDerivAt_id t).const_mul (2 * Real.pi)
      rw [mul_one] at this
      exact this
    refine D.nice_arc hh hreg ht hsm (fun t ht => (hv t ht).2.2)
      ((hasDerivAt_const t η).prodMk (hpt.cos.prodMk hpt.sin)) fun h0 => ?_
    have h1 : -Real.sin (2 * Real.pi * t) * (2 * Real.pi) = 0 :=
      congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h0
    have h2 : Real.cos (2 * Real.pi * t) * (2 * Real.pi) = 0 :=
      congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h0
    have h3 : (2 * Real.pi) ≠ 0 := by positivity
    rcases sin_or_cos_ne (2 * Real.pi * t) with h4 | h4
    · exact mul_ne_zero (neg_ne_zero.mpr h4) h3 h1
    · exact mul_ne_zero h4 h3 h2
  have c2 : ∀ p ∈ K₀, ∀ p' ∈ K₀, p ≠ s → p' ≠ s → e p = e p' → p = p' := by
    intro p hp p' hp' hps hps' hee
    obtain ⟨i, t, ht, rfl⟩ := D.cover p hp hps
    obtain ⟨i', t', ht', rfl⟩ := D.cover p' hp' hps'
    obtain ⟨η, hi, hv⟩ := harc i
    obtain ⟨η', hi', hv'⟩ := harc i'
    rw [(hv t ht).2.2, (hv' t' ht').2.2] at hee
    have e1 : η = η' := congrArg Prod.fst hee
    have hii : i = i' := by
      have h1 : i = 0 ↔ i' = 0 := by rw [hi, hi', e1]
      omega
    subst hii
    obtain ⟨m, hm⟩ := exists_int_of_angle (congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) hee)
      (congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hee)
    have h1 : t' = t + m * 1 := by
      have h3 : (2 * Real.pi) ≠ 0 := by positivity
      refine mul_left_cancel₀ h3 ?_
      linarith
    have h2 := int_eq_zero_of_lt one_pos h1 (by
      rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2])
    rw [h1, h2]
    simp
  refine Or.inr ⟨?_, sideData_of hh c1 c2 ?_ ?_ ?_⟩
  · intro p hp
    by_cases hps : p = s
    · rw [hps]
      filter_upwards [hPs] with q hq hside using ⟨(hval q hq hside).1, (hval q hq hside).2.1⟩
    · filter_upwards [(hXc p).fst.eventually_ne (hne p hp hps).1,
        (hXc p).snd.eventually_ne (hne p hp hps).2] with q h1 h2 _ using ⟨h1, h2⟩
  · -- an immersion near the saddle
    filter_upwards [hPs.eventually_nhds, D.nice_jac hh] with q hq hjac hside
    have hq0 := hq.self_of_nhds
    have hsideo : ∀ᶠ q' in 𝓝 q, 0 < s' * (h q' - c) :=
      (continuous_const.mul (hh.continuous.sub continuous_const)).continuousAt.eventually_mem
        (Ioi_mem_nhds hside)
    have hcos2 : ∀ q, P q → 0 < Real.cos (2 * (Real.pi * (x q + y q))) := fun q hq => by
      obtain ⟨b3, b4⟩ := abs_lt.mp (hang q hq).1
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hcos := hcos2 q hq0
    set δ := 2 * (Real.pi * (x q + y q)) with hδ
    have hUd : HasFDerivAt (fun z : ℝ × ℝ => Real.tan (2 * (Real.pi * (z.1 + z.2))))
        ((1 / Real.cos δ ^ 2 * (2 * Real.pi)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 / Real.cos δ ^ 2 * (2 * Real.pi)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x q, y q) := by
      have hL : HasFDerivAt (fun z : ℝ × ℝ => 2 * (Real.pi * (z.1 + z.2)))
          ((2 : ℝ) • (Real.pi • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)))
            (x q, y q) :=
        ((hasFDerivAt_fst.add hasFDerivAt_snd).const_mul Real.pi).const_mul 2
      have h1 := HasDerivAt.comp_hasFDerivAt (x q, y q) (h₂ := Real.tan)
        (f := fun z : ℝ × ℝ => 2 * (Real.pi * (z.1 + z.2))) (Real.hasDerivAt_tan hcos.ne') hL
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      change 1 / Real.cos δ ^ 2 * (2 * (Real.pi * (v.1 + v.2))) =
        1 / Real.cos δ ^ 2 * (2 * Real.pi) * v.1 + 1 / Real.cos δ ^ 2 * (2 * Real.pi) * v.2
      ring
    have hUs : ∀ᶠ z in 𝓝 (x q, y q), ContDiffAt ℝ ∞
        (fun z : ℝ × ℝ => Real.tan (2 * (Real.pi * (z.1 + z.2)))) z := by
      have h1 : ContinuousAt (fun z : ℝ × ℝ => Real.cos (2 * (Real.pi * (z.1 + z.2)))) (x q, y q) := by
        fun_prop
      filter_upwards [h1.eventually_ne hcos.ne'] with z hz
      exact ContDiffAt.comp z (g := Real.tan) (Real.contDiffAt_tan.mpr hz) (by fun_prop)
    have hdet : deriv A (x q) * B (y q) * (1 / Real.cos δ ^ 2 * (2 * Real.pi)) -
        A (x q) * deriv B (y q) * (1 / Real.cos δ ^ 2 * (2 * Real.pi)) ≠ 0 := by
      have hk : 0 < 1 / Real.cos δ ^ 2 * (2 * Real.pi) := by positivity
      have a1 := A2 _ hq0.1.1
      have a2 := B2 _ hq0.1.2
      rw [← sub_mul]
      refine mul_ne_zero ?_ hk.ne'
      rcases hsg q hq0 hside with h1 | h1
      · have := mul_pos a1 h1.2.2.2
        have := mul_pos h1.2.2.1 a2
        intro h0; linarith
      · have := mul_neg_of_pos_of_neg a1 h1.2.2.2
        have := mul_neg_of_neg_of_pos h1.2.2.1 a2
        intro h0; linarith
    have hN := hjac _ _ _ hUs hUd hdet
    obtain ⟨n1, n2, η, -, -, -, hv⟩ := hval q hq0 hside
    have he2 : (e q).2.1 ≠ 0 := by rw [hv]; exact hcos.ne'
    refine Nice.recover hN (hesm q n1 n2) (R := fun v => v.2.2.2.2 / v.2.2.2.1) ?_ ?_
    · have h1 : ∀ᶠ v : ℝ × ℝ × (ℝ × ℝ × ℝ) in 𝓝 (0, h q, e q), v.2.2.2.1 ≠ 0 :=
        (by fun_prop : ContinuousAt (fun v : ℝ × ℝ × (ℝ × ℝ × ℝ) => v.2.2.2.1)
          (0, h q, e q)).eventually_ne he2
      filter_upwards [h1] with v hv
      exact ContDiffAt.div (by fun_prop) (by fun_prop) hv
    · refine eventually_snd (P := fun q' => (e q').2.2 / (e q').2.1 =
        Real.tan (2 * (Real.pi * (x q' + y q')))) ?_
      filter_upwards [hq, hsideo] with q' h1 h2
      obtain ⟨-, -, η, -, -, -, hv⟩ := hval q' h1 h2
      rw [hv, Real.tan_eq_sin_div_cos]
  · -- injective near the saddle
    filter_upwards [(continuous_fst.tendsto (s, s)).eventually hPs,
      (continuous_snd.tendsto (s, s)).eventually hPs, D.inj] with z h1 h2 h3 hside hz he'
    have hside2 : 0 < s' * (h z.2 - c) := by rw [← hz]; exact hside
    obtain ⟨-, -, η, hη, hp, hn, hv⟩ := hval z.1 h1 hside
    obtain ⟨-, -, η', hη', hp', hn', hv'⟩ := hval z.2 h2 hside2
    change e z.1 = e z.2 at he'
    rw [hv, hv'] at he'
    have hηη : η = η' := congrArg Prod.fst he'
    have e3 : Real.sin (2 * (Real.pi * (x z.1 + y z.1))) = Real.sin (2 * (Real.pi * (x z.2 + y z.2))) :=
      congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) he'
    obtain ⟨b1, b2⟩ := abs_lt.mp (hang _ h1).1
    obtain ⟨b3, b4⟩ := abs_lt.mp (hang _ h2).1
    have e4 := Real.injOn_sin (⟨by linarith, by linarith⟩ :
      2 * (Real.pi * (x z.1 + y z.1)) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
      (⟨by linarith, by linarith⟩ :
      2 * (Real.pi * (x z.2 + y z.2)) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) e3
    have e5 : x z.1 + y z.1 = x z.2 + y z.2 :=
      mul_left_cancel₀ hpi.ne' (mul_left_cancel₀ two_ne_zero e4)
    have hσ0 : σ ≠ 0 := by rcases D.sgn with h | h <;> rw [h] <;> norm_num
    have hAB : A (x z.1) * B (y z.1) = A (x z.2) * B (y z.2) := by
      refine mul_left_cancel₀ hσ0 ?_
      rw [← h1.2.1, ← h2.2.1, hz]
    have hq1 : (0 < A (x z.1) ∧ 0 < -1 * B (y z.1) ∧ 0 < A (x z.2) ∧ 0 < -1 * B (y z.2)) ∨
        (A (x z.1) < 0 ∧ -1 * B (y z.1) < 0 ∧ A (x z.2) < 0 ∧ -1 * B (y z.2) < 0) := by
      rcases hη with h | h
      · exact Or.inl ⟨(hp h).2.2.1, (hp h).2.2.2, (hp' (hηη ▸ h)).2.2.1, (hp' (hηη ▸ h)).2.2.2⟩
      · exact Or.inr ⟨(hn h).2.2.1, (hn h).2.2.2, (hn' (hηη ▸ h)).2.2.1, (hn' (hηη ▸ h)).2.2.2⟩
    have hq2 : (0 < A (x z.2) ∧ 0 < -1 * B (y z.2) ∧ 0 < A (x z.1) ∧ 0 < -1 * B (y z.1)) ∨
        (A (x z.2) < 0 ∧ -1 * B (y z.2) < 0 ∧ A (x z.1) < 0 ∧ -1 * B (y z.1) < 0) := by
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
    exact h3 hxx (by linarith)
  · -- the saddle and another point
    intro p hp hps
    obtain ⟨ρ, hρ1, hρ2⟩ : ∃ ρ < 1, (e p).2.1 < ρ := by
      obtain ⟨k, t, ht, rfl⟩ := D.cover p hp hps
      obtain ⟨η, -, hv⟩ := harc k
      rw [(hv t ht).2.2]
      have h1 : Real.cos (2 * Real.pi * t) < 1 := by
        rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul]
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t), sin_pi_pos ht]
      exact ⟨(1 + Real.cos (2 * Real.pi * t)) / 2, by linarith, by simp only; linarith⟩
    have h1 : ∀ᶠ q in 𝓝 p, (e q).2.1 < ρ :=
      (c1 p hp hps).1.of_const.self_of_nhds.continuousAt.snd.fst.eventually_mem (Iio_mem_nhds hρ2)
    have h2 : ∀ᶠ q in 𝓝 s, ρ < Real.cos (2 * (Real.pi * (x q + y q))) := by
      have h4 : Continuous fun z : ℝ × ℝ => Real.cos (2 * (Real.pi * (z.1 + z.2))) := by fun_prop
      have h5 := (h4.tendsto 0).comp D.tendsto
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero, mul_zero, Real.cos_zero] at h5
      exact h5.eventually_mem (Ioi_mem_nhds hρ1)
    filter_upwards [(continuous_fst.tendsto (s, p)).eventually (hPs.and h2),
      (continuous_snd.tendsto (s, p)).eventually h1] with z k1 k2 hside hee
    obtain ⟨-, -, η, -, -, -, hv⟩ := hval z.1 k1.1 hside
    change e z.1 = e z.2 at hee
    rw [← hee, hv] at k2
    exact absurd k1.2 (not_lt.mpr (le_of_lt k2))

/-- The singular part at an orientable saddle. -/
theorem singPart_I [SecondCountableTopology M] (hm : IsMorse h)
    (D : SadData h c s x y A B σ K₀ β) (hN : NearI h c s x y β)
    (hreg : ∀ q, h q = c → q ≠ s → Reg h q) : SingPart h c K₀ := by
  have hh := hm.1
  have hpi := Real.pi_pos
  have htwo : ∀ u : ℝ, Real.cos (2 * Real.pi * (1 + u)) = Real.cos (2 * Real.pi * u) ∧
      Real.sin (2 * Real.pi * (1 + u)) = Real.sin (2 * Real.pi * u) ∧
      Real.sin (Real.pi * (1 + u)) = -Real.sin (Real.pi * u) := fun u => by
    rw [show 2 * Real.pi * (1 + u) = 2 * Real.pi * u + 2 * Real.pi by ring,
      show Real.pi * (1 + u) = Real.pi * u + Real.pi by ring]
    exact ⟨Real.cos_add_two_pi _, Real.sin_add_two_pi _, Real.sin_add_pi _⟩
  obtain ⟨X, hX, hXa, hXs⟩ := D.exists_map contDiff_arcI contDiff_xiI (by
    filter_upwards [hN] with q hq k t ht he
    have h1 := D.βmem k t ht
    rw [he] at h1
    have ho : ∀ u : ℝ, u ∈ Ioo (-1 : ℝ) 0 → 1 + u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rcases hq (D.sub _ h1.1) h1.2 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · obtain ⟨rfl, rfl⟩ := D.βinj k 0 t ht _ a2 (he.trans a3.symm)
      simp [arcI, xiI, a1]
    · obtain ⟨rfl, rfl⟩ := D.βinj k 1 t ht _ (ho _ a2) (he.trans a3.symm)
      simp [arcI, xiI, a1, (htwo _).1, (htwo _).2.1, (htwo _).2.2]
    · obtain ⟨rfl, rfl⟩ := D.βinj k 1 t ht _ a2 (he.trans a3.symm)
      simp [arcI, xiI, a1]
    · obtain ⟨rfl, rfl⟩ := D.βinj k 0 t ht _ (ho _ a2) (he.trans a3.symm)
      simp [arcI, xiI, a1, (htwo _).1, (htwo _).2.1, (htwo _).2.2])
  have hσσ : σ * σ = 1 := by rcases D.sgn with h | h <;> rw [h] <;> norm_num
  obtain ⟨S1, n1, i1⟩ := sideI_one hh D hreg hX hXa hXs (s' := σ) hσσ
  have S2 := sideI_two hh D hreg hX hXa hXs (s' := -σ) (by rw [neg_mul, hσσ])
  have hS : SideOK h c 1 K₀ X ∧ SideOK h c (-1) K₀ X := by
    rcases D.sgn with h | h
    · rw [h] at S1 S2; exact ⟨S1, S2⟩
    · rw [h] at S1 S2; rw [neg_neg] at S2; exact ⟨S2, S1⟩
  have hXs0 : X s = (0, 1, 0) := by
    rw [hXs.self_of_nhds, D.x0, D.y0]
    simp [xiI]
  have hX1 : ∀ p ∈ K₀, p ≠ s → (X p).1 ≠ 0 ∧ (X p).1 < 4 := by
    intro p hp hps
    obtain ⟨k, t, ht, rfl⟩ := D.cover p hp hps
    have hsc := sin_pi_pos ht
    have h3 := Real.sin_le_one (Real.pi * t)
    rw [hXa k t ht]
    fin_cases k
    · exact ⟨hsc.ne', by change Real.sin (Real.pi * t) < 4; linarith⟩
    · exact ⟨neg_ne_zero.mpr hsc.ne', by change -Real.sin (Real.pi * t) < 4; linarith⟩
  refine singPart_of_sides hh D.compact (X := X) (fun p hp => ?_) ?_ (fun p hp => ?_) (fun p hp => ?_)
    hS.1 hS.2
  · by_cases hps : p = s
    · subst hps
      obtain ⟨φ, hφ, hsφ, G, hG, hGφ⟩ := D.chart
      set R : ℝ × ℝ × ℝ → ℝ × ℝ := fun v =>
        ((Real.arcsin v.2.2 / (2 * Real.pi) + Real.arcsin v.1 / Real.pi) / 2,
          (Real.arcsin v.2.2 / (2 * Real.pi) - Real.arcsin v.1 / Real.pi) / 2) with hR
      have hR0 : R (0, 1, 0) = 0 := by simp [hR]
      have hRs : ∀ᶠ v in 𝓝 ((0, 1, 0) : ℝ × ℝ × ℝ), ContDiffAt ℝ ∞ R v := by
        have a1 : ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝 (0, 1, 0), v.1 ∈ Ioo (-1 : ℝ) 1 :=
          (by fun_prop : ContinuousAt (fun v : ℝ × ℝ × ℝ => v.1) (0, 1, 0)).eventually_mem
            (Ioo_mem_nhds (by norm_num) (by norm_num))
        have a2 : ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝 (0, 1, 0), v.2.2 ∈ Ioo (-1 : ℝ) 1 :=
          (by fun_prop : ContinuousAt (fun v : ℝ × ℝ × ℝ => v.2.2) (0, 1, 0)).eventually_mem
            (Ioo_mem_nhds (by norm_num) (by norm_num))
        filter_upwards [a1, a2] with v b1 b2
        have d1 := (ContDiffAt.comp v (g := Real.arcsin) (f := fun v : ℝ × ℝ × ℝ => v.1)
          (Real.contDiffAt_arcsin (n := ∞) b1.1.ne' b1.2.ne) (by fun_prop)).div_const Real.pi
        have d2 := (ContDiffAt.comp v (g := Real.arcsin) (f := fun v : ℝ × ℝ × ℝ => v.2.2)
          (Real.contDiffAt_arcsin (n := ∞) b2.1.ne' b2.2.ne) (by fun_prop)).div_const (2 * Real.pi)
        exact ((d2.add d1).div_const 2).prodMk ((d2.sub d1).div_const 2)
      refine ⟨hX p, φ, hφ, hsφ, fun v => G (R v.2.2), ?_, ?_⟩
      · have c1 : Tendsto (fun v : ℝ × ℝ × (ℝ × ℝ × ℝ) => v.2.2) (𝓝 (0, h p, X p)) (𝓝 (0, 1, 0)) := by
          rw [← hXs0]
          exact Continuous.continuousAt (by fun_prop)
        have c2 : Tendsto R (𝓝 (0, 1, 0)) (𝓝 0) := by
          have := hRs.self_of_nhds.continuousAt.tendsto
          rwa [hR0] at this
        filter_upwards [c1.eventually hRs, (c2.comp c1).eventually hG] with v a1 a2
        exact ContDiffAt.comp v (g := G) a2 (ContDiffAt.comp v (g := R) a1 (by fun_prop))
      · refine eventually_snd (P := fun q => G (R (X q)) = φ q) ?_
        obtain ⟨r, hr, hr16, -, -, hbox⟩ := D.near
        filter_upwards [hXs, hGφ, hbox r hr] with q a1 a2 a3
        have k1 : Real.arcsin (Real.sin (2 * Real.pi * (x q + y q))) / (2 * Real.pi) = x q + y q := by
          rw [Real.arcsin_sin]
          · field_simp
          · nlinarith [a3.1.1, a3.2.1]
          · nlinarith [a3.1.2, a3.2.2]
        have k2 : Real.arcsin (Real.sin (Real.pi * (x q - y q))) / Real.pi = x q - y q := by
          rw [Real.arcsin_sin]
          · field_simp
          · nlinarith [a3.1.1, a3.2.2]
          · nlinarith [a3.1.2, a3.2.1]
        have h1 : R (X q) = (x q, y q) := by
          simp only [a1, hR, xiI, k1, k2]
          refine Prod.ext ?_ ?_ <;> simp only <;> ring
        rw [h1, a2]
    · have hpr : projA 0 (X p) ≠ 0 := fun h0 => (hX1 p hp hps).1 (congrArg Prod.fst h0)
      refine Nice.recover (n1 p hp hps) (hX p) (R := fun v => nrm (projA 0 v.2.2)) ?_ ?_
      · have c1 : Tendsto (fun v : ℝ × ℝ × (ℝ × ℝ × ℝ) => v.2.2) (𝓝 (0, h p, X p)) (𝓝 (X p)) :=
          Continuous.continuousAt (by fun_prop)
        filter_upwards [c1.eventually (eventually_contDiffAt_nrm_projA hpr)] with v hv
        exact ContDiffAt.comp v (g := fun w => nrm (projA 0 w)) hv (by fun_prop)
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
    · exact (hX1 p hp hps).2
  · filter_upwards [eventually_reg hm p] with q hq hqc
    exact hq fun h1 => hqc (by rw [h1, D.sub p hp])

end Main

end SurfaceEmbedding.HeightLift
