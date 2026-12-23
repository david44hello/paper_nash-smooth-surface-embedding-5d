-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Perturb

@[expose] public section

/-!
# Triples of phases at a point

A positive form is a combination with positive coefficients of the squares of three pairwise
independent covectors. With these linear parts and a large quadratic term the phases have positive
Hessians for a compact family of metrics on a small disk.
-/

namespace SurfaceEmbedding.Decomposition

open Set Topology Filter Metric Manifold
open scoped ContDiff Manifold

section Algebra

/-- A positive form is a positive combination of three squares. -/
lemma exists_covectors {H : Bil} (hsymm : H 1 0 = H 0 1) (h0 : 0 < H 0 0) (hdet : 0 < det2 H) :
    ∃ α : Fin 3 → E 2, (∀ r, α r ≠ 0) ∧ Indep (fun r i => α r i) ∧
      ∀ r, 0 < coef (fun r i => α r i) r H := by
  set A := H 0 0 with hA
  set B := H 0 1 with hB
  set C := H 1 1 with hC
  have hD : 0 < A * C - B * B := by
    rw [det2, hsymm] at hdet
    exact hdet
  set s := (A * C - B * B) / A ^ 2 + 1 with hs
  have hs0 : 1 < s := by
    have : 0 < (A * C - B * B) / A ^ 2 := by positivity
    linarith
  have hs2 : (A * C - B * B) < A ^ 2 * s ^ 2 := by
    have h1 : A ^ 2 * s = A * C - B * B + A ^ 2 := by
      rw [hs]
      field_simp
    nlinarith [sq_nonneg A, mul_pos (pow_pos h0 2) (sub_pos.2 hs0)]
  refine ⟨![!₂[1, B / A + s], !₂[1, B / A - s], !₂[1, B / A]], ?_, ?_, ?_⟩
  · intro r h
    have h1 := congrArg (fun v : E 2 => v 0) h
    fin_cases r <;> simp at h1
  · intro r r' hr
    fin_cases r <;> fin_cases r' <;> try exact absurd rfl hr
    all_goals simp [cross]
    all_goals
      intro h
      nlinarith
  · have e1 : ((1 : Fin 3) + 1) = 2 := rfl
    have e2 : ((1 : Fin 3) + 2) = 0 := rfl
    have e3 : ((2 : Fin 3) + 1) = 0 := rfl
    have e4 : ((2 : Fin 3) + 2) = 1 := rfl
    have hA0 : A ≠ 0 := h0.ne'
    have hs0' : s ≠ 0 := by positivity
    have hval : ∀ {x y z d : ℝ}, y = d → d ≠ 0 → x = z * d → x / y = z := by
      rintro x y z d rfl hd rfl
      exact mul_div_cancel_right₀ z hd
    have k0 : coef (fun r i => (![!₂[1, B / A + s], !₂[1, B / A - s], !₂[1, B / A]] :
        Fin 3 → E 2) r i) 0 H = (A * C - B * B) / A / (2 * s ^ 2) := by
      rw [coef, coefL_apply]
      refine hval (d := 4 * s ^ 2) ?_ (by positivity) ?_
      · simp [cross]
        ring
      · simp [hsymm, ← hA, ← hB, ← hC]
        field_simp
        ring
    have k1 : coef (fun r i => (![!₂[1, B / A + s], !₂[1, B / A - s], !₂[1, B / A]] :
        Fin 3 → E 2) r i) 1 H = (A * C - B * B) / A / (2 * s ^ 2) := by
      rw [coef, coefL_apply]
      refine hval (d := 4 * s ^ 2) ?_ (by positivity) ?_
      · simp [cross, e1, e2]
        ring
      · simp [hsymm, ← hA, ← hB, ← hC, e1, e2]
        field_simp
        ring
    have k2 : coef (fun r i => (![!₂[1, B / A + s], !₂[1, B / A - s], !₂[1, B / A]] :
        Fin 3 → E 2) r i) 2 H = (A ^ 2 * s ^ 2 - (A * C - B * B)) / A / s ^ 2 := by
      rw [coef, coefL_apply]
      refine hval (d := -(2 * s ^ 2)) ?_ (neg_ne_zero.2 (by positivity)) ?_
      · simp [cross, e3, e4]
        ring
      · simp [hsymm, ← hA, ← hB, ← hC, e3, e4]
        field_simp
        ring
    intro r
    fin_cases r
    · refine lt_of_lt_of_eq ?_ k0.symm
      positivity
    · refine lt_of_lt_of_eq ?_ k1.symm
      positivity
    · refine lt_of_lt_of_eq ?_ k2.symm
      have := sub_pos.2 hs2
      positivity

/-- The Hessian term grows with the quadratic part. -/
lemma hessF_add (ξ : Cov) (q q' : ℝ) (G : Bil) (D : Fin 2 → Bil) :
    hessF ξ (q + q') G D = q * (ξ 0 ^ 2 + ξ 1 ^ 2) + hessF ξ q' G D := by
  rw [hessF, hessF]
  ring

end Algebra

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The Hessian for a smooth family of metrics is continuous in the parameters and the point. -/
lemma continuousAt_hessF_family {F : P → E 2 → Bil} {ξ : E 2 → Cov} {q : ℝ} {a : P} {x : E 2}
    (hF : ContDiffAt ℝ ∞ (fun z : P × E 2 => F z.1 z.2) (a, x)) (hξ : ContinuousAt ξ x)
    (hdet : det2 (F a x) ≠ 0) :
    ContinuousAt (fun z : P × E 2 => hessF (ξ z.2) q (F z.1 z.2) (pdB (F z.1) z.2)) (a, x) :=
  continuousAt_hessF (ContinuousAt.comp (f := Prod.snd) (g := ξ) hξ continuousAt_snd)
    hF.continuousAt (Sys.continuousAt_pdB hF) hdet

lemma continuousAt_det2 {Z : Type*} [TopologicalSpace Z] {F : Z → Bil} {z : Z}
    (hF : ContinuousAt F z) : ContinuousAt (fun y => det2 (F y)) z := by
  have h1 := fun a b => continuousAt_pi.1 (continuousAt_pi.1 hF a) b
  exact ((h1 0 0).mul (h1 1 1)).sub ((h1 0 1).mul (h1 1 0))

lemma continuous_phaseC (β : E 2) (L : ℝ) (c : E 2) : Continuous (phaseC β L c) := by
  refine continuous_pi fun i => ?_
  have h1 : Continuous fun x : E 2 => x i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact continuous_const.add (continuous_const.mul (h1.sub continuous_const))

end Family

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

/-- The matrix of a positive symmetric tensor in a chart. -/
lemma det2_rd_pos {T : Ten M} (hpos : IsPos T) (hsymm : ∀ p v w, T p v w = T p w v)
    {φ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) : 0 < det2 (rd T φ x) ∧ 0 < rd T φ x 0 0 := by
  have h1 := hpos.posDef_tenMat hsymm hφ hx
  have h2 := h1.det_pos
  rw [Matrix.det_fin_two] at h2
  exact ⟨h2, h1.diag_pos⟩

/-- At every point there is a triple of phases with positive Hessians for the metrics `γ₀ + t γ₁`,
`0 ≤ t ≤ 1`, and positive coefficients for `h`, on a disk in a given neighbourhood. -/
theorem exists_tri {γ₀ γ₁ h : Ten M} (h0 : IsSmoothSym γ₀) (h1 : IsSmoothSym γ₁)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, IsPos (γ₀ + fun p => t • γ₁ p)) (hh : IsSmoothSym h)
    (hhpos : IsPos h) {p : M} {W : Set M} (hW : W ∈ 𝓝 p) :
    ∃ t : Tri M, p ∈ t.φ.symm '' ball t.c t.R ∧ t.big ⊆ W ∧
      ∀ x ∈ closedBall t.c (t.R + t.δ), ∀ r,
        0 < coef (fun s => phaseC (t.α s) t.L t.c x) r (rd h t.φ x) ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, 0 < hessF (phaseC (t.α r) t.L t.c x) t.L
          (rd γ₀ t.φ x + τ • rd γ₁ t.φ x) (pdB (fun y => rd γ₀ t.φ y + τ • rd γ₁ t.φ y) x) := by
  set φ := chartAt (E 2) p with hφ'
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ φ.source := mem_chart_source _ p
  set c := φ p with hc
  have hct : c ∈ φ.target := φ.map_source hp
  obtain ⟨hd, h00⟩ := det2_rd_pos hhpos hh.1 hφ hct
  obtain ⟨α, hα0, hαi, hαp⟩ := exists_covectors (H := rd h φ c) (hh.1 _ _ _) h00 hd
  set F : ℝ → E 2 → Bil := fun τ y => rd γ₀ φ y + τ • rd γ₁ φ y with hF
  have hFs : ∀ τ, ContDiffAt ℝ ∞ (fun z : ℝ × E 2 => F z.1 z.2) (τ, c) := fun τ =>
    (ContDiffAt.comp (g := rd γ₀ φ) (τ, c) (contDiffAt_rd h0 hφ hct) contDiffAt_snd).add
      (contDiffAt_fst.smul (ContDiffAt.comp (g := rd γ₁ φ) (τ, c) (contDiffAt_rd h1 hφ hct)
        contDiffAt_snd))
  have hFd : ∀ τ ∈ Icc (0 : ℝ) 1, det2 (F τ c) ≠ 0 := by
    intro τ hτ
    have h2 := (det2_rd_pos (hpos τ hτ) (fun q v w =>
      congrArg₂ (· + ·) (h0.1 q v w) (congrArg (τ * ·) (h1.1 q v w))) hφ hct).1
    exact h2.ne'
  -- a bound for the Hessians without quadratic part
  have hbound : ∀ r, ∃ m : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1,
      m ≤ hessF (fun i => α r i) 0 (F τ c) (pdB (F τ) c) := by
    intro r
    have hcont : ContinuousOn (fun τ => hessF (fun i => α r i) 0 (F τ c) (pdB (F τ) c))
        (Icc (0 : ℝ) 1) := by
      intro τ hτ
      have h2 := continuousAt_hessF_family (ξ := fun _ i => α r i) (q := 0) (hFs τ)
        continuousAt_const (hFd τ hτ)
      exact (ContinuousAt.comp (f := fun τ : ℝ => (τ, c)) h2
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    obtain ⟨m, hm⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddBelow
    exact ⟨m, fun τ hτ => hm ⟨τ, hτ, rfl⟩⟩
  choose m hm using hbound
  have hnorm : ∀ r, 0 < α r 0 ^ 2 + α r 1 ^ 2 := by
    intro r
    have h2 := norm_pos_iff.2 (hα0 r)
    have h3 := EuclideanSpace.real_norm_sq_eq (α r)
    rw [Fin.sum_univ_two] at h3
    rw [← h3]
    positivity
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ r, 0 < L * (α r 0 ^ 2 + α r 1 ^ 2) + m r := by
    have h2 : ∀ r, ∃ l : ℝ, 0 ≤ l ∧ 0 < l * (α r 0 ^ 2 + α r 1 ^ 2) + m r := by
      intro r
      refine ⟨(|m r| + 1) / (α r 0 ^ 2 + α r 1 ^ 2), by have := hnorm r; positivity, ?_⟩
      rw [div_mul_cancel₀ _ (hnorm r).ne']
      linarith [neg_abs_le (m r)]
    choose l hl0 hl using h2
    refine ⟨∑ r, l r, Finset.sum_nonneg fun r _ => hl0 r, fun r => (hl r).trans_le ?_⟩
    have h3 : l r ≤ ∑ r, l r := Finset.single_le_sum (fun r _ => hl0 r) (Finset.mem_univ r)
    have h4 := mul_le_mul_of_nonneg_right h3 (hnorm r).le
    linarith
  have hphase : ∀ r, phaseC (α r) L c c = fun i => α r i := fun r => by
    ext i
    simp [phaseC]
  -- the conditions hold near the centre
  have hhess : ∀ r, ∀ᶠ x in 𝓝 c, ∀ τ ∈ Icc (0 : ℝ) 1,
      0 < hessF (phaseC (α r) L c x) L (F τ x) (pdB (F τ) x) := by
    intro r
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun x τ => 0 < hessF (phaseC (α r) L c x) L (F τ x) (pdB (F τ) x)) fun τ hτ => ?_
    have h2 := continuousAt_hessF_family (q := L) (hFs τ)
      (continuous_phaseC (α r) L c).continuousAt (hFd τ hτ)
    have h3 : ContinuousAt (fun z : E 2 × ℝ => (z.2, z.1)) (c, τ) := continuous_swap.continuousAt
    have h5 : ContinuousAt (fun z : E 2 × ℝ =>
        hessF (phaseC (α r) L c z.1) L (F z.2 z.1) (pdB (F z.2) z.1)) (c, τ) :=
      ContinuousAt.comp (g := fun z : ℝ × E 2 =>
        hessF (phaseC (α r) L c z.2) L (F z.1 z.2) (pdB (F z.1) z.2))
        (f := fun z : E 2 × ℝ => (z.2, z.1)) h2 h3
    refine continuousAt_const.eventually_lt h5 ?_
    change 0 < hessF (phaseC (α r) L c c) L (F τ c) (pdB (F τ) c)
    have h4 := hessF_add (fun i => α r i) L 0 (F τ c) (pdB (F τ) c)
    rw [add_zero] at h4
    rw [hphase, h4]
    linarith [hL r, hm r τ hτ]
  have hphs : ∀ r, ContDiffAt ℝ ∞ (fun x => phaseC (α r) L c x) c := fun r => by
    refine contDiffAt_cov.2 fun i => ?_
    exact contDiffAt_const.add (contDiffAt_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.sub contDiffAt_const))
  have hindep0 : Indep fun r => phaseC (α r) L c c := by simpa only [hphase] using hαi
  have hindep : ∀ᶠ x in 𝓝 c, Indep fun r => phaseC (α r) L c x := by
    refine eventually_all.2 fun r => eventually_all.2 fun s => ?_
    by_cases hrs : r = s
    · exact Eventually.of_forall fun x h => absurd hrs h
    · filter_upwards [(contDiffAt_cross (hphs r) (hphs s)).continuousAt.eventually_ne
        (hindep0 r s hrs)] with x hx _ using hx
  have hcoef : ∀ r, ∀ᶠ x in 𝓝 c, 0 < coef (fun s => phaseC (α s) L c x) r (rd h φ x) := by
    intro r
    have h2 := ((contDiffAt_coef hphs hindep0 r).clm_apply (contDiffAt_rd hh hφ hct)).continuousAt
    refine continuousAt_const.eventually_lt h2 ?_
    simpa only [hphase] using hαp r
  have hWe : ∀ᶠ x in 𝓝 c, φ.symm x ∈ W := by
    refine (φ.continuousAt_symm hct).eventually ?_
    rwa [hc, φ.left_inv hp]
  have htgt : ∀ᶠ x in 𝓝 c, x ∈ φ.target := φ.open_target.mem_nhds hct
  obtain ⟨e, he, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (htgt.and (hindep.and (hWe.and ((eventually_all.2 hcoef).and (eventually_all.2 hhess)))))
  obtain ⟨a, ha0, ha⟩ : ∃ a > 0, ∀ r, a ≤ ‖α r‖ := by
    have h2 := fun r => norm_pos_iff.2 (hα0 r)
    refine ⟨min (‖α 0‖) (min (‖α 1‖) (‖α 2‖)), lt_min (h2 0) (lt_min (h2 1) (h2 2)), fun r => ?_⟩
    fin_cases r <;> simp
  set η : ℝ := min (e / 3) (a / (2 * (1 + 3 * L))) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η + 2 * η ≤ e := by
    have := min_le_left (e / 3) (a / (2 * (1 + 3 * L)))
    linarith
  have hη2 : η + L * (η + 2 * η) < a := by
    have h2 : η ≤ a / (2 * (1 + 3 * L)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  have hsub : closedBall c (η + 2 * η) ⊆ closedBall c e := closedBall_subset_closedBall hη1
  refine ⟨{ φ := φ, φ_mem := hφ, c := c, R := η, δ := η, L := L, α := α, R_pos := hη0, δ_pos := hη0,
            L_nonneg := hL0
            ball_subset := fun x hx => (hball (hsub hx)).1
            large := fun r => hη2.trans_le (ha r)
            indep := fun x hx => (hball (hsub hx)).2.1 }, ?_, ?_, ?_⟩
  · exact ⟨c, mem_ball_self hη0, φ.left_inv hp⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hball (hsub (closedBall_subset_closedBall (by linarith) hx))).2.2.1
  · intro x hx r
    have h2 := (hball (hsub (closedBall_subset_closedBall (by linarith) hx))).2.2.2
    exact ⟨h2.1 r, h2.2 r⟩

end SurfaceEmbedding.Decomposition
