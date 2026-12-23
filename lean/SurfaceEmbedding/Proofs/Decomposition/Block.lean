-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Triple

@[expose] public section

/-!
# One block

For a member `f` of a partition of unity with compact support finitely many triples of phases represent
the operator `f · Id` on symmetric forms. If this sum is divided into `N` equal cycles, the partial
sums within a cycle change the Hessians by a small amount only.
-/

namespace SurfaceEmbedding.Decomposition

open Set Topology Filter Metric Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

section Smooth

variable [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
/-- Smoothness of a function can be checked in a chart. -/
lemma contMDiffAt_of_read {c : M → ℝ} {ψ : OpenPartialHomeomorph M (E 2)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M} (hp : p ∈ ψ.source)
    (h : ContDiffAt ℝ ∞ (fun x => c (ψ.symm x)) (ψ p)) : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ c p := by
  have h4 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ ((fun x => c (ψ.symm x)) ∘ ψ) p :=
    ContMDiffAt.comp p h.contMDiffAt (contMDiffAt_of_mem_maximalAtlas hψ hp)
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_source.mem_nhds hp] with q hq
  exact (congrArg c (ψ.left_inv hq)).symm

lemma contMDiff_bump [T2Space M] (t : Tri M) {σ : ℝ} (hσ : |σ| < t.δ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (t.bump σ) := by
  intro p
  have hφ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ (chartAt (E 2) p).source := mem_chart_source _ p
  refine contMDiffAt_of_read hφ hp ?_
  exact ContDiffAt.comp (g := fun z : ℝ × E 2 => t.bump z.1 ((chartAt (E 2) p).symm z.2)) _
      (Sys.contDiffAt_symm_bump t hφ hσ ((chartAt (E 2) p).map_source hp))
      (contDiffAt_const.prodMk contDiffAt_id)

end Smooth

lemma bump_zero_pos {t : Tri M} {p : M} (hp : p ∈ t.φ.symm '' ball t.c t.R) : 0 < t.bump 0 p := by
  obtain ⟨x, hx, rfl⟩ := hp
  have h1 : x ∈ t.φ.target := t.closedBall_subset_target
    ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [t.δ_pos]))) hx)
  unfold Tri.bump
  rw [ite_eq_left (t.φ.map_target h1), t.φ.right_inv h1]
  refine expNegInvGlue.pos_of_pos ?_
  rw [mem_ball, dist_eq_norm] at hx
  have := norm_nonneg (x - t.c)
  nlinarith

/-- The conditions for the members of one block, before the division into cycles. -/
structure IsBlock {m : ℕ} (S : Sys M (Fin m)) (γ₀ γ₁ h : Ten M) (f : M → ℝ) : Prop where
  sum_eq : ∀ p H, ∑ q, S.term q 0 p H = f p • (H - asymL H)
  coef_pos : ∀ q, ∀ x ∈ closedBall (S.tri q).c ((S.tri q).R + (S.tri q).δ),
    0 < coef (fun s => phaseC ((S.tri q).α s) (S.tri q).L (S.tri q).c x) (S.dir q)
      (rd h (S.tri q).φ x)
  hess_pos : ∀ q, ∀ x ∈ closedBall (S.tri q).c ((S.tri q).R + (S.tri q).δ),
    ∀ τ ∈ Icc (0 : ℝ) 1,
      0 < hessF (phaseC ((S.tri q).α (S.dir q)) (S.tri q).L (S.tri q).c x) (S.tri q).L
        (rd γ₀ (S.tri q).φ x + τ • rd γ₁ (S.tri q).φ x)
        (pdB (fun y => rd γ₀ (S.tri q).φ y + τ • rd γ₁ (S.tri q).φ y) x)

/-- Finitely many triples represent `f · Id`. -/
theorem exists_block [IsManifold (𝓡 2) ∞ M] [T2Space M] {γ₀ γ₁ h : Ten M} (h0 : IsSmoothSym γ₀)
    (h1 : IsSmoothSym γ₁) (hpos : ∀ t ∈ Icc (0 : ℝ) 1, IsPos (γ₀ + fun p => t • γ₁ p))
    (hh : IsSmoothSym h) (hhpos : IsPos h) {f : M → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hf0 : ∀ p, 0 ≤ f p) (hfc : IsCompact (tsupport f)) {W : Set M} (hW : IsOpen W)
    (hfW : tsupport f ⊆ W) {𝒰 : Set (Set M)} (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) (hcov : ⋃₀ 𝒰 = univ) :
    ∃ (m : ℕ) (S : Sys M (Fin m)), IsBlock S γ₀ γ₁ h f ∧
      ∀ q, (S.tri q).big ⊆ W ∧ ∃ U ∈ 𝒰, (S.tri q).big ⊆ U := by
  classical
  have hloc : ∀ p ∈ tsupport f, ∃ t : Tri M, p ∈ t.φ.symm '' ball t.c t.R ∧
      (t.big ⊆ W ∧ ∃ U ∈ 𝒰, t.big ⊆ U) ∧
      ∀ x ∈ closedBall t.c (t.R + t.δ), ∀ r,
        0 < coef (fun s => phaseC (t.α s) t.L t.c x) r (rd h t.φ x) ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, 0 < hessF (phaseC (t.α r) t.L t.c x) t.L
          (rd γ₀ t.φ x + τ • rd γ₁ t.φ x) (pdB (fun y => rd γ₀ t.φ y + τ • rd γ₁ t.φ y) x) := by
    intro p hp
    obtain ⟨U, hU, hpU⟩ := mem_sUnion.1 (hcov ▸ mem_univ p : p ∈ ⋃₀ 𝒰)
    obtain ⟨t, k1, k2, k3⟩ := exists_tri h0 h1 hpos hh hhpos (p := p) (W := W ∩ U)
      (inter_mem (hW.mem_nhds (hfW hp)) ((h𝒰 U hU).mem_nhds hpU))
    exact ⟨t, k1, ⟨k2.trans inter_subset_left, U, hU, k2.trans inter_subset_right⟩, k3⟩
  choose T hT1 hT2 hT3 using hloc
  have hopen : ∀ p hp, (T p hp).φ.symm '' ball (T p hp).c (T p hp).R ∈ 𝓝 p := by
    intro p hp
    set t := T p hp
    have k1 : ball t.c t.R ⊆ t.φ.target := (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith [t.δ_pos]))).trans t.closedBall_subset_target
    exact (t.φ.symm.isOpen_image_of_subset_source isOpen_ball k1).mem_nhds (hT1 p hp)
  obtain ⟨s, hs⟩ := hfc.elim_nhds_subcover' _ hopen
  let e : Fin s.card ≃ s := s.equivFin.symm
  let τ : Fin s.card → Tri M := fun ν => T (e ν).1 (e ν).1.2
  have hcover : ∀ p ∈ tsupport f, ∃ ν, p ∈ (τ ν).φ.symm '' ball (τ ν).c (τ ν).R := by
    intro p hp
    obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (hs hp)
    refine ⟨e.symm ⟨y, hy⟩, ?_⟩
    simpa [τ] using hpy
  have hδ : ∀ ν, |(0 : ℝ)| < (τ ν).δ := fun ν => by simpa using (τ ν).δ_pos
  set D : M → ℝ := fun p => ∑ ν, (τ ν).bump 0 p ^ 2 with hD
  have hDs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ D :=
    ContMDiff.sum fun ν _ => (contMDiff_bump (τ ν) (hδ ν)).pow 2
  have hD0 : ∀ p, 0 ≤ D p := fun p => Finset.sum_nonneg fun ν _ => sq_nonneg _
  have hDpos : ∀ p ∈ tsupport f, 0 < D p := by
    intro p hp
    obtain ⟨ν, hν⟩ := hcover p hp
    exact Finset.sum_pos' (fun ν _ => sq_nonneg _) ⟨ν, Finset.mem_univ ν, pow_pos (bump_zero_pos hν) 2⟩
  set Q : M → ℝ := fun p => f p / D p with hQ
  have hQs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ Q := by
    intro p
    by_cases hp : p ∈ tsupport f
    · exact (hf p).div₀ (hDs p) (hDpos p hp).ne'
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hp] with q hq
      rw [hQ]
      simp only
      rw [image_eq_zero_of_notMem_tsupport hq, zero_div]
  let g : Fin (s.card * 3) → Fin s.card × Fin 3 := finProdFinEquiv.symm
  let S : Sys M (Fin (s.card * 3)) :=
    { tri := fun q => τ (g q).1
      dir := fun q => (g q).2
      w := fun _ => Q
      w_smooth := fun _ => hQs
      w_nonneg := fun _ p => div_nonneg (hf0 p) (hD0 p)
      lf := locallyFinite_of_finite _ }
  refine ⟨_, S, ⟨?_, ?_, ?_⟩, fun q => hT2 _ _⟩
  · intro p H
    have k1 : ∑ q, S.term q 0 p H = ∑ y : Fin s.card × Fin 3,
        (Q p * (τ y.1).bump 0 p ^ 2) • (coef ((τ y.1).covs p) y.2 H • sqF ((τ y.1).covs p y.2)) := by
      rw [← finProdFinEquiv.symm.sum_comp]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Sys.term_apply]
      simp only [Sys.wt, Sys.pc, Sys.cf, Prod.fst_zero, Prod.snd_zero, add_zero, S, g]
      rfl
    rw [k1, Fintype.sum_prod_type]
    have k2 : ∀ ν, ∑ r, (Q p * (τ ν).bump 0 p ^ 2) •
        (coef ((τ ν).covs p) r H • sqF ((τ ν).covs p r)) =
        (Q p * (τ ν).bump 0 p ^ 2) • (H - asymL H) := by
      intro ν
      by_cases hp : p ∈ (τ ν).big
      · have hpt := (τ ν).mem_big.1 hp
        have k3 : Indep ((τ ν).covs p) := by
          intro a b hab
          simp only [Tri.covs, Tri.cov, cross_pullC]
          refine mul_ne_zero (det2_dB_ne (τ ν).φ_mem hpt.1) ?_
          exact (τ ν).indep _ (closedBall_subset_closedBall (by linarith [(τ ν).δ_pos]) hpt.2) a b hab
        rw [← Finset.smul_sum, eq_sub_of_add_eq' (sum_coef_sqF k3 H)]
      · rw [Tri.bump_eq_zero (hδ ν) hp]
        simp
    simp only [k2]
    rw [← Finset.sum_smul, ← Finset.mul_sum]
    congr 1
    by_cases hp : p ∈ tsupport f
    · exact div_mul_cancel₀ _ (hDpos p hp).ne'
    · simp only [hQ, image_eq_zero_of_notMem_tsupport hp, zero_div, zero_mul]
  · intro q x hx
    exact (hT3 _ _ x hx _).1
  · intro q x hx
    exact (hT3 _ _ x hx _).2

/-- With many cycles the partial sums within a cycle keep the Hessians positive. -/
theorem exists_cycles [IsManifold (𝓡 2) ∞ M] [T2Space M] {m : ℕ} {S : Sys M (Fin m)}
    {γ₀ γ₁ h h' : Ten M} {f : M → ℝ} (hS : IsBlock S γ₀ γ₁ h f) (h0 : IsSmoothSym γ₀)
    (h1 : IsSmoothSym γ₁) (hpos : ∀ t ∈ Icc (0 : ℝ) 1, IsPos (γ₀ + fun p => t • γ₁ p))
    (hh' : IsSmoothSym h') (J : Fin m → Finset (Fin m)) :
    ∃ N : ℕ, 0 < N ∧ ∀ q, ∀ x ∈ closedBall (S.tri q).c ((S.tri q).R + (S.tri q).δ),
      ∀ τ ∈ Icc (0 : ℝ) 1,
        0 < det2 (rd γ₀ (S.tri q).φ x + τ • rd γ₁ (S.tri q).φ x +
          (N : ℝ)⁻¹ • ∑ j ∈ J q, S.termR (S.tri q).φ j 0 x (rd h' (S.tri q).φ x)) ∧
        0 < hessF (phaseC ((S.tri q).α (S.dir q)) (S.tri q).L (S.tri q).c x) (S.tri q).L
          (rd γ₀ (S.tri q).φ x + τ • rd γ₁ (S.tri q).φ x +
            (N : ℝ)⁻¹ • ∑ j ∈ J q, S.termR (S.tri q).φ j 0 x (rd h' (S.tri q).φ x))
          (pdB (fun y => rd γ₀ (S.tri q).φ y + τ • rd γ₁ (S.tri q).φ y +
            (N : ℝ)⁻¹ • ∑ j ∈ J q, S.termR (S.tri q).φ j 0 y (rd h' (S.tri q).φ y)) x) := by
  have key : ∀ q, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ
      closedBall (S.tri q).c ((S.tri q).R + (S.tri q).δ),
        0 < det2 (rd γ₀ (S.tri q).φ z.2 + z.1 • rd γ₁ (S.tri q).φ z.2 +
          s • ∑ j ∈ J q, S.termR (S.tri q).φ j 0 z.2 (rd h' (S.tri q).φ z.2)) ∧
        0 < hessF (phaseC ((S.tri q).α (S.dir q)) (S.tri q).L (S.tri q).c z.2) (S.tri q).L
          (rd γ₀ (S.tri q).φ z.2 + z.1 • rd γ₁ (S.tri q).φ z.2 +
            s • ∑ j ∈ J q, S.termR (S.tri q).φ j 0 z.2 (rd h' (S.tri q).φ z.2))
          (pdB (fun y => rd γ₀ (S.tri q).φ y + z.1 • rd γ₁ (S.tri q).φ y +
            s • ∑ j ∈ J q, S.termR (S.tri q).φ j 0 y (rd h' (S.tri q).φ y)) z.2) := by
    intro q
    set φ := (S.tri q).φ with hφ'
    have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := (S.tri q).φ_mem
    set ξ := phaseC ((S.tri q).α (S.dir q)) (S.tri q).L (S.tri q).c with hξ
    set E₀ : E 2 → Bil := fun y => ∑ j ∈ J q, S.termR φ j 0 y (rd h' φ y) with hE
    set F : ℝ × ℝ → E 2 → Bil := fun a y => rd γ₀ φ y + a.2 • rd γ₁ φ y + a.1 • E₀ y with hF
    refine (isCompact_Icc.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
      (P := fun (s : ℝ) (z : ℝ × E 2) => 0 < det2 (F (s, z.1) z.2) ∧
        0 < hessF (ξ z.2) (S.tri q).L (F (s, z.1) z.2) (pdB (F (s, z.1)) z.2)) ?_
    rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    have hxt : x ∈ φ.target := (S.tri q).closedBall_subset_target hx
    have k1 : ContDiffAt ℝ ∞ E₀ x := ContDiffAt.sum fun j _ =>
      (Sys.contDiffAt_termR_right S hφ j (by simpa using (S.tri j).δ_pos) hxt).clm_apply
        (contDiffAt_rd hh' hφ hxt)
    have k2 : ∀ {g : E 2 → Bil}, ContDiffAt ℝ ∞ g x →
        ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × E 2 => g z.2) ((0, τ), x) := fun hg =>
      ContDiffAt.comp (g := _) ((0, τ), x) hg contDiffAt_snd
    have k3 : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × E 2 => F z.1 z.2) ((0, τ), x) :=
      ((k2 (contDiffAt_rd h0 hφ hxt)).add
        ((contDiffAt_snd.comp _ contDiffAt_fst).smul (k2 (contDiffAt_rd h1 hφ hxt)))).add
        ((contDiffAt_fst.comp _ contDiffAt_fst).smul (k2 k1))
    have hF0 : F (0, τ) = fun y => rd γ₀ φ y + τ • rd γ₁ φ y := by
      funext y
      simp [hF]
    have k4 : 0 < det2 (F (0, τ) x) := by
      rw [hF0]
      exact (det2_rd_pos (hpos τ hτ) (fun p v w =>
        congrArg₂ (· + ·) (h0.1 p v w) (congrArg (τ * ·) (h1.1 p v w))) hφ hxt).1
    have k5 := continuousAt_hessF_family (q := (S.tri q).L) k3
      (continuous_phaseC ((S.tri q).α (S.dir q)) (S.tri q).L (S.tri q).c).continuousAt k4.ne'
    have k6 := continuousAt_det2 k3.continuousAt
    have k7 : ContinuousAt (fun z : ℝ × ℝ × E 2 => ((z.1, z.2.1), z.2.2)) (0, (τ, x)) := by
      fun_prop
    have k8 : ContinuousAt (fun z : ℝ × ℝ × E 2 => hessF (ξ z.2.2) (S.tri q).L
        (F (z.1, z.2.1) z.2.2) (pdB (F (z.1, z.2.1)) z.2.2)) (0, (τ, x)) :=
      ContinuousAt.comp (g := fun z : (ℝ × ℝ) × E 2 => hessF (ξ z.2) (S.tri q).L (F z.1 z.2)
        (pdB (F z.1) z.2)) (f := fun z : ℝ × ℝ × E 2 => ((z.1, z.2.1), z.2.2)) k5 k7
    have k9 : ContinuousAt (fun z : ℝ × ℝ × E 2 => det2 (F (z.1, z.2.1) z.2.2)) (0, (τ, x)) :=
      ContinuousAt.comp (g := fun z : (ℝ × ℝ) × E 2 => det2 (F z.1 z.2))
        (f := fun z : ℝ × ℝ × E 2 => ((z.1, z.2.1), z.2.2)) k6 k7
    refine (continuousAt_const.eventually_lt k9 k4).and (continuousAt_const.eventually_lt k8 ?_)
    change 0 < hessF (ξ x) (S.tri q).L (F (0, τ) x) (pdB (F (0, τ)) x)
    rw [hF0]
    exact hS.hess_pos q x hx τ hτ
  have h2 : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  obtain ⟨N, hN, hN0⟩ := ((h2.eventually (eventually_all.2 key)).and (eventually_gt_atTop 0)).exists
  exact ⟨N, hN0, fun q x hx τ hτ => hN q (τ, x) ⟨hτ, hx⟩⟩

end SurfaceEmbedding.Decomposition
