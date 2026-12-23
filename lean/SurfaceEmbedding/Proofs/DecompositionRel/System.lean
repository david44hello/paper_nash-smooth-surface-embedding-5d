-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.System

@[expose] public section

/-!
# Systems with prescribed good centres

The centre of a triple may be moved a little: with the linear parts `α + L w` around the centre `c + w` the
differentials of the phases do not change. So the centres of all disks of the system for Lemma 2.4 can be
taken from given dense subsets of the charts.
-/

namespace SurfaceEmbedding.DecompositionRel

open Set Topology Filter Metric Manifold Decomposition
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

lemma phaseC_shift (α w : E 2) (L : ℝ) (c x : E 2) :
    phaseC (α + L • w) L (c + w) x = phaseC α L c x := by
  ext i
  simp [phaseC]
  ring

/-- A triple with a slightly moved centre. The differentials of the phases stay the same. -/
lemma exists_shift (t : Tri M) {p : M} (hp : p ∈ t.φ.symm '' ball t.c t.R) {G : Set (E 2)}
    (hG : Dense G) : ∃ t' : Tri M, t'.φ = t.φ ∧ t'.L = t.L ∧ t'.c ∈ G ∧
      p ∈ t.φ.symm '' ball t'.c t'.R ∧
      closedBall t'.c (t'.R + t'.δ) ⊆ closedBall t.c (t.R + t.δ) ∧
      ∀ r x, phaseC (t'.α r) t.L t'.c x = phaseC (t.α r) t.L t.c x := by
  obtain ⟨x, hx, rfl⟩ := hp
  have hδ := t.δ_pos
  have hL := t.L_nonneg
  rw [mem_ball] at hx
  obtain ⟨c, hc, hcG⟩ := Metric.dense_iff.1 hG t.c (min (t.δ / 4) (t.R - dist x t.c))
    (lt_min (by positivity) (sub_pos.2 hx))
  rw [mem_ball] at hc
  have h1 : dist c t.c < t.δ / 4 := hc.trans_le (min_le_left _ _)
  have h2 : dist c t.c < t.R - dist x t.c := hc.trans_le (min_le_right _ _)
  have h3 : ‖c - t.c‖ < t.δ / 4 := by rwa [← dist_eq_norm]
  have hsub : ∀ {r r' : ℝ}, r + t.δ / 4 ≤ r' → closedBall c r ⊆ closedBall t.c r' := fun h =>
    closedBall_subset_closedBall' (by linarith)
  have hph : ∀ r y, phaseC (t.α r + t.L • (c - t.c)) t.L c y = phaseC (t.α r) t.L t.c y := by
    intro r y
    have h4 := phaseC_shift (t.α r) (c - t.c) t.L t.c y
    rwa [add_sub_cancel] at h4
  refine ⟨{ φ := t.φ
            φ_mem := t.φ_mem
            c := c
            R := t.R
            δ := t.δ / 4
            L := t.L
            α := fun r => t.α r + t.L • (c - t.c)
            R_pos := t.R_pos
            δ_pos := by positivity
            L_nonneg := hL
            ball_subset := (hsub (by linarith)).trans t.ball_subset
            large := fun r => ?_
            indep := fun y hy => ?_ }, rfl, rfl, hcG, ⟨x, ?_, rfl⟩, hsub (by simp only; linarith), hph⟩
  · have h4 := t.large r
    have h5 : ‖t.α r‖ ≤ ‖t.α r + t.L • (c - t.c)‖ + t.L * ‖c - t.c‖ := by
      have h6 := norm_sub_le (t.α r + t.L • (c - t.c)) (t.L • (c - t.c))
      rwa [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hL] at h6
    have h6 : t.L * ‖c - t.c‖ ≤ t.L * (t.δ / 4) := mul_le_mul_of_nonneg_left h3.le hL
    have h7 : 0 ≤ t.L * t.δ := by positivity
    nlinarith
  · simp only [hph]
    exact t.indep y (hsub (by linarith) hy)
  · rw [mem_ball]
    have h4 := dist_triangle_right x c t.c
    linarith

/-- The triple of phases at a point with a centre in a given dense set. -/
theorem exists_tri [IsManifold (𝓡 2) ∞ M] {γ₀ γ₁ h : Ten M} (h0 : IsSmoothSym γ₀)
    (h1 : IsSmoothSym γ₁) (hpos : ∀ t ∈ Icc (0 : ℝ) 1, IsPos (γ₀ + fun p => t • γ₁ p))
    (hh : IsSmoothSym h) (hhpos : IsPos h) {G : OpenPartialHomeomorph M (E 2) → Set (E 2)}
    (hG : ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, Dense (G φ)) {p : M} {W : Set M} (hW : W ∈ 𝓝 p) :
    ∃ t : Tri M, p ∈ t.φ.symm '' ball t.c t.R ∧ t.big ⊆ W ∧ t.c ∈ G t.φ ∧
      ∀ x ∈ closedBall t.c (t.R + t.δ), ∀ r,
        0 < coef (fun s => phaseC (t.α s) t.L t.c x) r (rd h t.φ x) ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, 0 < hessF (phaseC (t.α r) t.L t.c x) t.L
          (rd γ₀ t.φ x + τ • rd γ₁ t.φ x) (pdB (fun y => rd γ₀ t.φ y + τ • rd γ₁ t.φ y) x) := by
  obtain ⟨t, k1, k2, k3⟩ := Decomposition.exists_tri h0 h1 hpos hh hhpos hW
  obtain ⟨t', e1, e2, e3, e4, e5, e6⟩ := exists_shift t k1 (hG t.φ t.φ_mem)
  refine ⟨t', by rwa [e1], ?_, by rwa [e1], fun x hx r => ?_⟩
  · rw [Tri.big, e1]
    exact (image_mono e5).trans k2
  · simp only [e1, e2, e6]
    exact k3 x (e5 hx) r

/-- Finitely many triples with good centres represent `f · Id`. -/
theorem exists_block [IsManifold (𝓡 2) ∞ M] [T2Space M] {γ₀ γ₁ h : Ten M} (h0 : IsSmoothSym γ₀)
    (h1 : IsSmoothSym γ₁) (hpos : ∀ t ∈ Icc (0 : ℝ) 1, IsPos (γ₀ + fun p => t • γ₁ p))
    (hh : IsSmoothSym h) (hhpos : IsPos h) {f : M → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hf0 : ∀ p, 0 ≤ f p) (hfc : IsCompact (tsupport f)) {W : Set M} (hW : IsOpen W)
    (hfW : tsupport f ⊆ W) {𝒰 : Set (Set M)} (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) (hcov : ⋃₀ 𝒰 = univ)
    {G : OpenPartialHomeomorph M (E 2) → Set (E 2)}
    (hG : ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, Dense (G φ)) :
    ∃ (m : ℕ) (S : Sys M (Fin m)), IsBlock S γ₀ γ₁ h f ∧
      ∀ q, ((S.tri q).big ⊆ W ∧ ∃ U ∈ 𝒰, (S.tri q).big ⊆ U) ∧ (S.tri q).c ∈ G (S.tri q).φ := by
  classical
  have hloc : ∀ p ∈ tsupport f, ∃ t : Tri M, p ∈ t.φ.symm '' ball t.c t.R ∧
      ((t.big ⊆ W ∧ ∃ U ∈ 𝒰, t.big ⊆ U) ∧ t.c ∈ G t.φ) ∧
      ∀ x ∈ closedBall t.c (t.R + t.δ), ∀ r,
        0 < coef (fun s => phaseC (t.α s) t.L t.c x) r (rd h t.φ x) ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, 0 < hessF (phaseC (t.α r) t.L t.c x) t.L
          (rd γ₀ t.φ x + τ • rd γ₁ t.φ x) (pdB (fun y => rd γ₀ t.φ y + τ • rd γ₁ t.φ y) x) := by
    intro p hp
    obtain ⟨U, hU, hpU⟩ := mem_sUnion.1 (hcov ▸ mem_univ p : p ∈ ⋃₀ 𝒰)
    obtain ⟨t, k1, k2, k4, k3⟩ := exists_tri h0 h1 hpos hh hhpos hG (p := p) (W := W ∩ U)
      (inter_mem (hW.mem_nhds (hfW hp)) ((h𝒰 U hU).mem_nhds hpU))
    exact ⟨t, k1, ⟨⟨k2.trans inter_subset_left, U, hU, k2.trans inter_subset_right⟩, k4⟩, k3⟩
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

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M]

/-- For every surface there is a system with good centres for which the conditions hold at the parameter
zero. -/
theorem exists_system {γ h : Ten M} (hγ : IsSmoothSym γ) (hγpos : IsPos γ) (hh : IsSmoothSym h)
    (hhpos : IsPos h) {ψ : M → ℝ} (hψ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ψ) (hψ0 : ∀ p, 0 ≤ ψ p)
    {𝒰 : Set (Set M)} (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) (hcov : ⋃₀ 𝒰 = univ)
    {G : OpenPartialHomeomorph M (E 2) → Set (E 2)}
    (hG : ∀ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, Dense (G φ)) :
    ∃ (N m : ℕ → ℕ) (S : Sys M (Idx N m)), (∀ p, ∃ i, p ∈ (S.tri i).big) ∧
      (∀ i, ∃ U ∈ 𝒰, (S.tri i).big ⊆ U) ∧ (∀ i, (S.tri i).c ∈ G (S.tri i).φ) ∧
      ∀ i, ∀ x ∈ closedBall (S.tri i).c ((S.tri i).R + (S.tri i).δ),
        S.Good (fun i => Finset.Iio i) γ h (fun p => ψ p • h p) (fun _ => 0) i x := by
  obtain ⟨f, W, hfW, hW, hf1⟩ := exists_partition M
  set h' : Ten M := fun p => ψ p • h p with hh'def
  have hh' : IsSmoothSym h' := isSmoothSym_smul hh hψ
  have hnn : ∀ p, ∀ v : TangentSpace (𝓡 2) p, 0 ≤ h' p v v := fun p v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact mul_nonneg (hψ0 p) (hhpos p v hv).le
  -- the metric before a block and the increment of a block
  set F : ℕ → M → ℝ := fun l p => ∑ a ∈ Finset.range l, f a p with hF
  have hFs : ∀ l, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (F l) := fun l =>
    ContMDiff.sum fun a _ => (hfW a).1
  have hF0 : ∀ l p, 0 ≤ F l p := fun l p => Finset.sum_nonneg fun a _ => (hfW a).2.1 p
  set γ₀ : ℕ → Ten M := fun l => γ + fun p => F l p • h' p with hγ₀
  set γ₁ : ℕ → Ten M := fun l p => f l p • h' p with hγ₁
  have h0 : ∀ l, IsSmoothSym (γ₀ l) := fun l => hγ.add (isSmoothSym_smul hh' (hFs l))
  have h1 : ∀ l, IsSmoothSym (γ₁ l) := fun l => isSmoothSym_smul hh' (hfW l).1
  have hpos : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, IsPos (γ₀ l + fun p => t • γ₁ l p) := by
    intro l t ht p v hv
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (hγpos p v hv)
      (mul_nonneg (hF0 l p) (hnn p v)))
      (mul_nonneg ht.1 (mul_nonneg ((hfW l).2.1 p) (hnn p v)))
  have hblock := fun l => exists_block (h0 l) (h1 l) (hpos l) hh hhpos (hfW l).1 (hfW l).2.1
    (hfW l).2.2.1 (hfW l).2.2.2.1 (hfW l).2.2.2.2 h𝒰 hcov hG
  choose m B hBl hBW using hblock
  have hcyc := fun l => exists_cycles (hBl l) (h0 l) (h1 l) (hpos l) hh' fun q => Finset.Iio q
  choose N hN hcyc using hcyc
  set S := mkSys N B hW fun l q => (hBW l q).1.1 with hS
  have hA : ∀ p, S.opA (fun _ => 0) p = 1 :=
    mkSys_opA hN hBl (fun l => (hfW l).2.2.2.2) hf1
  have hadm : S.Adm fun _ => 0 := adm_zero S
  refine ⟨N, m, S, ?_, fun i => (hBW _ _).1.2, fun i => (hBW _ _).2, ?_⟩
  · intro p
    by_contra hne
    push Not at hne
    have k1 := Sys.opA_eq_sum (J := ∅) hadm fun i _ => hne i
    rw [hA, Finset.sum_empty, add_zero] at k1
    have k2 := congrArg (fun A : Bil →L[ℝ] Bil => A (sqF fun _ => 1) 0 0) k1
    simp [asymL_apply, sqF] at k2
  · intro i x hx
    set φ := (S.tri i).φ with hφ'
    have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := (S.tri i).φ_mem
    have hsol : ∀ (H : Ten M), ∀ y ∈ φ.target, S.solR φ (fun _ => 0) H y = rd H φ y := by
      intro H y hy
      rw [rd_eq_pull, Sys.solR, rd_eq_pull,
        ← Sys.pull_inverse hφ hadm hy (by rw [hA]; exact isUnit_one), hA, Ring.inverse_one, one_apply_eq_self]
    have hxt : x ∈ φ.target := (S.tri i).closedBall_subset_target hx
    have hNi : (N i.1 : ℝ) ≠ 0 := by exact_mod_cast (hN i.1).ne'
    set τ : ℝ := (N i.1 : ℝ)⁻¹ * (i.2.1 : ℕ) with hτ
    have hτ1 : τ ∈ Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [hτ, inv_mul_le_iff₀ (by exact_mod_cast hN i.1), mul_one]
        exact_mod_cast i.2.1.2.le
    -- the partial sums in the chart of the disk
    have hpart : ∀ y ∈ φ.target, S.partR φ (fun _ => 0) (Finset.Iio i) γ h' y =
        rd (γ₀ i.1) φ y + τ • rd (γ₁ i.1) φ y + (N i.1 : ℝ)⁻¹ • ∑ j ∈ Finset.Iio i.2.2,
          (B i.1).termR φ j 0 y (rd h' φ y) := by
      intro y hy
      have k1 : ∀ l, ∑ q, (N l : ℝ)⁻¹ • (B l).termR φ q 0 y (rd h' φ y) =
          (N l : ℝ)⁻¹ • f l (φ.symm y) • rd h' φ y := fun l => by
        rw [← Finset.smul_sum, block_sum_read (hBl l) hφ hy hh'.1]
      have k2 : ∀ l, N l • (N l : ℝ)⁻¹ • f l (φ.symm y) • rd h' φ y =
          f l (φ.symm y) • rd h' φ y := fun l => by
        have : (N l : ℝ) ≠ 0 := by exact_mod_cast (hN l).ne'
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ this, one_smul]
      rw [Sys.partR, hsol h' y hy]
      simp only [hS, mkSys_termR, smul_apply]
      rw [Idx.sum_Iio i fun l q => (N l : ℝ)⁻¹ • (B l).termR φ q 0 y (rd h' φ y)]
      simp only [k1, k2]
      have k3 : rd (γ₀ i.1) φ y = rd γ φ y + F i.1 (φ.symm y) • rd h' φ y := rfl
      have k4 : rd (γ₁ i.1) φ y = f i.1 (φ.symm y) • rd h' φ y := rfl
      rw [k3, k4, ← Finset.sum_smul, ← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul (_ : ℝ) (N i.1 : ℝ)⁻¹, mul_comm ((i.2.1 : ℕ) : ℝ), ← hτ]
      abel
    have hpart' : S.partR φ (fun _ => 0) (Finset.Iio i) γ h' =ᶠ[𝓝 x] fun y =>
        rd (γ₀ i.1) φ y + τ • rd (γ₁ i.1) φ y + (N i.1 : ℝ)⁻¹ • ∑ j ∈ Finset.Iio i.2.2,
          (B i.1).termR φ j 0 y (rd h' φ y) := by
      filter_upwards [φ.open_target.mem_nhds hxt] with y hy using hpart y hy
    have hpd : pdB (S.partR φ (fun _ => 0) (Finset.Iio i) γ h') x = pdB (fun y =>
        rd (γ₀ i.1) φ y + τ • rd (γ₁ i.1) φ y + (N i.1 : ℝ)⁻¹ • ∑ j ∈ Finset.Iio i.2.2,
          (B i.1).termR φ j 0 y (rd h' φ y)) x := by
      funext k
      rw [pdB, hpart'.fderiv_eq]
      rfl
    have hc := hcyc i.1 i.2.2 x hx τ hτ1
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (Sys.isUnit_opR_iff hφ hadm hxt).2 (by rw [hA]; exact isUnit_one)
    · rw [hsol h x hxt]
      have k1 : S.cfR φ i x = coef (fun s => phaseC ((S.tri i).α s) (S.tri i).L (S.tri i).c x)
          (S.dir i) := by
        rw [Sys.cfR]
        congr 1
        funext s
        exact (S.tri i).cov_read_self _ hxt
      rw [k1]
      exact (hBl i.1).coef_pos i.2.2 x hx
    · rw [hpart x hxt]
      exact hc.1
    · rw [hpart x hxt, hpd]
      have k1 : (S.tri i).α (S.dir i) + (0 : ℝ × E 2).2 = (S.tri i).α (S.dir i) := add_zero _
      rw [k1]
      exact hc.2

end SurfaceEmbedding.DecompositionRel
