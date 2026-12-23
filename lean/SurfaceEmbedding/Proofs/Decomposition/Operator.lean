-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Disk

@[expose] public section

/-!
# The operator of a locally finite system of phases

Each member of a system has a triple of phases, one of the three directions and a weight. For
parameters `θ` (change of the radius and of the linear part) the member gives the operator
`H ↦ b² ℓ(H) dx²`, where `ℓ` is the coefficient for the unchanged phases. The sum of these operators and of
the antisymmetric part is `opA`. It depends smoothly on the parameters and the point.
-/

namespace SurfaceEmbedding.Decomposition

open Set Topology Filter Metric Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

namespace Tri

variable (t : Tri M)

open Classical in
/-- A flat bump that is positive exactly on the disk of radius `R + σ`. -/
noncomputable def bump (σ : ℝ) (p : M) : ℝ :=
  if p ∈ t.φ.source then expNegInvGlue ((t.R + σ) ^ 2 - ‖t.φ p - t.c‖ ^ 2) else 0

variable {t}

lemma bump_nonneg (σ : ℝ) (p : M) : 0 ≤ t.bump σ p := by
  unfold bump
  split_ifs
  · exact expNegInvGlue.nonneg _
  · exact le_rfl

lemma bump_eq_zero {σ : ℝ} (hσ : |σ| < t.δ) {p : M} (hp : p ∉ t.big) : t.bump σ p = 0 := by
  unfold bump
  split_ifs with h
  · refine expNegInvGlue.zero_of_nonpos ?_
    have h1 : t.R + t.δ < ‖t.φ p - t.c‖ := by
      by_contra h2
      exact hp (t.mem_big.2 ⟨h, by simpa [dist_eq_norm] using not_lt.1 h2⟩)
    have h3 := t.R_pos
    have h4 := abs_lt.1 hσ
    nlinarith
  · rfl

lemma bump_pos_iff {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < t.δ) {p : M} :
    0 < t.bump σ p ↔ p ∈ t.φ.symm '' ball t.c (t.R + σ) := by
  have h3 := t.R_pos
  constructor
  · intro h
    unfold bump at h
    split_ifs at h with hs
    · have h1 : 0 < (t.R + σ) ^ 2 - ‖t.φ p - t.c‖ ^ 2 := by
        by_contra h2
        rw [expNegInvGlue.zero_of_nonpos (not_lt.1 h2)] at h
        exact lt_irrefl _ h
      refine ⟨t.φ p, ?_, t.φ.left_inv hs⟩
      rw [mem_ball, dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)
    · exact absurd h (lt_irrefl _)
  · rintro ⟨x, hx, rfl⟩
    have h1 : x ∈ t.φ.target := t.closedBall_subset_target
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hx)
    unfold bump
    rw [ite_eq_left (t.φ.map_target h1), t.φ.right_inv h1]
    refine expNegInvGlue.pos_of_pos ?_
    rw [mem_ball, dist_eq_norm] at hx
    have := norm_nonneg (x - t.c)
    nlinarith

end Tri

/-- A locally finite system of phases with weights. -/
structure Sys (M : Type*) [TopologicalSpace M] [ChartedSpace (E 2) M] (ι : Type*) where
  tri : ι → Tri M
  dir : ι → Fin 3
  w : ι → M → ℝ
  w_smooth : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (w i)
  w_nonneg : ∀ i p, 0 ≤ w i p
  lf : LocallyFinite fun i => (tri i).big

namespace Sys

variable {ι : Type*} (S : Sys M ι)

/-- The squared cutoff of a member. -/
noncomputable def wt (i : ι) (σ : ℝ) (p : M) : ℝ := (S.w i p + σ) * (S.tri i).bump σ p ^ 2

/-- The differential of the changed phase of a member. -/
noncomputable def pc (i : ι) (a : E 2) (p : M) : Cov := (S.tri i).cov ((S.tri i).α (S.dir i) + a) p

/-- The coefficient of a form for the unchanged phases of a member. -/
noncomputable def cf (i : ι) (p : M) : Bil →L[ℝ] ℝ := coef ((S.tri i).covs p) (S.dir i)

/-- The operator of a member. -/
noncomputable def term (i : ι) (q : ℝ × E 2) (p : M) : Bil →L[ℝ] Bil :=
  S.wt i q.1 p • (S.cf i p).smulRight (sqF (S.pc i q.2 p))

/-- The operator of the system. -/
noncomputable def opA (θ : ι → ℝ × E 2) (p : M) : Bil →L[ℝ] Bil :=
  asymL + ∑ᶠ i, S.term i (θ i) p

/-- The changed phase read in a chart. -/
noncomputable def pcR (ψ : OpenPartialHomeomorph M (E 2)) (i : ι) (a : E 2) (x : E 2) : Cov :=
  pullC (S.pc i a (ψ.symm x)) (frB ψ x)

/-- The coefficient of a form read in a chart. -/
noncomputable def cfR (ψ : OpenPartialHomeomorph M (E 2)) (i : ι) (x : E 2) : Bil →L[ℝ] ℝ :=
  coef (fun r => pullC ((S.tri i).covs (ψ.symm x) r) (frB ψ x)) (S.dir i)

/-- The operator of a member read in a chart. -/
noncomputable def termR (ψ : OpenPartialHomeomorph M (E 2)) (i : ι) (q : ℝ × E 2) (x : E 2) :
    Bil →L[ℝ] Bil :=
  S.wt i q.1 (ψ.symm x) • (S.cfR ψ i x).smulRight (sqF (S.pcR ψ i q.2 x))

/-- The operator of the system read in a chart. -/
noncomputable def opR (ψ : OpenPartialHomeomorph M (E 2)) (θ : ι → ℝ × E 2) (x : E 2) :
    Bil →L[ℝ] Bil :=
  asymL + ∑ᶠ i, S.termR ψ i (θ i) x

/-- The admissible parameters. -/
def Adm (θ : ι → ℝ × E 2) : Prop := ∀ i, |(θ i).1| < (S.tri i).δ ∧ ‖(θ i).2‖ < (S.tri i).δ

variable {S}

lemma term_apply (i : ι) (q : ℝ × E 2) (p : M) (H : Bil) :
    S.term i q p H = S.wt i q.1 p • (S.cf i p H • sqF (S.pc i q.2 p)) := rfl

lemma termR_apply (ψ : OpenPartialHomeomorph M (E 2)) (i : ι) (q : ℝ × E 2) (x : E 2) (H : Bil) :
    S.termR ψ i q x H = S.wt i q.1 (ψ.symm x) • (S.cfR ψ i x H • sqF (S.pcR ψ i q.2 x)) := rfl

lemma wt_eq_zero {i : ι} {σ : ℝ} (hσ : |σ| < (S.tri i).δ) {p : M} (hp : p ∉ (S.tri i).big) :
    S.wt i σ p = 0 := by
  rw [wt, Tri.bump_eq_zero hσ hp]
  simp

lemma term_eq_zero {i : ι} {q : ℝ × E 2} (hσ : |q.1| < (S.tri i).δ) {p : M}
    (hp : p ∉ (S.tri i).big) : S.term i q p = 0 := by
  rw [term, wt_eq_zero hσ hp, zero_smul]

lemma termR_eq_zero {ψ : OpenPartialHomeomorph M (E 2)} {i : ι} {q : ℝ × E 2}
    (hσ : |q.1| < (S.tri i).δ) {x : E 2} (hp : ψ.symm x ∉ (S.tri i).big) : S.termR ψ i q x = 0 := by
  rw [termR, wt_eq_zero hσ hp, zero_smul]

lemma opA_eq_sum {θ : ι → ℝ × E 2} (hθ : S.Adm θ) {p : M} {J : Finset ι}
    (hJ : ∀ i ∉ J, p ∉ (S.tri i).big) : S.opA θ p = asymL + ∑ i ∈ J, S.term i (θ i) p := by
  rw [opA, finsum_eq_sum_of_support_subset]
  intro i hi
  by_contra h
  exact hi (term_eq_zero (hθ i).1 (hJ i h))

lemma opR_eq_sum {ψ : OpenPartialHomeomorph M (E 2)} {θ : ι → ℝ × E 2} (hθ : S.Adm θ) {x : E 2}
    {J : Finset ι} (hJ : ∀ i ∉ J, ψ.symm x ∉ (S.tri i).big) :
    S.opR ψ θ x = asymL + ∑ i ∈ J, S.termR ψ i (θ i) x := by
  rw [opR, finsum_eq_sum_of_support_subset]
  intro i hi
  by_contra h
  exact hi (termR_eq_zero (hθ i).1 (hJ i h))

/-- Near a point only finitely many members matter. -/
lemma exists_finset_near (S : Sys M ι) (p : M) :
    ∃ J : Finset ι, ∀ᶠ q in 𝓝 p, ∀ i ∉ J, q ∉ (S.tri i).big := by
  obtain ⟨U, hU, hf⟩ := S.lf p
  refine ⟨hf.toFinset, ?_⟩
  filter_upwards [hU] with q hq i hi h
  exact hi (hf.mem_toFinset.2 ⟨q, h, hq⟩)

section Reading

variable [IsManifold (𝓡 2) ∞ M] {ψ : OpenPartialHomeomorph M (E 2)}

/-- The operator of a member commutes with reading in a chart. -/
lemma termR_pull (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ ψ.target) (i : ι)
    (q : ℝ × E 2) (H : Bil) :
    S.termR ψ i q x (pull H (frB ψ x)) = pull (S.term i q (ψ.symm x) H) (frB ψ x) := by
  rw [termR_apply, term_apply, cfR, coef_pull (det2_frB_ne hψ hx), pcR, ← sqF_pull,
    ← pullL_apply, ← pullL_apply, map_smul, map_smul]
  rfl

lemma cfR_pull (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ ψ.target) (i : ι)
    (H : Bil) : S.cfR ψ i x (pull H (frB ψ x)) = S.cf i (ψ.symm x) H :=
  coef_pull (det2_frB_ne hψ hx) _ _ _

/-- The operator of the system commutes with reading in a chart. -/
lemma opR_pull (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {θ : ι → ℝ × E 2} (hθ : S.Adm θ)
    {x : E 2} (hx : x ∈ ψ.target) (H : Bil) :
    S.opR ψ θ x (pull H (frB ψ x)) = pull (S.opA θ (ψ.symm x) H) (frB ψ x) := by
  obtain ⟨J, hJ⟩ := S.exists_finset_near (ψ.symm x)
  rw [opR_eq_sum hθ hJ.self_of_nhds, opA_eq_sum hθ hJ.self_of_nhds, add_apply, add_apply,
    sum_apply, sum_apply, ← pullL_apply _ (_ + _), map_add, map_sum, pullL_apply,
    asymL_pull]
  congr 1
  exact Finset.sum_congr rfl fun i _ => termR_pull hψ hx i _ H

/-- A linear map that is bijective is a unit. -/
lemma isUnit_of_injective {A : Bil →L[ℝ] Bil} (hA : Function.Injective A) : IsUnit A := by
  let L : Bil ≃L[ℝ] Bil := (LinearEquiv.ofInjectiveEndo A.toLinearMap hA).toContinuousLinearEquiv
  exact ⟨ContinuousLinearEquiv.toUnit L, by ext v; rfl⟩

lemma injective_of_isUnit {A : Bil →L[ℝ] Bil} (hA : IsUnit A) : Function.Injective A := by
  obtain ⟨u, rfl⟩ := hA
  intro v w h
  have h1 := congrArg (fun z => (↑u⁻¹ : Bil →L[ℝ] Bil) z) h
  have h2 : ∀ z, (↑u⁻¹ : Bil →L[ℝ] Bil) ((u : Bil →L[ℝ] Bil) z) = z := fun z => by
    rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
  simpa only [h2] using h1

lemma apply_inverse {A : Bil →L[ℝ] Bil} (hA : IsUnit A) (H : Bil) : A (Ring.inverse A H) = H := by
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hA, one_apply_eq_self]

/-- The operator is invertible at a point exactly when it is invertible in a chart. -/
lemma isUnit_opR_iff (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {θ : ι → ℝ × E 2}
    (hθ : S.Adm θ) {x : E 2} (hx : x ∈ ψ.target) :
    IsUnit (S.opR ψ θ x) ↔ IsUnit (S.opA θ (ψ.symm x)) := by
  have hd := det2_frB_ne hψ hx
  have hinj : Function.Injective fun H => pull H (frB ψ x) := fun H K h => by
    have h1 := congrArg (fun L => pull L (invB (frB ψ x))) h
    simpa only [pull_pull, mulB_invB hd, pull_oneB] using h1
  have hsurj : ∀ K, ∃ H, pull H (frB ψ x) = K := fun K =>
    ⟨pull K (invB (frB ψ x)), by rw [pull_pull, invB_mulB hd, pull_oneB]⟩
  constructor
  · intro h
    refine isUnit_of_injective fun H K hHK => hinj (injective_of_isUnit h ?_)
    change S.opR ψ θ x (pull H _) = S.opR ψ θ x (pull K _)
    rw [opR_pull hψ hθ hx, opR_pull hψ hθ hx, hHK]
  · intro h
    refine isUnit_of_injective fun H K hHK => ?_
    obtain ⟨H, rfl⟩ := hsurj H
    obtain ⟨K, rfl⟩ := hsurj K
    rw [opR_pull hψ hθ hx, opR_pull hψ hθ hx] at hHK
    exact congrArg (fun L => pull L _) (injective_of_isUnit h (hinj hHK))

/-- The solution of `A K = H` read in a chart. -/
lemma pull_inverse (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {θ : ι → ℝ × E 2}
    (hθ : S.Adm θ) {x : E 2} (hx : x ∈ ψ.target) (h : IsUnit (S.opA θ (ψ.symm x))) (H : Bil) :
    pull (Ring.inverse (S.opA θ (ψ.symm x)) H) (frB ψ x) =
      Ring.inverse (S.opR ψ θ x) (pull H (frB ψ x)) := by
  have h' := (isUnit_opR_iff hψ hθ hx).2 h
  apply injective_of_isUnit h'
  rw [opR_pull hψ hθ hx, apply_inverse h, apply_inverse h']

end Reading

section Smooth

variable [IsManifold (𝓡 2) ∞ M] {ψ : OpenPartialHomeomorph M (E 2)}

omit [IsManifold (𝓡 2) ∞ M] in
lemma contDiffAt_symm_bump [T2Space M] (t : Tri M) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    {σ : ℝ} (hσ : |σ| < t.δ) {x : E 2} (hx : x ∈ ψ.target) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E 2 => t.bump z.1 (ψ.symm z.2)) (σ, x) := by
  have hc : ContinuousAt (fun z : ℝ × E 2 => ψ.symm z.2) (σ, x) :=
    ContinuousAt.comp (f := Prod.snd) (g := ψ.symm) (ψ.continuousAt_symm hx) continuousAt_snd
  by_cases hp : ψ.symm x ∈ t.φ.source
  · have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × E 2 => t.φ (ψ.symm z.2)) (σ, x) :=
      ContDiffAt.comp (g := t.φ ∘ ψ.symm) (σ, x) (contDiffAt_chart_change t.φ_mem hψ hx hp)
        contDiffAt_snd
    have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × E 2 =>
        expNegInvGlue ((t.R + z.1) ^ 2 - ‖t.φ (ψ.symm z.2) - t.c‖ ^ 2)) (σ, x) :=
      (expNegInvGlue.contDiff (n := ⊤)).contDiffAt.comp (σ, x)
        (((contDiffAt_const.add contDiffAt_fst).pow 2).sub
          ((h1.sub contDiffAt_const).norm_sq ℝ))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (t.φ.open_source.mem_nhds hp)] with z hz
    exact ite_eq_left hz
  · have h1 : ψ.symm x ∈ t.bigᶜ := fun h => hp (t.big_subset h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ z : ℝ × E 2 in 𝓝 (σ, x), |z.1| < t.δ :=
      (continuous_abs.comp continuous_fst).continuousAt.eventually_lt continuousAt_const hσ
    filter_upwards [hc.eventually (t.isCompact_big.isClosed.isOpen_compl.mem_nhds h1), h2]
      with z hz hz' using Tri.bump_eq_zero hz' hz

lemma contDiffAt_phaseR (t : Tri M) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ ψ.target) (hp : ψ.symm x ∈ t.φ.source) (β₀ a : E 2) :
    ContDiffAt ℝ ∞ (fun z : E 2 × E 2 => pullC (t.cov (β₀ + z.1) (ψ.symm z.2)) (frB ψ z.2))
      (a, x) := by
  have hc := contDiffAt_chart_change t.φ_mem hψ hx hp
  have h1 : ContDiffAt ℝ ∞ (fun z : E 2 × E 2 => t.φ (ψ.symm z.2)) (a, x) :=
    ContDiffAt.comp (g := t.φ ∘ ψ.symm) (a, x) hc contDiffAt_snd
  have h2 : ContDiffAt ℝ ∞ (fun z : E 2 × E 2 => jacB (t.φ ∘ ψ.symm) z.2) (a, x) :=
    ContDiffAt.comp (g := jacB (t.φ ∘ ψ.symm)) (a, x) (contDiffAt_jacB hc) contDiffAt_snd
  have h3 : ContDiffAt ℝ ∞ (fun z : E 2 × E 2 => phaseC (β₀ + z.1) t.L t.c (t.φ (ψ.symm z.2)))
      (a, x) := by
    refine contDiffAt_cov.2 fun i => ?_
    have h4 := fun f : E 2 × E 2 → E 2 => fun hf : ContDiffAt ℝ ∞ f (a, x) =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (a, x) hf
    exact (h4 _ (contDiffAt_const.add contDiffAt_fst)).add
      (contDiffAt_const.mul ((h4 _ h1).sub contDiffAt_const))
  refine (contDiffAt_pullC h3 h2).congr_of_eventuallyEq ?_
  have hc' : ContinuousAt (fun z : E 2 × E 2 => ψ.symm z.2) (a, x) :=
    ContinuousAt.comp (f := Prod.snd) (g := ψ.symm) (ψ.continuousAt_symm hx) continuousAt_snd
  filter_upwards [hc'.eventually (t.φ.open_source.mem_nhds hp),
    (continuousAt_snd (p := (a, x))).eventually (ψ.open_target.mem_nhds hx)] with z hz hz'
  exact t.cov_read _ hψ hz' hz

/-- The phases of a triple are independent at the points of the large disk, in every chart. -/
lemma indep_read (t : Tri M) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ ψ.target) (hp : ψ.symm x ∈ t.big) :
    Indep fun r => pullC (t.covs (ψ.symm x) r) (frB ψ x) := by
  intro r s hrs
  have h1 := t.mem_big.1 hp
  simp only [Tri.covs, Tri.cov, cross_pullC]
  refine mul_ne_zero (det2_frB_ne hψ hx) (mul_ne_zero (det2_dB_ne t.φ_mem h1.1) ?_)
  exact t.indep _ (closedBall_subset_closedBall (by linarith [t.δ_pos]) h1.2) r s hrs

omit [IsManifold (𝓡 2) ∞ M] in
lemma contDiffAt_rankOne {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P} {c : P → ℝ}
    {f : P → Bil →L[ℝ] ℝ} {g : P → Bil} (hc : ContDiffAt ℝ ∞ c x) (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) : ContDiffAt ℝ ∞ (fun y => c y • (f y).smulRight (g y)) x :=
  contDiffAt_clm fun _ => hc.smul ((hf.clm_apply contDiffAt_const).smul hg)

lemma contDiffAt_cfR {i : ι} (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ ψ.target) (hp : ψ.symm x ∈ (S.tri i).big) : ContDiffAt ℝ ∞ (S.cfR ψ i) x := by
  refine contDiffAt_coef (fun r => ?_) (indep_read (S.tri i) hψ hx hp) _
  have h1 := contDiffAt_phaseR (S.tri i) hψ hx ((S.tri i).big_subset hp) ((S.tri i).α r) 0
  have h2 : ContDiffAt ℝ ∞ (fun y : E 2 => ((0 : E 2), y)) x := contDiffAt_const.prodMk contDiffAt_id
  have h3 := ContDiffAt.comp x h1 h2
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp [Tri.covs]

/-- The operator of a member is a smooth function of the parameters and the point. -/
lemma contDiffAt_termR [T2Space M] (S : Sys M ι) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (i : ι) {q : ℝ × E 2} (hσ : |q.1| < (S.tri i).δ) {x : E 2} (hx : x ∈ ψ.target) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × E 2) × E 2 => S.termR ψ i z.1 z.2) (q, x) := by
  have hc : ContinuousAt (fun z : (ℝ × E 2) × E 2 => ψ.symm z.2) (q, x) :=
    ContinuousAt.comp (f := Prod.snd) (g := ψ.symm) (ψ.continuousAt_symm hx) continuousAt_snd
  by_cases hp : ψ.symm x ∈ (S.tri i).big
  · have hs := (S.tri i).big_subset hp
    have h1 : ContDiffAt ℝ ∞ (fun z : (ℝ × E 2) × E 2 => S.w i (ψ.symm z.2)) (q, x) :=
      ContDiffAt.comp (g := fun y => S.w i (ψ.symm y)) (q, x)
        ((contDiffOn_read_real (S.w_smooth i) hψ).contDiffAt (ψ.open_target.mem_nhds hx))
        contDiffAt_snd
    have h2 : ContDiffAt ℝ ∞ (fun z : (ℝ × E 2) × E 2 => (S.tri i).bump z.1.1 (ψ.symm z.2)) (q, x) :=
      ContDiffAt.comp (g := fun z : ℝ × E 2 => (S.tri i).bump z.1 (ψ.symm z.2)) (q, x)
        (contDiffAt_symm_bump (S.tri i) hψ hσ hx)
        ((contDiffAt_fst.comp (q, x) contDiffAt_fst).prodMk contDiffAt_snd)
    have h3' := contDiffAt_phaseR (S.tri i) hψ hx hs ((S.tri i).α (S.dir i)) q.2
    have h3'' : ContDiffAt ℝ ∞ (fun z : (ℝ × E 2) × E 2 => (z.1.2, z.2)) (q, x) :=
      (contDiffAt_snd.comp (q, x) contDiffAt_fst).prodMk contDiffAt_snd
    have h3 := ContDiffAt.comp (q, x) h3' h3''
    have h4 : ContDiffAt ℝ ∞ (fun z : (ℝ × E 2) × E 2 => S.cfR ψ i z.2) (q, x) :=
      ContDiffAt.comp (g := S.cfR ψ i) (q, x) (contDiffAt_cfR hψ hx hp) contDiffAt_snd
    exact contDiffAt_rankOne ((h1.add (contDiffAt_fst.comp (q, x) contDiffAt_fst)).mul (h2.pow 2))
      h4 (contDiffAt_sqF h3)
  · refine (contDiffAt_const (c := (0 : Bil →L[ℝ] Bil))).congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ z : (ℝ × E 2) × E 2 in 𝓝 (q, x), |z.1.1| < (S.tri i).δ :=
      (continuous_abs.comp (continuous_fst.comp continuous_fst)).continuousAt.eventually_lt
        continuousAt_const hσ
    filter_upwards [hc.eventually ((S.tri i).isCompact_big.isClosed.isOpen_compl.mem_nhds hp), h2]
      with z hz hz' using termR_eq_zero hz' hz

lemma contDiffAt_termR_right [T2Space M] (S : Sys M ι)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (i : ι) {q : ℝ × E 2} (hσ : |q.1| < (S.tri i).δ)
    {x : E 2} (hx : x ∈ ψ.target) : ContDiffAt ℝ ∞ (S.termR ψ i q) x :=
  ContDiffAt.comp (g := fun z : (ℝ × E 2) × E 2 => S.termR ψ i z.1 z.2) x
    (contDiffAt_termR S hψ i hσ hx) (contDiffAt_const.prodMk contDiffAt_id)

/-- For fixed parameters the operator is smooth in every chart. -/
lemma contDiffAt_opR [T2Space M] (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {θ : ι → ℝ × E 2}
    (hθ : S.Adm θ) {x : E 2} (hx : x ∈ ψ.target) : ContDiffAt ℝ ∞ (S.opR ψ θ) x := by
  obtain ⟨J, hJ⟩ := S.exists_finset_near (ψ.symm x)
  have h1 : ContDiffAt ℝ ∞ (fun y => asymL + ∑ i ∈ J, S.termR ψ i (θ i) y) x :=
    contDiffAt_const.add (ContDiffAt.sum fun i _ => contDiffAt_termR_right S hψ i (hθ i).1 hx)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(ψ.continuousAt_symm hx).eventually hJ] with y hy using opR_eq_sum hθ hy

end Smooth

end Sys

end SurfaceEmbedding.Decomposition
