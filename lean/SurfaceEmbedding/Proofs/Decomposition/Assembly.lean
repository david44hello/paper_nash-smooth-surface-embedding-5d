-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Perturb
public import SurfaceEmbedding.Proofs.Decomposition.Position
public import SurfaceEmbedding.Paper.Decomposition

@[expose] public section

/-!
# From a system of phases to a decomposition

If the conditions `Good` hold for parameters in generic position, the disks of the system with the
cutoffs `b` and the linear forms `ℓ ∘ A⁻¹` are a decomposition in the sense of Lemma 2.4.
-/

namespace SurfaceEmbedding.Decomposition

open Set Topology Filter Metric Manifold Paper
open scoped ContDiff Manifold

section Algebra

lemma asymL_sqF (ξ : Cov) : asymL (sqF ξ) = 0 :=
  asymL_eq_zero fun i j => mul_comm (ξ i) (ξ j)

lemma asymL_asymL (H : Bil) : asymL (asymL H) = asymL H := by
  ext i j
  simp only [asymL_apply]
  ring

lemma bil_eq_sum (H : Bil) : H = ∑ i, ∑ j, H i j • (Pi.single i (Pi.single j 1) : Bil) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

lemma tb_add (S T : Ten M) (p : M) : tb (S + T) p = tb S p + tb T p := rfl

lemma tb_sum {ι : Type*} (s : Finset ι) (T : ι → Ten M) (p : M) :
    tb (∑ i ∈ s, T i) p = ∑ i ∈ s, tb (T i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tb_add, ih]

namespace Sys

variable {ι : Type*} (S : Sys M ι)

/-- The solution `K` of `A K = H` at a point. -/
noncomputable def sol (θ : ι → ℝ × E 2) (H : Ten M) (p : M) : Bil :=
  Ring.inverse (S.opA θ p) (tb H p)

/-- The cutoff of a member. -/
noncomputable def bf (i : ι) (σ : ℝ) (p : M) : ℝ := √(S.w i p + σ) * (S.tri i).bump σ p

/-- The coefficient matrix of the linear form of a member in a chart. -/
noncomputable def lm (ψ : OpenPartialHomeomorph M (E 2)) (θ : ι → ℝ × E 2) (i : ι) (z : E 2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  .of fun j k => S.cfR ψ i z (Ring.inverse (S.opR ψ θ z) (Pi.single j (Pi.single k 1)))

variable {S}

lemma bf_sq {i : ι} {σ : ℝ} (hσ : 0 < σ) (p : M) : S.bf i σ p ^ 2 = S.wt i σ p := by
  rw [bf, mul_pow, Real.sq_sqrt (add_nonneg (S.w_nonneg i p) hσ.le), wt]

lemma contMDiff_bf [IsManifold (𝓡 2) ∞ M] [T2Space M] (i : ι) {σ : ℝ} (h0 : 0 < σ)
    (h1 : σ < (S.tri i).δ) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (S.bf i σ) := by
  intro p
  have hφ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ (chartAt (E 2) p).source := mem_chart_source _ p
  have hx := (chartAt (E 2) p).map_source hp
  have hσ : |σ| < (S.tri i).δ := by rwa [abs_of_pos h0]
  have h2 : ContDiffAt ℝ ∞ (fun x => (S.tri i).bump σ ((chartAt (E 2) p).symm x))
      (chartAt (E 2) p p) :=
    ContDiffAt.comp (g := fun z : ℝ × E 2 => (S.tri i).bump z.1 ((chartAt (E 2) p).symm z.2)) _
      (contDiffAt_symm_bump (S.tri i) hφ hσ hx) (contDiffAt_const.prodMk contDiffAt_id)
  have h3 : ContDiffAt ℝ ∞ (fun x => √(S.w i ((chartAt (E 2) p).symm x) + σ))
      (chartAt (E 2) p p) := by
    refine ContDiffAt.sqrt ?_ (add_pos_of_nonneg_of_pos (S.w_nonneg i _) h0).ne'
    exact ((contDiffOn_read_real (S.w_smooth i) hφ).contDiffAt
      ((chartAt (E 2) p).open_target.mem_nhds hx)).add contDiffAt_const
  have h4 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      ((fun x => S.bf i σ ((chartAt (E 2) p).symm x)) ∘ chartAt (E 2) p) p :=
    ContMDiffAt.comp p (h3.mul h2).contMDiffAt (contMDiffAt_of_mem_maximalAtlas hφ hp)
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (E 2) p).open_source.mem_nhds hp] with q hq
  exact (congrArg (S.bf i σ) ((chartAt (E 2) p).left_inv hq)).symm

section Solved

variable [IsManifold (𝓡 2) ∞ M] {θ : ι → ℝ × E 2}

lemma solR_eq {ψ : OpenPartialHomeomorph M (E 2)} (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hθ : S.Adm θ) {x : E 2} (hx : x ∈ ψ.target) (hu : IsUnit (S.opA θ (ψ.symm x))) (H : Ten M) :
    S.solR ψ θ H x = pull (S.sol θ H (ψ.symm x)) (frB ψ x) := by
  rw [sol, pull_inverse hψ hθ hx hu, solR, rd_eq_pull]

lemma cfR_solR {ψ : OpenPartialHomeomorph M (E 2)} (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hθ : S.Adm θ) {x : E 2} (hx : x ∈ ψ.target) (hu : IsUnit (S.opA θ (ψ.symm x))) (H : Ten M)
    (i : ι) : S.cfR ψ i x (S.solR ψ θ H x) = S.cf i (ψ.symm x) (S.sol θ H (ψ.symm x)) := by
  rw [solR_eq hψ hθ hx hu, cfR_pull hψ hx]

/-- The linear form with coefficient matrix `lm`. -/
lemma ell_lm (d : CoordDisk M) (hθ : S.Adm θ) (i : ι) {p : M} (hp : p ∈ d.coord.source)
    (hu : IsUnit (S.opA θ p)) (H : Ten M) :
    ell d (S.lm d.coord θ i) H p = S.cf i p (S.sol θ H p) := by
  have hx := d.coord.map_source hp
  have hinv := d.coord.left_inv hp
  have h1 := cfR_solR d.coord_mem hθ hx (by rwa [hinv]) H i
  rw [hinv] at h1
  rw [← h1, solR, bil_eq_sum (rd H d.coord (d.coord p)), ell]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]
  rfl

/-- The operator `T` of a member. -/
lemma tb_diskOp (hθ : S.Adm θ) (i : ι) (h0 : 0 < (θ i).1) (h1 : (θ i).1 < (S.tri i).δ)
    (h2 : ‖(θ i).2‖ < (S.tri i).δ) (hu : ∀ p, IsUnit (S.opA θ p)) (H : Ten M) (p : M) :
    tb (diskOp ((S.tri i).disk (S.dir i) (θ i).1 (θ i).2 h0 h1 h2) (S.bf i (θ i).1)
      (S.lm ((S.tri i).disk (S.dir i) (θ i).1 (θ i).2 h0 h1 h2).coord θ i) H) p =
      S.term i (θ i) p (S.sol θ H p) := by
  set d := (S.tri i).disk (S.dir i) (θ i).1 (θ i).2 h0 h1 h2 with hd
  by_cases hp : p ∈ d.coord.source
  · refine (Tri.tb_sq hp _).trans ?_
    rw [ell_lm d hθ i hp (hu p) H, bf_sq h0, term_apply, mul_smul]
    rfl
  · have h3 : (S.tri i).bump (θ i).1 p = 0 := by
      by_contra hne
      have h4 := (Tri.bump_pos_iff h0 h1).1 (lt_of_le_of_ne (Tri.bump_nonneg _ _) (Ne.symm hne))
      exact hp (d.image_subset (image_mono ball_subset_closedBall h4))
    have h4 : S.wt i (θ i).1 p = 0 := by
      rw [wt, h3]
      simp
    rw [term_apply, h4, zero_smul]
    ext a b
    have h5 : ∀ c : M → ℝ, c p = 0 → tb (d.sq c) p a b = 0 := fun c hc =>
      (congrArg (· * _) hc).trans (zero_mul _)
    refine h5 _ ?_
    rw [bf_sq h0, h4, zero_mul]

/-- The tensor `γ` with a partial sum, read in a chart. -/
lemma rd_partial {ψ : OpenPartialHomeomorph M (E 2)} (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hθ : S.Adm θ) (hu : ∀ p, IsUnit (S.opA θ p)) {γ H : Ten M} {T : ι → Ten M}
    (hT : ∀ i p, tb (T i) p = S.term i (θ i) p (S.sol θ H p)) (s : Finset ι) {x : E 2}
    (hx : x ∈ ψ.target) : rd (γ + ∑ j ∈ s, T j) ψ x = S.partR ψ θ s γ H x := by
  rw [rd_eq_pull, tb_add, tb_sum, partR, rd_eq_pull γ, solR_eq hψ hθ hx (hu _), ← pullL_apply,
    map_add, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [hT, termR_pull hψ hx]
  rfl

lemma contDiffAt_partR [T2Space M] {ψ : OpenPartialHomeomorph M (E 2)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hθ : S.Adm θ) {x : E 2} (hx : x ∈ ψ.target)
    (hu : IsUnit (S.opR ψ θ x)) {γ H : Ten M} (hγ : IsSmoothSym γ) (hH : IsSmoothSym H)
    (s : Finset ι) : ContDiffAt ℝ ∞ (S.partR ψ θ s γ H) x := by
  obtain ⟨u, hu⟩ := hu
  have h1 : ContDiffAt ℝ ∞ Ring.inverse (S.opR ψ θ x) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have h2 : ContDiffAt ℝ ∞ (S.solR ψ θ H) x :=
    (ContDiffAt.comp x h1 (contDiffAt_opR hψ hθ hx)).clm_apply (contDiffAt_rd hH hψ hx)
  exact (contDiffAt_rd hγ hψ hx).add (ContDiffAt.sum fun j _ =>
    (contDiffAt_termR_right S hψ j (hθ j).1 hx).clm_apply h2)

lemma contDiffAt_lm [T2Space M] {ψ : OpenPartialHomeomorph M (E 2)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hθ : S.Adm θ) {x : E 2} (hx : x ∈ ψ.target)
    (hu : IsUnit (S.opR ψ θ x)) {i : ι} (hi : ψ.symm x ∈ (S.tri i).big) (j k : Fin 2) :
    ContDiffAt ℝ ∞ (fun z => S.lm ψ θ i z j k) x := by
  obtain ⟨u, hu⟩ := hu
  have h1 : ContDiffAt ℝ ∞ Ring.inverse (S.opR ψ θ x) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  exact (contDiffAt_cfR hψ hx hi).clm_apply
    ((ContDiffAt.comp x h1 (contDiffAt_opR hψ hθ hx)).clm_apply contDiffAt_const)

omit [IsManifold (𝓡 2) ∞ M] in
/-- The identity `∑ T = Id` on symmetric tensors at a point. -/
lemma sum_term_sol (hθ : S.Adm θ) {H : Ten M} (hH : ∀ p v w, H p v w = H p w v) {p : M}
    (hu : IsUnit (S.opA θ p)) {J : Finset ι} (hJ : ∀ i ∉ J, p ∉ (S.tri i).big) :
    ∑ i ∈ J, S.term i (θ i) p (S.sol θ H p) = tb H p := by
  have h1 : S.opA θ p (S.sol θ H p) = tb H p := apply_inverse hu _
  have h2 : asymL (S.sol θ H p) + ∑ i ∈ J, S.term i (θ i) p (S.sol θ H p) = tb H p := by
    rw [← h1, opA_eq_sum hθ hJ, add_apply, sum_apply]
  have h3 : asymL (S.sol θ H p) = 0 := by
    have h4 := congrArg asymL h2
    rw [map_add, map_sum, asymL_asymL, asymL_eq_zero (H := tb H p) fun i j => hH p _ _] at h4
    rwa [Finset.sum_eq_zero, add_zero] at h4
    intro i _
    rw [term_apply, map_smul, map_smul, asymL_sqF, smul_zero, smul_zero]
  rwa [h3, zero_add] at h2

end Solved

/-- A system whose conditions hold for parameters in generic position is a decomposition. -/
theorem isDecomposition {ι : Type} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [IsManifold (𝓡 2) ∞ M] [T2Space M] (S : Sys M ι) {γ h h' : Ten M} (hγ : IsSmoothSym γ)
    (hh' : IsSmoothSym h') {θ : ι → ℝ × E 2} (h0 : ∀ i, 0 < (θ i).1)
    (h1 : ∀ i, (θ i).1 < (S.tri i).δ) (h2 : ∀ i, ‖(θ i).2‖ < (S.tri i).δ)
    (hcover : ∀ p, ∃ i, p ∈ (S.tri i).big)
    (hgood : ∀ i, ∀ x ∈ closedBall (S.tri i).c ((S.tri i).R + (S.tri i).δ),
      S.Good (fun i => Finset.Iio i) γ h h' θ i x)
    (hpos : Position fun i => (S.tri i).disk (S.dir i) (θ i).1 (θ i).2 (h0 i) (h1 i) (h2 i)) :
    IsDecomposition γ h h'
      (fun i => (S.tri i).disk (S.dir i) (θ i).1 (θ i).2 (h0 i) (h1 i) (h2 i))
      (fun i => S.bf i (θ i).1)
      (fun i => S.lm ((S.tri i).disk (S.dir i) (θ i).1 (θ i).2 (h0 i) (h1 i) (h2 i)).coord θ i) := by
  have hθ : S.Adm θ := fun i => ⟨by rw [abs_of_pos (h0 i)]; exact h1 i, h2 i⟩
  have hu : ∀ p, IsUnit (S.opA θ p) := by
    intro p
    obtain ⟨i, x, hx, rfl⟩ := hcover p
    exact (isUnit_opR_iff (S.tri i).φ_mem hθ ((S.tri i).closedBall_subset_target hx)).1
      (hgood i x hx).unit
  set d := fun i => (S.tri i).disk (S.dir i) (θ i).1 (θ i).2 (h0 i) (h1 i) (h2 i) with hd
  have hbig : ∀ i, (d i).closedDisk ⊆ (S.tri i).big := fun i => Tri.closedDisk_subset_big
  have hT : ∀ (H : Ten M) i p, tb (diskOp (d i) (S.bf i (θ i).1) (S.lm (d i).coord θ i) H) p =
      S.term i (θ i) p (S.sol θ H p) := fun H i p =>
    tb_diskOp hθ i (h0 i) (h1 i) (h2 i) hu H p
  refine ⟨hpos, fun i => contMDiff_bf i (h0 i) (h1 i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i p hp
    exact mul_pos (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (S.w_nonneg i p) (h0 i)))
      ((Tri.bump_pos_iff (h0 i) (h1 i)).2 hp)
  · intro i p hp
    have h3 : (S.tri i).bump (θ i).1 p = 0 := by
      by_contra hne
      exact hp ((Tri.bump_pos_iff (h0 i) (h1 i)).1
        (lt_of_le_of_ne (Tri.bump_nonneg _ _) (Ne.symm hne)))
    exact (congrArg _ h3).trans (mul_zero _)
  · intro i
    set U : Set M := (S.tri i).φ.source ∩
      (S.tri i).φ ⁻¹' ball (S.tri i).c ((S.tri i).R + (S.tri i).δ) with hU
    have hUo : IsOpen U := (S.tri i).φ.isOpen_inter_preimage isOpen_ball
    refine ⟨(d i).coord.target ∩ (d i).coord.symm ⁻¹' U,
      (d i).coord.symm.isOpen_inter_preimage hUo, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hps := (d i).image_subset hp
      refine ⟨(d i).coord.map_source hps, ?_⟩
      rw [mem_preimage, (d i).coord.left_inv hps]
      obtain ⟨x, hx, rfl⟩ := hp
      have hx' : x ∈ closedBall (S.tri i).c ((S.tri i).R + (θ i).1) := hx
      have hxt : x ∈ (S.tri i).φ.target := (S.tri i).closedBall_subset_target
        (closedBall_subset_closedBall (add_le_add_right (h1 i).le _) hx')
      refine ⟨(S.tri i).φ.map_target hxt, ?_⟩
      change (S.tri i).φ ((S.tri i).φ.symm x) ∈ ball (S.tri i).c ((S.tri i).R + (S.tri i).δ)
      rw [(S.tri i).φ.right_inv hxt]
      exact closedBall_subset_ball (add_lt_add_right (h1 i) _) hx'
    · rintro j k z ⟨hz, hz'⟩
      refine ContDiffAt.contDiffWithinAt ?_
      refine contDiffAt_lm (d i).coord_mem hθ hz
        ((isUnit_opR_iff (d i).coord_mem hθ hz).2 (hu _)) ?_ j k
      exact (S.tri i).mem_big.2 ⟨hz'.1, ball_subset_closedBall hz'.2⟩
  · intro H hH p
    obtain ⟨J, hJ⟩ := S.exists_finset_near p
    have hJp := hJ.self_of_nhds
    rw [finsum_eq_sum_of_support_subset (s := J)]
    · have h3 : tb H p = tb (∑ i ∈ J, diskOp (d i) (S.bf i (θ i).1) (S.lm (d i).coord θ i) H) p := by
        rw [tb_sum, ← sum_term_sol hθ hH (hu p) hJp]
        exact Finset.sum_congr rfl fun i _ => (hT H i p).symm
      refine (tb_ext h3).trans ?_
      exact Finset.sum_apply p J _
    · intro i hi
      by_contra hne
      apply hi
      have h3 : tb (diskOp (d i) (S.bf i (θ i).1) (S.lm (d i).coord θ i) H) p = tb (0 : Ten M) p := by
        rw [hT, term_eq_zero (hθ i).1 (hJp i hne)]
        rfl
      exact tb_ext h3
  · intro i p hp
    obtain ⟨x, hx, rfl⟩ := hbig i hp
    have hxt := (S.tri i).closedBall_subset_target hx
    rw [ell_lm (d i) hθ i ((d i).image_subset hp) (hu _) h,
      ← cfR_solR (S.tri i).φ_mem hθ hxt (hu _)]
    exact (hgood i x hx).ell_pos
  · intro i p hp
    obtain ⟨x, hx, rfl⟩ := hbig i hp
    have hxt := (S.tri i).closedBall_subset_target hx
    have hg := hgood i x hx
    set T : Ten M := γ + ∑ j ∈ Finset.Iio i,
      diskOp (d j) (S.bf j (θ j).1) (S.lm (d j).coord θ j) h' with hTdef
    have h3 : ∀ y ∈ (S.tri i).φ.target, rd T (S.tri i).φ y =
        S.partR (S.tri i).φ θ (Finset.Iio i) γ h' y := fun y hy =>
      rd_partial (S.tri i).φ_mem hθ hu (hT h') _ hy
    have h4 : rd T (S.tri i).φ =ᶠ[𝓝 x] S.partR (S.tri i).φ θ (Finset.Iio i) γ h' := by
      filter_upwards [(S.tri i).φ.open_target.mem_nhds hxt] with y hy using h3 y hy
    have h5 : pdB (rd T (S.tri i).φ) x =
        pdB (S.partR (S.tri i).φ θ (Finset.Iio i) γ h') x := by
      funext k
      rw [pdB, h4.fderiv_eq]
      rfl
    have hinv := (S.tri i).φ.right_inv hxt
    refine Tri.hess_pos ((d i).image_subset hp) ?_ ?_ ?_ ?_
    · intro q v w
      have h6 : ∀ a b, tb T q a b = tb T q b a := by
        have h7 : asymL (tb T q) = 0 := by
          rw [hTdef, tb_add, tb_sum, map_add, map_sum,
            asymL_eq_zero (H := tb γ q) fun a b => hγ.1 q _ _, zero_add]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hT, term_apply, map_smul, map_smul, asymL_sqF, smul_zero, smul_zero]
        intro a b
        have h8 := congrFun (congrFun h7 a) b
        rw [asymL_apply] at h8
        have h9 : tb T q a b - tb T q b a = 0 := by
          have : (1 / 2 : ℝ) * (tb T q a b - tb T q b a) = 0 := h8
          linarith
        linarith
      refine (bilin_apply (T q) v w).trans (Eq.trans ?_ (bilin_apply (T q) w v).symm)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      exact congrArg₂ (· * ·) (mul_comm _ _) (h6 b a)
    · rw [hinv]
      exact (contDiffAt_partR (S.tri i).φ_mem hθ hxt hg.unit hγ hh' _).congr_of_eventuallyEq h4
    · rw [hinv, h4.self_of_nhds]
      exact hg.det_pos.ne'
    · rw [hinv, h4.self_of_nhds, h5]
      exact hg.hess_pos

end Sys

end SurfaceEmbedding.Decomposition
