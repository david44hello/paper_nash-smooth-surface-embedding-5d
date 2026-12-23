-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Core
public import SurfaceEmbedding.Proofs.Decomposition.Generic

@[expose] public section

/-!
# Disks with quadratic phases, and functions with support in a chart

For a disk with a quadratic phase in a chart `φ` the differential of the first coordinate and the Hessian
condition are read in `φ`. A smooth function on the plane with compact support in the target of a chart
extends by zero to the surface.
-/

namespace SurfaceEmbedding.AnnulusDisks

open Set Topology Filter Metric Manifold Decomposition Paper
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

section PhaseDisk

variable {φ : OpenPartialHomeomorph M (E 2)} {c α β : E 2} {L ρ : ℝ} {d : CoordDisk M} {p : M}

lemma carrier_eq (h : IsPhaseDisk φ c α β L ρ d) : d.carrier = φ.symm '' ball c ρ := by
  rw [CoordDisk.carrier, h.round, h.center, h.radius]

lemma closedDisk_eq (h : IsPhaseDisk φ c α β L ρ d) : d.closedDisk = φ.symm '' closedBall c ρ := by
  rw [CoordDisk.closedDisk, h.round, h.center, h.radius]

lemma closedBall_subset_target (h : IsPhaseDisk φ c α β L ρ d) : closedBall c ρ ⊆ φ.target := by
  have h1 := d.closedBall_subset
  rwa [h.round, h.center, h.radius] at h1

lemma closedDisk_subset_source (d : CoordDisk M) : d.closedDisk ⊆ d.coord.source := d.image_subset

lemma coord_eq (h : IsPhaseDisk φ c α β L ρ d) (hp : p ∈ d.coord.source) :
    d.coord p = phaseMap β (α - β) L c (φ p) := by
  rw [h.coord p hp, phaseMap, add_sub_cancel]

variable [IsManifold (𝓡 2) ∞ M]

/-- The differential of the first coordinate, read in the chart in which the disk is round. -/
lemma dxL_phase (h : IsPhaseDisk φ c α β L ρ d) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ d.coord.source) (v : E 2) :
    (d.dxL p : E 2 →L[ℝ] ℝ) v =
      phaseC α L c (φ p) 0 *
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 (mfderiv (𝓡 2) (𝓡 2) φ p v) +
        phaseC α L c (φ p) 1 *
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 (mfderiv (𝓡 2) (𝓡 2) φ p v) := by
  have h1 : (d.coord : M → E 2) =ᶠ[𝓝 p] phaseMap β (α - β) L c ∘ φ := by
    filter_upwards [d.coord.open_source.mem_nhds hp] with q hq using coord_eq h hq
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) (phaseMap β (α - β) L c) (φ p) :=
    (contDiff_phaseMap.differentiable (by simp) _).mdifferentiableAt
  have h3 := h1.mfderiv_eq.trans
    (mfderiv_comp p h2 ((mdifferentiable_of_mem hφ).mdifferentiableAt (h.source hp)))
  rw [mfderiv_eq_fderiv] at h3
  have h4 := congrArg (fun L => L v) h3
  have h5 := congrArg (fun v : E 2 => v 0) (h4.trans
    (fderiv_phaseMap (mfderiv (𝓡 2) (𝓡 2) φ p v : E 2)))
  rw [add_sub_cancel] at h5
  exact h5

lemma dxL_phase_eq_pullC (h : IsPhaseDisk φ c α β L ρ d)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ d.coord.source) :
    (fun i => (d.dxL p : E 2 →L[ℝ] ℝ) (e i)) = pullC (phaseC α L c (φ p)) (dB φ p) := by
  ext i
  rw [dxL_phase h hφ hp, pullC, Fin.sum_univ_two]
  rfl

/-- The Hessian condition on a disk in the chart in which the disk is round. -/
theorem hess_phase_pos (hd : IsPhaseDisk φ c α β L ρ d) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ d.coord.source) {T : Ten M} (hsymm : ∀ p v w, T p v w = T p w v)
    (hT : ContDiffAt ℝ ∞ (rd T φ) (φ p)) (hdet : det2 (rd T φ (φ p)) ≠ 0)
    (h : 0 < hessF (phaseC α L c (φ p)) L (rd T φ (φ p)) (pdB (rd T φ) (φ p))) : 0 < d.hess T p := by
  set χ := d.coord with hχ
  have hχm : χ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := d.coord_mem
  have hs : p ∈ φ.source := hd.source hp
  set z := χ p with hz
  have hzt : z ∈ χ.target := χ.map_source hp
  have hinv : χ.symm z = p := χ.left_inv hp
  set Ψ : E 2 → E 2 := φ ∘ χ.symm with hΨ
  have hΨz : Ψ z = φ p := congrArg φ hinv
  have hsrc : ∀ᶠ y in 𝓝 z, y ∈ χ.target ∧ χ.symm y ∈ φ.source := by
    filter_upwards [χ.open_target.mem_nhds hzt] with y hy using ⟨hy, hd.source (χ.map_target hy)⟩
  have hΨs : ContDiffAt ℝ ∞ Ψ z := contDiffAt_chart_change hφ hχm hzt (by rw [hinv]; exact hs)
  have hphase : ∀ᶠ y in 𝓝 z, phaseMap β (α - β) L c (Ψ y) = y := by
    filter_upwards [χ.open_target.mem_nhds hzt] with y hy
    exact (coord_eq hd (χ.map_target hy)).symm.trans (χ.right_inv hy)
  have hβ : β + (α - β) = α := add_sub_cancel _ _
  -- the first derivatives of the phase in the new coordinates
  have hfirst : ∀ᶠ y in 𝓝 z, ∀ i, ∑ b, phaseC α L c (Ψ y) b * jacB Ψ y b i =
      if i = 0 then 1 else 0 := by
    filter_upwards [hphase.eventually_nhds, hsrc] with y hy hy' i
    have hΨy : DifferentiableAt ℝ Ψ y :=
      (contDiffAt_chart_change hφ hχm hy'.1 hy'.2).differentiableAt (by simp)
    have e1 : fderiv ℝ (phaseMap β (α - β) L c ∘ Ψ) y = ContinuousLinearMap.id ℝ (E 2) := by
      rw [Filter.EventuallyEq.fderiv_eq (f₁ := phaseMap β (α - β) L c ∘ Ψ) (f := id) hy, fderiv_id]
    rw [fderiv_comp y (contDiff_phaseMap.differentiable (by simp) _) hΨy] at e1
    have e2 := congrArg (fun L : E 2 →L[ℝ] E 2 => (L (e i)) 0) e1
    simp only [ContinuousLinearMap.comp_apply, fderiv_phaseMap, hβ] at e2
    rw [Fin.sum_univ_two]
    simp only [jacB]
    refine Eq.trans ?_ (e2.trans ?_)
    · simp
    · fin_cases i <;> simp [e]
  have hc0 := hfirst.self_of_nhds 0
  have hc1 := hfirst.self_of_nhds 1
  have hC : ∀ b, HasFDerivAt (fun y => phaseC α L c (Ψ y) b)
      (L • (EuclideanSpace.proj (𝕜 := ℝ) b).comp (fderiv ℝ Ψ z)) z := by
    intro b
    exact ((((EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt.comp z
      (hΨs.differentiableAt (by simp)).hasFDerivAt).sub_const (c b)).const_mul L).const_add _
  have hsecond : ∑ b, phaseC α L c (Ψ z) b * jacS Ψ z 1 b 1 +
      L * (jacB Ψ z 0 1 ^ 2 + jacB Ψ z 1 1 ^ 2) = 0 := by
    have e1 : (fun y => ∑ b, phaseC α L c (Ψ y) b * jacB Ψ y b 1) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hfirst] with y hy using by simpa using hy 1
    have e2 := HasFDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      (hC b).mul (hasFDerivAt_jacB hΨs b 1).1.hasFDerivAt
    have e3 := congrArg (fun L => L (e 1)) (e2.fderiv.symm.trans (e1.fderiv_eq))
    have e4 := fun b => (hasFDerivAt_jacB hΨs b 1).2 1
    simp only [pd] at e4
    simp only [Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul, e4,
      ContinuousLinearMap.comp_apply, fderiv_fun_const, Pi.zero_apply, zero_apply] at e3
    rw [Fin.sum_univ_two]
    refine Eq.trans ?_ e3
    simp [jacB]
    ring
  have hJ : det2 (jacB Ψ z) ≠ 0 := by
    rw [← mulB_dB_frB hφ hχm hzt (by rw [hinv]; exact hs), det2_mulB, hinv]
    exact mul_ne_zero (det2_dB_ne hφ hs) (det2_frB_ne hχm hzt)
  have key := christoffel_eq_hessF (g := tenMat T χ) (G := rd T φ) hΨs (by rwa [hΨz])
    (Eventually.of_forall fun x => hsymm _ _ _) (by
      filter_upwards [hsrc] with y hy i j
      rw [tenMat_change T hφ hχm hy.1 hy.2]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, jac, Matrix.of_apply, pull, jacB, rd,
        Fin.sum_univ_two, hΨ, Function.comp_apply]
      ring) hJ (by rwa [hΨz]) (by simpa using hc0) (by simpa using hc1) hsecond
  change 0 < -christoffel (tenMat T χ) 0 1 1 z
  rw [key, hΨz]
  exact mul_pos (by positivity) h

end PhaseDisk

section Extension

variable {φ : OpenPartialHomeomorph M (E 2)} {f : E 2 → ℝ}

open Classical in
/-- A function on the plane, moved to the surface by a chart and extended by zero. -/
noncomputable def chartFn (φ : OpenPartialHomeomorph M (E 2)) (f : E 2 → ℝ) (p : M) : ℝ :=
  if p ∈ φ.source then f (φ p) else 0

omit [ChartedSpace (E 2) M] in
lemma chartFn_symm {x : E 2} (hx : x ∈ φ.target) : chartFn φ f (φ.symm x) = f x := by
  rw [chartFn, ite_eq_left (φ.map_target hx), φ.right_inv hx]

omit [ChartedSpace (E 2) M] in
lemma chartFn_off {K : Set (E 2)} (h0 : ∀ x ∉ K, f x = 0) {p : M} (hp : p ∉ φ.symm '' K) :
    chartFn φ f p = 0 := by
  rw [chartFn]
  split_ifs with h
  · exact h0 _ fun hx => hp ⟨φ p, hx, φ.left_inv h⟩
  · rfl

lemma contMDiff_chartFn [T2Space M] (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {K : Set (E 2)}
    (hK : IsCompact K) (hKs : K ⊆ φ.target) (hf : ContDiff ℝ ∞ f) (h0 : ∀ x ∉ K, f x = 0) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (chartFn φ f) := by
  intro p
  by_cases hp : p ∈ φ.source
  · have h1 : chartFn φ f =ᶠ[𝓝 p] fun q => f (φ q) := by
      filter_upwards [φ.open_source.mem_nhds hp] with q hq
      rw [chartFn, ite_eq_left hq]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
    exact hf.contMDiff.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas hφ hp)
  · have hc : IsClosed (φ.symm '' K) :=
      (hK.image_of_continuousOn (φ.continuousOn_symm.mono hKs)).isClosed
    have hp' : p ∉ φ.symm '' K := by
      rintro ⟨x, hx, rfl⟩
      exact hp (φ.map_target (hKs hx))
    refine ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_const (c := (0 : ℝ))) ?_
    filter_upwards [hc.isOpen_compl.mem_nhds hp'] with q hq using chartFn_off h0 hq

/-- A smooth function that is positive exactly on a round open disk. -/
lemma exists_bump [T2Space M] (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {c : E 2} {ρ : ℝ}
    (hρ : 0 < ρ) (hsub : closedBall c ρ ⊆ φ.target) :
    ∃ b : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ b ∧ (∀ p ∈ φ.symm '' ball c ρ, 0 < b p) ∧
      ∀ p ∉ φ.symm '' ball c ρ, b p = 0 := by
  have h0 : ∀ x ∉ ball c ρ, expNegInvGlue (ρ ^ 2 - ‖x - c‖ ^ 2) = 0 := by
    intro x hx
    rw [mem_ball, dist_eq_norm, not_lt] at hx
    refine expNegInvGlue.zero_of_nonpos ?_
    nlinarith
  refine ⟨chartFn φ fun x => expNegInvGlue (ρ ^ 2 - ‖x - c‖ ^ 2),
    contMDiff_chartFn hφ (isCompact_closedBall c ρ) hsub ?_ fun x hx =>
      h0 x fun h => hx (ball_subset_closedBall h), ?_, fun p hp => chartFn_off h0 hp⟩
  · exact (expNegInvGlue.contDiff (n := ⊤)).comp
      (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  · rintro _ ⟨x, hx, rfl⟩
    rw [chartFn_symm (hsub (ball_subset_closedBall hx))]
    rw [mem_ball, dist_eq_norm] at hx
    refine expNegInvGlue.pos_of_pos ?_
    nlinarith [norm_nonneg (x - c)]

/-- The function `ψ`: zero on a ball, one off a larger ball, and positive as soon as it leaves the
smaller ball. -/
lemma exists_radial [T2Space M] (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {s : ℝ} (hs : 0 < s)
    (hsub : closedBall 0 (4 * s) ⊆ φ.target) :
    ∃ ψ : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ q, 0 ≤ ψ q) ∧
      (∀ q ∈ φ.symm '' closedBall 0 s, ψ q = 0) ∧ (∀ q ∉ φ.symm '' ball 0 (4 * s), ψ q = 1) ∧
      closure {q | ψ q ≠ 0} ⊆ {q | ψ q ≠ 0} ∪ φ.symm '' {x | 2 * s < ‖x‖ ∧ ‖x‖ < 3 * s} := by
  set χ : E 2 → ℝ := fun x => Real.smoothTransition ((‖x‖ ^ 2 - 25 / 4 * s ^ 2) / s ^ 2) with hχ
  have hs2 : 0 < s ^ 2 := by positivity
  have h1 : ∀ x ∉ closedBall (0 : E 2) (3 * s), 1 - χ x = 0 := by
    intro x hx
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [sub_eq_zero]
    refine (Real.smoothTransition.one_of_one_le ?_).symm
    rw [le_div_iff₀ hs2]
    nlinarith
  have h0 : ∀ x : E 2, ‖x‖ ≤ 5 / 2 * s → χ x = 0 := by
    intro x hx
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hs2.le)
    nlinarith [norm_nonneg x]
  have hpos : ∀ x : E 2, χ x = 0 → ‖x‖ ≤ 5 / 2 * s := by
    intro x hx
    by_contra h
    rw [not_le] at h
    refine (Real.smoothTransition.pos_of_pos (div_pos ?_ hs2)).ne' hx
    nlinarith
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (((contDiff_id.norm_sq ℝ).sub contDiff_const).div_const _)
  have h34 : closedBall (0 : E 2) (3 * s) ⊆ closedBall 0 (4 * s) :=
    closedBall_subset_closedBall (by linarith)
  have hin : ∀ x ∈ closedBall (0 : E 2) (4 * s),
      1 - chartFn φ (fun x => 1 - χ x) (φ.symm x) = χ x := fun x hx => by
    rw [chartFn_symm (hsub hx), sub_sub_cancel]
  have hout : ∀ q ∉ φ.symm '' closedBall 0 (3 * s), 1 - chartFn φ (fun x => 1 - χ x) q = 1 :=
    fun q hq => by rw [chartFn_off h1 hq, sub_zero]
  have hballs : ball (0 : E 2) (5 / 2 * s) ⊆ closedBall 0 (4 * s) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  refine ⟨fun q => 1 - chartFn φ (fun x => 1 - χ x) q, contMDiff_const.sub
    (contMDiff_chartFn hφ (isCompact_closedBall 0 (3 * s)) (h34.trans hsub)
      (contDiff_const.sub hχs) h1), ?_, ?_, ?_, ?_⟩
  · intro q
    by_cases hq : q ∈ φ.symm '' closedBall 0 (3 * s)
    · obtain ⟨x, hx, rfl⟩ := hq
      change 0 ≤ 1 - chartFn φ (fun x => 1 - χ x) (φ.symm x)
      rw [hin x (h34 hx)]
      exact Real.smoothTransition.nonneg _
    · change 0 ≤ 1 - chartFn φ (fun x => 1 - χ x) q
      rw [hout q hq]
      exact zero_le_one
  · rintro _ ⟨x, hx, rfl⟩
    refine (hin x (closedBall_subset_closedBall (by linarith) hx)).trans (h0 x ?_)
    rw [mem_closedBall_zero_iff] at hx
    linarith
  · intro q hq
    refine hout q fun h => hq (image_mono (fun x hx => ?_) h)
    rw [mem_closedBall_zero_iff] at hx
    rw [mem_ball_zero_iff]
    linarith
  · intro q hq
    by_cases hq0 : 1 - chartFn φ (fun x => 1 - χ x) q = 0
    · right
      have hq3 : q ∈ φ.symm '' closedBall 0 (3 * s) := by
        by_contra h
        rw [hout q h] at hq0
        exact one_ne_zero hq0
      obtain ⟨x, hx, rfl⟩ := hq3
      rw [hin x (h34 hx)] at hq0
      have h5 := hpos x hq0
      refine ⟨x, ⟨?_, by linarith⟩, rfl⟩
      by_contra h2
      rw [not_lt] at h2
      have hopen : IsOpen (φ.symm '' ball (0 : E 2) (5 / 2 * s)) :=
        φ.symm.isOpen_image_of_subset_source isOpen_ball (hballs.trans hsub)
      obtain ⟨_, ⟨y, hy, rfl⟩, hy0⟩ := mem_closure_iff.1 hq _ hopen
        ⟨x, by rw [mem_ball_zero_iff]; linarith, rfl⟩
      refine hy0 ((hin y (hballs hy)).trans (h0 y ?_))
      rw [mem_ball_zero_iff] at hy
      exact hy.le
    · exact Or.inl hq0

end Extension

end SurfaceEmbedding.AnnulusDisks
