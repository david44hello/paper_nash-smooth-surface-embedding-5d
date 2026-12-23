-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Phase

@[expose] public section

/-!
# Triples of phases on a round disk

A triple consists of a round disk in a chart and three quadratic phases on it with pairwise independent
differentials. Its members give coordinate disks whose radius and linear part may be changed slightly.
Tensors and covectors on the surface are read in charts.
-/

namespace SurfaceEmbedding.Decomposition

open Set Topology Filter Metric Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

section Frames

/-- The matrix of the coordinate fields of a chart. -/
noncomputable def frB (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) : Bil :=
  fun a i => EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) a (coordVec φ i x)

/-- The matrix of the derivative of a chart. -/
noncomputable def dB (φ : OpenPartialHomeomorph M (E 2)) (p : M) : Bil :=
  fun a i => EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) a (mfderiv (𝓡 2) (𝓡 2) φ p (e i))

/-- The coefficients of a tensor at a point. -/
noncomputable def tb (T : Ten M) (p : M) : Bil :=
  fun i j => (T p : E 2 →L[ℝ] E 2 →L[ℝ] ℝ) (e i) (e j)

/-- A tensor read in a chart. -/
noncomputable def rd (T : Ten M) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) : Bil :=
  fun i j => tenMat T φ x i j

lemma bilin_apply (B : E 2 →L[ℝ] E 2 →L[ℝ] ℝ) (v w : E 2) :
    B v w = ∑ a, ∑ b, v a * w b * B (e a) (e b) := by
  conv_lhs => rw [eq_sum_e v, eq_sum_e w]
  simp only [Fin.sum_univ_two, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

lemma cov_apply (A : E 2 →L[ℝ] ℝ) (v : E 2) : A v = ∑ i, v i * A (e i) := by
  conv_lhs => rw [eq_sum_e v]
  simp [Fin.sum_univ_two]

lemma lin_apply (A : E 2 →L[ℝ] E 2) (v : E 2) (i : Fin 2) : A v i = ∑ a, A (e a) i * v a := by
  conv_lhs => rw [eq_sum_e v]
  simp [Fin.sum_univ_two, mul_comm]

lemma rd_eq_pull (T : Ten M) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) :
    rd T φ x = pull (tb T (φ.symm x)) (frB φ x) := by
  ext i j
  exact bilin_apply (T (φ.symm x)) (coordVec φ i x) (coordVec φ j x)

lemma tb_ext {S T : Ten M} {p : M} (h : tb S p = tb T p) : S p = T p := by
  have h1 : ∀ v w : E 2, (S p : E 2 →L[ℝ] E 2 →L[ℝ] ℝ) v w = (T p : E 2 →L[ℝ] E 2 →L[ℝ] ℝ) v w :=
    fun v w => (bilin_apply (S p) v w).trans (Eq.trans (Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => congrArg _ (congrFun (congrFun h a) b))
      (bilin_apply (T p) v w).symm)
  exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => h1 v w

lemma jacB_eq (Ψ : E 2 → E 2) (z : E 2) (a i : Fin 2) : jacB Ψ z a i = fderiv ℝ Ψ z (e i) a := rfl

variable [IsManifold (𝓡 2) ∞ M]

lemma mulB_dB_frB {φ ψ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    {x : E 2} (hx : x ∈ ψ.target) (hp : ψ.symm x ∈ φ.source) :
    mulB (dB φ (ψ.symm x)) (frB ψ x) = jacB (φ ∘ ψ.symm) x := by
  ext a i
  have h1 := mfderiv_comp x ((mdifferentiable_of_mem hφ).mdifferentiableAt hp)
    ((mdifferentiable_of_mem hψ).mdifferentiableAt_symm hx)
  have h2 := congrArg (fun L => L (e i)) h1
  rw [mfderiv_eq_fderiv] at h2
  have h3 := congrArg (fun v : E 2 => v a) h2
  refine Eq.trans ?_ h3.symm
  exact (lin_apply (mfderiv (𝓡 2) (𝓡 2) φ (ψ.symm x)) (coordVec ψ i x) a).symm

omit [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] in
lemma jacB_id (φ : OpenPartialHomeomorph M (E 2)) {x : E 2} (hx : x ∈ φ.target) :
    jacB (φ ∘ φ.symm) x = oneB := by
  have h1 : φ ∘ φ.symm =ᶠ[𝓝 x] id := by
    filter_upwards [φ.open_target.mem_nhds hx] with y hy using φ.right_inv hy
  ext a i
  rw [jacB, h1.fderiv_eq, fderiv_id]
  fin_cases a <;> fin_cases i <;> simp [oneB, e]

lemma det2_mulB (J K : Bil) : det2 (mulB J K) = det2 J * det2 K := by
  simp only [det2, mulB, Fin.sum_univ_two]
  ring

lemma det2_oneB : det2 oneB = 1 := by simp [det2, oneB]

lemma det2_frB_ne {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target) :
    det2 (frB φ x) ≠ 0 := by
  intro h0
  have h1 := congrArg det2 (mulB_dB_frB hφ hφ hx (φ.map_target hx))
  rw [jacB_id φ hx, det2_mulB, h0, mul_zero, det2_oneB] at h1
  exact zero_ne_one h1

lemma det2_dB_ne {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M} (hp : p ∈ φ.source) :
    det2 (dB φ p) ≠ 0 := by
  intro h0
  have h1 := congrArg det2 (mulB_dB_frB hφ hφ (φ.map_source hp) (by rwa [φ.left_inv hp]))
  rw [jacB_id φ (φ.map_source hp), det2_mulB, φ.left_inv hp, h0, zero_mul, det2_oneB] at h1
  exact zero_ne_one h1

omit [IsManifold (𝓡 2) ∞ M] in
lemma contDiffAt_rd {T : Ten M} (hT : IsSmoothSym T) {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target) :
    ContDiffAt ℝ ∞ (rd T φ) x :=
  contDiffAt_bil.2 fun i j => (hT.2 φ hφ i j).contDiffAt (φ.open_target.mem_nhds hx)

lemma contDiffAt_jacB {Ψ : E 2 → E 2} {x : E 2} (h : ContDiffAt ℝ ∞ Ψ x) :
    ContDiffAt ℝ ∞ (jacB Ψ) x :=
  contDiffAt_bil.2 fun a i => (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt.comp x
    ((h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

end Frames

/-- Three quadratic phases on a round disk in a chart. The numbers `R` and `δ` are the radius of the disk
and the size of the admissible changes. -/
structure Tri (M : Type*) [TopologicalSpace M] [ChartedSpace (E 2) M] where
  φ : OpenPartialHomeomorph M (E 2)
  φ_mem : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M
  c : E 2
  R : ℝ
  δ : ℝ
  L : ℝ
  α : Fin 3 → E 2
  R_pos : 0 < R
  δ_pos : 0 < δ
  L_nonneg : 0 ≤ L
  ball_subset : closedBall c (R + 2 * δ) ⊆ φ.target
  large : ∀ r, δ + L * (R + 2 * δ) < ‖α r‖
  indep : ∀ x ∈ closedBall c (R + 2 * δ), Indep fun r => phaseC (α r) L c x

namespace Tri

variable (t : Tri M)

/-- The closed disk of the largest admissible size. -/
def big : Set M := t.φ.symm '' closedBall t.c (t.R + t.δ)

lemma closedBall_subset_target : closedBall t.c (t.R + t.δ) ⊆ t.φ.target :=
  (closedBall_subset_closedBall (by linarith [t.δ_pos])).trans t.ball_subset

lemma isCompact_big : IsCompact t.big :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (t.φ.continuousOn_symm.mono t.closedBall_subset_target)

lemma big_subset : t.big ⊆ t.φ.source := by
  rintro _ ⟨x, hx, rfl⟩
  exact t.φ.map_target (t.closedBall_subset_target hx)

lemma mem_big {p : M} : p ∈ t.big ↔ p ∈ t.φ.source ∧ t.φ p ∈ closedBall t.c (t.R + t.δ) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 := t.closedBall_subset_target hx
    exact ⟨t.φ.map_target h1, by rwa [t.φ.right_inv h1]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨t.φ p, h2, t.φ.left_inv h1⟩

/-- The differential of the phase with linear part `β`, as a covector at a point. -/
noncomputable def cov (β : E 2) (p : M) : Cov := pullC (phaseC β t.L t.c (t.φ p)) (dB t.φ p)

/-- The differentials of the three phases. -/
noncomputable def covs (p : M) : Fin 3 → Cov := fun r => t.cov (t.α r) p

variable [IsManifold (𝓡 2) ∞ M]

lemma cov_read (β : E 2) {ψ : OpenPartialHomeomorph M (E 2)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ ψ.target)
    (hp : ψ.symm x ∈ t.φ.source) :
    pullC (t.cov β (ψ.symm x)) (frB ψ x) =
      pullC (phaseC β t.L t.c (t.φ (ψ.symm x))) (jacB (t.φ ∘ ψ.symm) x) := by
  rw [cov, pullC_pullC, mulB_dB_frB t.φ_mem hψ hx hp]

lemma pullC_oneB (ξ : Cov) : pullC ξ oneB = ξ := by
  ext i
  fin_cases i <;> simp [pullC, oneB]

lemma cov_read_self (β : E 2) {x : E 2} (hx : x ∈ t.φ.target) :
    pullC (t.cov β (t.φ.symm x)) (frB t.φ x) = phaseC β t.L t.c x := by
  rw [t.cov_read β t.φ_mem hx (t.φ.map_target hx), jacB_id t.φ hx, pullC_oneB, t.φ.right_inv hx]

omit [IsManifold (𝓡 2) ∞ M] in
lemma large' (r : Fin 3) {a : E 2} (ha : ‖a‖ < t.δ) :
    ‖a‖ + t.L * (t.R + 2 * t.δ) < ‖t.α r‖ := (add_lt_add_left ha _).trans (t.large r)

lemma trans_mem {φ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    {h : OpenPartialHomeomorph (E 2) (E 2)} (h1 : ContDiffOn ℝ ∞ h h.source)
    (h2 : ContDiffOn ℝ ∞ h.symm h.target) : φ.trans h ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := by
  have k1 : ContMDiffOn (𝓡 2) (𝓡 2) ∞ h h.source := contMDiffOn_iff_contDiffOn.2 h1
  have k2 : ContMDiffOn (𝓡 2) (𝓡 2) ∞ h.symm h.target := contMDiffOn_iff_contDiffOn.2 h2
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · refine k1.comp ((contMDiffOn_of_mem_maximalAtlas hφ).mono ?_) ?_
    · intro p hp
      rw [OpenPartialHomeomorph.trans_source] at hp
      exact hp.1
    · intro p hp
      rw [OpenPartialHomeomorph.trans_source] at hp
      exact hp.2
  · refine (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp (k2.mono ?_) ?_
    · intro p hp
      rw [OpenPartialHomeomorph.trans_target] at hp
      exact hp.1
    · intro p hp
      rw [OpenPartialHomeomorph.trans_target] at hp
      exact hp.2

/-- The chart whose first coordinate is the phase. -/
noncomputable def phaseChart (r : Fin 3) (a : E 2) (ha : ‖a‖ < t.δ) : OpenPartialHomeomorph M (E 2) :=
  t.φ.trans (phaseHom t.c (t.large' r ha) t.L_nonneg)

lemma phaseChart_mem (r : Fin 3) (a : E 2) (ha : ‖a‖ < t.δ) :
    t.phaseChart r a ha ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
  trans_mem t.φ_mem contDiff_phaseMap.contDiffOn fun _ hy =>
    (contDiffAt_phaseHom_symm _ _ hy).contDiffWithinAt

lemma mem_phaseChart_source {r : Fin 3} {a : E 2} {ha : ‖a‖ < t.δ} {p : M} :
    p ∈ (t.phaseChart r a ha).source ↔ p ∈ t.φ.source ∧ t.φ p ∈ ball t.c (t.R + 2 * t.δ) := by
  rw [phaseChart, OpenPartialHomeomorph.trans_source, phaseHom_source]
  rfl

/-- A coordinate disk of the triple, with changed radius and linear part. -/
noncomputable def disk (r : Fin 3) (σ : ℝ) (a : E 2) (h0 : 0 < σ) (h1 : σ < t.δ) (ha : ‖a‖ < t.δ) :
    CoordDisk M where
  round := t.φ
  coord := t.phaseChart r a ha
  round_mem := t.φ_mem
  coord_mem := t.phaseChart_mem r a ha
  center := t.c
  radius := t.R + σ
  radius_pos := add_pos t.R_pos h0
  closedBall_subset :=
    (closedBall_subset_closedBall (by linarith)).trans t.closedBall_subset_target
  image_subset := by
    rintro _ ⟨x, hx, rfl⟩
    have h2 : x ∈ t.φ.target :=
      t.closedBall_subset_target (closedBall_subset_closedBall (by linarith) hx)
    refine t.mem_phaseChart_source.2 ⟨t.φ.map_target h2, ?_⟩
    rw [t.φ.right_inv h2]
    exact closedBall_subset_ball (by linarith [t.δ_pos]) hx

variable {t} {r : Fin 3} {σ : ℝ} {a : E 2} {h0 : 0 < σ} {h1 : σ < t.δ} {ha : ‖a‖ < t.δ} {p : M}

lemma closedDisk_subset_big : (t.disk r σ a h0 h1 ha).closedDisk ⊆ t.big :=
  image_mono (closedBall_subset_closedBall (add_le_add_right h1.le _))

lemma dxL_disk (hp : p ∈ (t.phaseChart r a ha).source) (i : Fin 2) :
    ((t.disk r σ a h0 h1 ha).dxL p : E 2 →L[ℝ] ℝ) (e i) = t.cov (t.α r + a) p i := by
  have hs := t.mem_phaseChart_source.1 hp
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) (phaseMap (t.α r) a t.L t.c) (t.φ p) :=
    (contDiff_phaseMap.differentiable (by simp) _).mdifferentiableAt
  have h3 := mfderiv_comp p h2 ((mdifferentiable_of_mem t.φ_mem).mdifferentiableAt hs.1)
  have h4 := congrArg (fun L => L (e i)) h3
  rw [mfderiv_eq_fderiv] at h4
  have h5 := congrArg (fun v : E 2 => v 0) (h4.trans
    (fderiv_phaseMap (mfderiv (𝓡 2) (𝓡 2) t.φ p (e i) : E 2)))
  refine h5.trans ?_
  simp [cov, pullC, dB, Fin.sum_univ_two]

lemma dxL_apply (hp : p ∈ (t.phaseChart r a ha).source) (v : E 2) :
    ((t.disk r σ a h0 h1 ha).dxL p : E 2 →L[ℝ] ℝ) v = ∑ i, t.cov (t.α r + a) p i * v i := by
  have h2 : ((t.disk r σ a h0 h1 ha).dxL p : E 2 →L[ℝ] ℝ) v =
      ∑ i, v i * ((t.disk r σ a h0 h1 ha).dxL p : E 2 →L[ℝ] ℝ) (e i) :=
    cov_apply ((t.disk r σ a h0 h1 ha).dxL p) v
  rw [h2]
  exact Finset.sum_congr rfl fun i _ => by rw [dxL_disk hp, mul_comm]

/-- The coefficients of the tensor `c dx²` of a disk. -/
lemma tb_sq (hp : p ∈ (t.phaseChart r a ha).source) (c : M → ℝ) :
    tb ((t.disk r σ a h0 h1 ha).sq c) p = c p • sqF (t.cov (t.α r + a) p) := by
  ext i j
  have h2 : tb ((t.disk r σ a h0 h1 ha).sq c) p i j =
      c p * (((t.disk r σ a h0 h1 ha).dxL p : E 2 →L[ℝ] ℝ) (e i) *
        ((t.disk r σ a h0 h1 ha).dxL p : E 2 →L[ℝ] ℝ) (e j)) := rfl
  rw [h2, dxL_disk hp, dxL_disk hp]
  rfl

/-- The Hessian condition on a disk in the chart in which the disk is round. -/
theorem hess_pos (hp : p ∈ (t.phaseChart r a ha).source) {T : Ten M}
    (hsymm : ∀ p v w, T p v w = T p w v) (hT : ContDiffAt ℝ ∞ (rd T t.φ) (t.φ p))
    (hdet : det2 (rd T t.φ (t.φ p)) ≠ 0)
    (h : 0 < hessF (phaseC (t.α r + a) t.L t.c (t.φ p)) t.L (rd T t.φ (t.φ p))
      (pdB (rd T t.φ) (t.φ p))) : 0 < (t.disk r σ a h0 h1 ha).hess T p := by
  set χ := t.phaseChart r a ha with hχ
  have hχm : χ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := t.phaseChart_mem r a ha
  have hs := t.mem_phaseChart_source.1 hp
  set z := χ p with hz
  have hzt : z ∈ χ.target := χ.map_source hp
  have hinv : χ.symm z = p := χ.left_inv hp
  set Ψ : E 2 → E 2 := t.φ ∘ χ.symm with hΨ
  have hΨz : Ψ z = t.φ p := congrArg t.φ hinv
  have hsrc : ∀ᶠ y in 𝓝 z, y ∈ χ.target ∧ χ.symm y ∈ t.φ.source := by
    have e1 : t.φ.source ∈ 𝓝 (χ.symm z) := t.φ.open_source.mem_nhds (by rw [hinv]; exact hs.1)
    filter_upwards [χ.open_target.mem_nhds hzt, (χ.continuousAt_symm hzt).eventually e1]
      with y hy hy' using ⟨hy, hy'⟩
  have hΨs : ContDiffAt ℝ ∞ Ψ z := contDiffAt_chart_change t.φ_mem hχm hzt (by rw [hinv]; exact hs.1)
  have hphase : ∀ᶠ y in 𝓝 z, phaseMap (t.α r) a t.L t.c (Ψ y) = y := by
    filter_upwards [χ.open_target.mem_nhds hzt] with y hy using χ.right_inv hy
  -- the first derivatives of the phase in the new coordinates
  have hfirst : ∀ᶠ y in 𝓝 z, ∀ i, ∑ b, phaseC (t.α r + a) t.L t.c (Ψ y) b * jacB Ψ y b i =
      if i = 0 then 1 else 0 := by
    filter_upwards [hphase.eventually_nhds, hsrc] with y hy hy' i
    have hΨy : DifferentiableAt ℝ Ψ y :=
      (contDiffAt_chart_change t.φ_mem hχm hy'.1 hy'.2).differentiableAt (by simp)
    have e1 : fderiv ℝ (phaseMap (t.α r) a t.L t.c ∘ Ψ) y = ContinuousLinearMap.id ℝ (E 2) := by
      rw [Filter.EventuallyEq.fderiv_eq (f₁ := phaseMap (t.α r) a t.L t.c ∘ Ψ) (f := id) hy, fderiv_id]
    rw [fderiv_comp y (contDiff_phaseMap.differentiable (by simp) _) hΨy] at e1
    have e2 := congrArg (fun L : E 2 →L[ℝ] E 2 => (L (e i)) 0) e1
    simp only [ContinuousLinearMap.comp_apply, fderiv_phaseMap] at e2
    rw [Fin.sum_univ_two]
    simp only [jacB]
    refine Eq.trans ?_ (e2.trans ?_)
    · simp
    · fin_cases i <;> simp [e]
  have hc0 := hfirst.self_of_nhds 0
  have hc1 := hfirst.self_of_nhds 1
  have hC : ∀ b, HasFDerivAt (fun y => phaseC (t.α r + a) t.L t.c (Ψ y) b)
      (t.L • (EuclideanSpace.proj (𝕜 := ℝ) b).comp (fderiv ℝ Ψ z)) z := by
    intro b
    exact ((((EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt.comp z
      (hΨs.differentiableAt (by simp)).hasFDerivAt).sub_const (t.c b)).const_mul t.L).const_add _
  have hsecond : ∑ b, phaseC (t.α r + a) t.L t.c (Ψ z) b * jacS Ψ z 1 b 1 +
      t.L * (jacB Ψ z 0 1 ^ 2 + jacB Ψ z 1 1 ^ 2) = 0 := by
    have e1 : (fun y => ∑ b, phaseC (t.α r + a) t.L t.c (Ψ y) b * jacB Ψ y b 1) =ᶠ[𝓝 z]
        fun _ => (0 : ℝ) := by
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
    rw [← mulB_dB_frB t.φ_mem hχm hzt (by rw [hinv]; exact hs.1), det2_mulB, hinv]
    exact mul_ne_zero (det2_dB_ne t.φ_mem hs.1) (det2_frB_ne hχm hzt)
  have key := christoffel_eq_hessF (g := tenMat T χ) (G := rd T t.φ) hΨs (by rwa [hΨz])
    (Eventually.of_forall fun x => hsymm _ _ _) (by
      filter_upwards [hsrc] with y hy i j
      rw [tenMat_change T t.φ_mem hχm hy.1 hy.2]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, jac, Matrix.of_apply, pull, jacB, rd,
        Fin.sum_univ_two, hΨ, Function.comp_apply]
      ring) hJ (by rwa [hΨz]) (by simpa using hc0) (by simpa using hc1) hsecond
  change 0 < -christoffel (tenMat T χ) 0 1 1 z
  rw [key, hΨz]
  exact mul_pos (by positivity) h

end Tri

end SurfaceEmbedding.Decomposition
