-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All
public import SurfaceEmbedding.Proofs.ShortSmoothing.MetricForm

@[expose] public section

/-!
# Exhausting functions on surfaces

Every surface has a smooth function that tends to infinity. On a complete connected surface it can be
chosen with a small derivative, by smoothing the distance to a point.
-/

namespace SurfaceEmbedding.ShortStart

open Set Topology Manifold Filter Bundle
open scoped Manifold ContDiff ENNReal

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

/-- A smooth function that is at least 2 and tends to infinity. -/
theorem exists_smooth_exhaustion [T2Space M] [SecondCountableTopology M] :
    ∃ h₀ : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h₀ ∧ (∀ p, 2 ≤ h₀ p) ∧
      Tendsto h₀ (cocompact M) atTop := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E 2) M
  let K := CompactExhaustion.choice M
  have hloc : ∀ x : M, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ Ici ((K.find y : ℝ) + 2) := fun x => by
    obtain ⟨n, hn⟩ := K.exists_mem_nhds x
    refine ⟨(n : ℝ) + 2, ?_⟩
    filter_upwards [hn] with y hy
    have h1 : (K.find y : ℝ) ≤ n := Nat.cast_le.mpr (K.mem_iff_find_le.mp hy)
    exact add_le_add_left h1 2
  obtain ⟨h, hh⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞))
    (𝓡 2) (t := fun x : M => Ici ((K.find x : ℝ) + 2)) (fun x => convex_Ici _) hloc
  have hh' : ∀ p, (K.find p : ℝ) + 2 ≤ h p := hh
  refine ⟨h, h.contMDiff, fun p => ?_, tendsto_atTop.mpr fun R => ?_⟩
  · linarith [hh' p, Nat.cast_nonneg (α := ℝ) (K.find p)]
  · filter_upwards [(K.isCompact ⌈R⌉₊).compl_mem_cocompact] with p hp
    have h1 : ⌈R⌉₊ < K.find p := not_le.mp fun h => hp (K.mem_iff_find_le.mpr h)
    have h2 : (⌈R⌉₊ : ℝ) < K.find p := Nat.cast_lt.mpr h1
    linarith [hh' p, Nat.le_ceil R]

/-- Near a smooth function that tends to infinity there is a Morse function with distinct critical
values that tends to infinity. -/
theorem exists_morse [T2Space M] [SecondCountableTopology M] (hM : MorseDensity.{u}) (g : Met M)
    {h₀ : M → ℝ} (h : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h₀) (h2 : ∀ p, 2 ≤ h₀ p)
    (ht : Tendsto h₀ (cocompact M) atTop) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ h : M → ℝ, IsMorse h ∧ DistinctCriticalValues h ∧ (∀ p, 1 ≤ h p) ∧
      Tendsto h (cocompact M) atTop ∧
      ∀ (p : M) (v : TangentSpace (𝓡 2) p), |dfun h p v - dfun h₀ p v| ≤ ε * √(g.inner p v v) := by
  obtain ⟨k, hk, hd, hc, hb⟩ := hM M g h₀ (fun _ => ε) h continuous_const fun _ => hε
  have h3 : ∀ p, h₀ p - 1 ≤ k p := fun p => by linarith [(abs_lt.mp (hc p)).1]
  refine ⟨k, hk, hd, fun p => by linarith [h3 p, h2 p], ?_, hb⟩
  exact tendsto_atTop_mono h3 (tendsto_atTop_add_const_right _ (-1) ht)

section Distance

variable (g : Met M)

theorem rdist_self (p : M) : rdist g p p = 0 := by
  let _ : RiemannianBundle (fun p : M => TangentSpace (𝓡 2) p) := ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_self

theorem rdist_comm (p q : M) : rdist g p q = rdist g q p := by
  let _ : RiemannianBundle (fun p : M => TangentSpace (𝓡 2) p) := ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_comm

theorem rdist_triangle (p q r : M) : rdist g p r ≤ rdist g p q + rdist g q r := by
  let _ : RiemannianBundle (fun p : M => TangentSpace (𝓡 2) p) := ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_triangle

/-- Points close to a given point have finite distance from it. -/
theorem eventually_rdist_lt_top (p : M) : ∀ᶠ q in 𝓝 p, rdist g p q < ⊤ := by
  have hφ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  set φ := chartAt (E 2) p
  have hp : p ∈ φ.source := mem_chart_source (E 2) p
  obtain ⟨R, hR, hsub, hcmp⟩ := ShortSmoothing.exists_compare g hφ (φ.map_source hp) one_lt_two
  filter_upwards [φ.open_source.mem_nhds hp,
    (φ.continuousAt hp).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hR)] with q hq hq'
  have h1 := ShortSmoothing.rdist_le g hφ hsub (Metric.mem_closedBall_self hR.le) hq'
    fun z hz => (hcmp z hz (φ q - φ p)).1
  rw [φ.left_inv hp, φ.left_inv hq] at h1
  exact h1.trans_lt ENNReal.ofReal_lt_top

/-- On a connected surface all distances are finite. -/
theorem rdist_lt_top [ConnectedSpace M] (o p : M) : rdist g o p < ⊤ := by
  have h1 : IsOpen {q | rdist g o q < ⊤} := isOpen_iff_mem_nhds.mpr fun q hq => by
    filter_upwards [eventually_rdist_lt_top g q] with r hr
    exact (rdist_triangle g o q r).trans_lt (ENNReal.add_lt_top.mpr ⟨hq, hr⟩)
  have h2 : IsOpen {q | rdist g o q < ⊤}ᶜ := isOpen_iff_mem_nhds.mpr fun q hq => by
    filter_upwards [eventually_rdist_lt_top g q] with r hr hr'
    rw [rdist_comm] at hr
    exact hq ((rdist_triangle g o r q).trans_lt (ENNReal.add_lt_top.mpr ⟨hr', hr⟩))
  have h3 : {q | rdist g o q < ⊤} = univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.mp h2, h1⟩ ⟨o, by simp [rdist_self]⟩
  exact (h3 ▸ mem_univ p : p ∈ {q | rdist g o q < ⊤})

/-- The distance to a point is a Lipschitz function. -/
theorem edist_toReal_rdist_le [ConnectedSpace M] (o p q : M) {c : ℝ} (hc : 0 ≤ c) :
    edist (3 + c * (rdist g o p).toReal) (3 + c * (rdist g o q).toReal) ≤
      ENNReal.ofReal c * rdist g p q := by
  have h1 : ∀ p q, (rdist g o p).toReal ≤ (rdist g o q).toReal + (rdist g p q).toReal := by
    intro p q
    rw [← ENNReal.toReal_add (rdist_lt_top g o q).ne (rdist_lt_top g p q).ne]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨(rdist_lt_top g o q).ne, (rdist_lt_top g p q).ne⟩) ?_
    rw [rdist_comm g p q]
    exact rdist_triangle g o q p
  have h2 := h1 p q
  have h3 := h1 q p
  rw [rdist_comm g q p] at h3
  rw [← ENNReal.ofReal_toReal (rdist_lt_top g p q).ne, ← ENNReal.ofReal_mul hc, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : 3 + c * (rdist g o p).toReal - (3 + c * (rdist g o q).toReal) =
      c * ((rdist g o p).toReal - (rdist g o q).toReal) := by ring
  rw [Real.dist_eq, h4, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hc

/-- The derivative of a smooth function in a chart. -/
theorem dfun_eq_fderiv {h : M → ℝ} (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    {φ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M}
    (hp : p ∈ φ.source) (v : TangentSpace (𝓡 2) p) :
    dfun h p v = fderiv ℝ (fun x => h (φ.symm x)) (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p v) := by
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun x => h (φ.symm x)) (φ p) :=
    (((contDiffOn_read_real hh hφ).contDiffAt (φ.open_target.mem_nhds
      (φ.map_source hp))).differentiableAt (by simp)).mdifferentiableAt
  have h2 := mfderiv_comp p h1 ((mdifferentiable_of_mem hφ).mdifferentiableAt hp)
  have h3 : h =ᶠ[𝓝 p] (fun x => h (φ.symm x)) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hp] with q hq
    simp [φ.left_inv hq]
  have h4 := congrArg (fun L => L v) (h3.mfderiv_eq.trans h2)
  rw [mfderiv_eq_fderiv] at h4
  exact h4

/-- The derivative of a smooth Lipschitz function is bounded by any larger constant. -/
theorem abs_dfun_le {h : M → ℝ} (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) {L κ : ℝ} (hL : 0 ≤ L)
    (hκ : 1 < κ) (hlip : ∀ p q, edist (h p) (h q) ≤ ENNReal.ofReal L * rdist g p q) (p : M)
    (v : TangentSpace (𝓡 2) p) : |dfun h p v| ≤ L * κ * √(g.inner p v v) := by
  have hφ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  set φ := chartAt (E 2) p
  have hp : p ∈ φ.source := mem_chart_source (E 2) p
  have hκ0 : 0 ≤ κ := by linarith
  obtain ⟨R, hR, hsub, hcmp⟩ := ShortSmoothing.exists_compare g hφ (φ.map_source hp) hκ
  rw [dfun_eq_fderiv hh hφ hp v, ← ShortSmoothing.len_mfderiv g hφ hp v]
  set w : E 2 := mfderiv (𝓡 2) (𝓡 2) φ p v
  set r := ShortSmoothing.len g φ (φ p) w with hr
  have hr0 : 0 ≤ r := ShortSmoothing.len_nonneg g φ _ _
  have h1 : HasFDerivAt (fun x => h (φ.symm x)) (fderiv ℝ (fun x => h (φ.symm x)) (φ p)) (φ p) :=
    (((contDiffOn_read_real hh hφ).contDiffAt (φ.open_target.mem_nhds
      (φ.map_source hp))).differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.hasLineDerivAt w
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), φ p + t • w ∈ Metric.closedBall (φ p) R := by
    have h4 : Continuous fun t : ℝ => φ p + t • w := by fun_prop
    refine h4.continuousAt.preimage_mem_nhds ?_
    simpa using Metric.closedBall_mem_nhds (φ p) hR
  refine HasDerivAt.le_of_lip' h2 (by positivity) ?_
  filter_upwards [h3] with t ht
  have h5 := ShortSmoothing.rdist_le g hφ hsub (Metric.mem_closedBall_self hR.le) ht
    fun z hz => (hcmp z hz (φ p + t • w - φ p)).1
  rw [add_sub_cancel_left, ShortSmoothing.len_smul, ← hr] at h5
  have h6 := (hlip (φ.symm (φ p)) (φ.symm (φ p + t • w))).trans (mul_le_mul_right h5 _)
  rw [← ENNReal.ofReal_mul hL, edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity),
    dist_comm, Real.dist_eq] at h6
  simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs]
  calc |h (φ.symm (φ p + t • w)) - h (φ.symm (φ p))| ≤ L * (κ * (|t| * r)) := h6
    _ = L * κ * r * |t| := by ring

end Distance

/-- On a complete connected surface there is a smooth function that is at least 2, tends to infinity
and has derivative at most `7/16`. -/
theorem exists_slow_exhaustion [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (hHR : HopfRinow.{u}) (hL : LipschitzSmoothing.{u}) (g : Met M) (hg : IsComplete g) :
    ∃ h₀ : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h₀ ∧ (∀ p, 2 ≤ h₀ p) ∧
      Tendsto h₀ (cocompact M) atTop ∧
      ∀ (p : M) (v : TangentSpace (𝓡 2) p), |dfun h₀ p v| ≤ 7 / 16 * √(g.inner p v v) := by
  obtain ⟨o⟩ : Nonempty M := inferInstance
  obtain ⟨h, hh, hc, hlip⟩ := hL M g (fun p => 3 + 1 / 4 * (rdist g o p).toReal) (1 / 4) (1 / 2)
    (1 / 8) (by norm_num) (by norm_num) (by norm_num)
    fun p q => edist_toReal_rdist_le g o p q (by norm_num)
  have h1 : ∀ p, 2 + 1 / 4 * (rdist g o p).toReal ≤ h p := fun p => by
    linarith [(abs_lt.mp (hc p)).1]
  refine ⟨h, hh, fun p => ?_, tendsto_atTop.mpr fun R => ?_, fun p v => ?_⟩
  · linarith [h1 p, ENNReal.toReal_nonneg (a := rdist g o p)]
  · filter_upwards [(hHR M g hg o (4 * R)).compl_mem_cocompact] with p hp
    have h2 : ENNReal.ofReal (4 * R) < rdist g o p := not_le.mp hp
    have h3 : 4 * R ≤ (rdist g o p).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (rdist_lt_top g o p).ne).mp h2.le
    linarith [h1 p]
  · have h2 := abs_dfun_le g hh (L := 1 / 4 + 1 / 8) (κ := 7 / 6) (by norm_num) (by norm_num) hlip p v
    norm_num at h2 ⊢
    exact h2

end SurfaceEmbedding.ShortStart
