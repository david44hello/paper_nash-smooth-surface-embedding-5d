-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Core
public import SurfaceEmbedding.Proofs.CoreAssembly.Combine
public import SurfaceEmbedding.Proofs.ClosedAssembly.Tolerance
public import SurfaceEmbedding.Proofs.LocalCore.Glue

@[expose] public section

/-!
# The prescribed deficit

The fixed disks in the annulus give the tensor `T = ∑ b_i² dx_i² + ψ g`. The family of metrics is
`g - δ T`. It does not change near the centre, and it is `(1 - δ) g` off the annulus. For small `δ` the
Hessian conditions of the fixed list hold.
-/

namespace SurfaceEmbedding.LocalCore

open Set Topology Manifold Filter Paper ClosedAssembly CoreAssembly
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

/-- The fixed disks in the annulus `r₀ < |x| < r₁`, with their properties. -/
structure Ring (g : Met M) (φ : OpenPartialHomeomorph M (E 2)) (a θ r₀ r₁ : ℝ) {N : ℕ}
    (d : Fin N → CoordDisk M) (b : Fin N → M → ℝ) (ψ : M → ℝ) (U : Set M) : Prop where
  pos : 0 < r₀
  lt : r₀ < r₁
  lt_a : r₁ < a
  list : FixedList d b U
  disks : ∀ i, (d i).closedDisk ⊆ φ.symm '' {x | r₀ < ‖x‖ ∧ ‖x‖ < r₁}
  hess : ∀ i, ∀ q ∈ (d i).closedDisk, 0 < (d i).hess (fun q => g.inner q) q
  near : ∀ i, ∀ q ∈ (d i).closedDisk, NearAngular θ (φ q) (mfderiv (𝓡 2) (𝓡 2) φ q ((d i).Y q))
  isOpen_U : IsOpen U
  U_subset : U ⊆ φ.symm '' {x | r₀ < ‖x‖ ∧ ‖x‖ < r₁}
  smooth_ψ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ψ
  nonneg_ψ : ∀ q, 0 ≤ ψ q
  zero_ψ : ∀ q ∈ φ.symm '' Metric.closedBall 0 r₀, ψ q = 0
  one_ψ : ∀ q ∉ φ.symm '' Metric.ball 0 r₁, ψ q = 1
  overlap : closure {q | ψ q ≠ 0} ⊆ {q | ψ q ≠ 0} ∪ U

theorem exists_ring (hdisk : AnnulusDisks.{u}) [T2Space M] [SecondCountableTopology M] {g : Met M}
    {φ : OpenPartialHomeomorph M (E 2)} {p : M} {R a θ : ℝ} (hφ : IsNormalChart g φ p R) (ha : 0 < a)
    (haR : a ≤ R) (hθ : 0 < θ) :
    ∃ (r₀ r₁ : ℝ) (N : ℕ) (d : Fin N → CoordDisk M) (b : Fin N → M → ℝ) (ψ : M → ℝ) (U : Set M),
      Ring g φ a θ r₀ r₁ d b ψ U := by
  obtain ⟨r₀, r₁, N, d, b, ψ, U, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    hdisk M g φ p R a θ hφ ha haR hθ
  exact ⟨r₀, r₁, N, d, b, ψ, U, h1, h2, h3, h4, h5, fun i q hq => (h6 i q hq).1,
    fun i q hq => (h6 i q hq).2, h7, h8, h9, h10, h11, h12, h13⟩

/-- The tensor `∑ b_i² dx_i² + ψ g`. -/
noncomputable def ringTen (g : Met M) {N : ℕ} (d : Fin N → CoordDisk M) (b : Fin N → M → ℝ)
    (ψ : M → ℝ) : Ten M :=
  (∑ i, (d i).sq fun q => b i q ^ 2) + (fun q => ψ q • g.inner q : Ten M)

lemma isSmoothSym_list [T2Space M] {N : ℕ} {d : Fin N → CoordDisk M} {b : Fin N → M → ℝ} {U : Set M}
    (h : FixedList d b U) (i : Fin N) : IsSmoothSym ((d i).sq fun q => b i q ^ 2) :=
  isSmoothSym_sq (d i) ((h.smooth_b i).pow 2) fun q hq => by
    rw [h.zero_b i q hq, zero_pow two_ne_zero]

namespace Ring

variable {g : Met M} {φ : OpenPartialHomeomorph M (E 2)} {a θ r₀ r₁ : ℝ} {N : ℕ}
  {d : Fin N → CoordDisk M} {b : Fin N → M → ℝ} {ψ : M → ℝ} {U : Set M}
  (h : Ring g φ a θ r₀ r₁ d b ψ U)
include h

lemma smooth_ringTen [T2Space M] : IsSmoothSym (ringTen g d b ψ) :=
  (isSmoothSym_sum _ (isSmoothSym_list h.list)).add (isSmoothSym_smul (isSmoothSym_met g) h.smooth_ψ)

/-- Off the annulus the fixed disks do not count. -/
lemma sum_eq_zero (S : Finset (Fin N)) {q : M} (hq : q ∉ φ.symm '' {x | r₀ < ‖x‖ ∧ ‖x‖ < r₁}) :
    (∑ i ∈ S, (d i).sq fun q => b i q ^ 2) q = 0 := by
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => sq_eq_zero _ ?_
  rw [h.list.zero_b i q fun h1 => hq (h.disks i (CoreAssembly.carrier_subset _ h1)),
    zero_pow two_ne_zero]

/-- Outside the annulus the tensor is the metric. -/
lemma ringTen_out {q : M} (hq : q ∉ φ.symm '' Metric.ball 0 r₁) :
    ringTen g d b ψ q = g.inner q := by
  have h1 : (∑ i, (d i).sq fun q => b i q ^ 2) q = 0 := h.sum_eq_zero _ fun ⟨x, hx, hxq⟩ =>
    hq ⟨x, mem_ball_zero_iff.2 hx.2, hxq⟩
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have h2 : (∑ i, (d i).sq fun q => b i q ^ 2) q v w = 0 := by rw [h1]; rfl
  change (∑ i, (d i).sq fun q => b i q ^ 2) q v w + ψ q * g.inner q v w = g.inner q v w
  rw [h2, h.one_ψ q hq, zero_add, one_mul]

/-- Inside the annulus the tensor vanishes. -/
lemma ringTen_in {x : E 2} (hsub : Metric.ball 0 r₁ ⊆ φ.target) (hx : x ∈ Metric.ball (0 : E 2) r₀) :
    ringTen g d b ψ (φ.symm x) = 0 := by
  have hx' := mem_ball_zero_iff.1 hx
  have h1 : (∑ i, (d i).sq fun q => b i q ^ 2) (φ.symm x) = 0 := by
    refine h.sum_eq_zero _ fun ⟨z, hz, hzx⟩ => ?_
    have h2 : z = x := φ.symm.injOn (hsub (mem_ball_zero_iff.2 hz.2))
      (hsub (mem_ball_zero_iff.2 (hx'.trans h.lt))) hzx
    rw [h2] at hz
    exact lt_asymm hz.1 hx'
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have h2 : (∑ i, (d i).sq fun q => b i q ^ 2) (φ.symm x) v w = 0 := by rw [h1]; rfl
  change (∑ i, (d i).sq fun q => b i q ^ 2) (φ.symm x) v w + ψ (φ.symm x) * g.inner (φ.symm x) v w = 0
  rw [h2, h.zero_ψ _ ⟨x, Metric.ball_subset_closedBall hx, rfl⟩, zero_mul, add_zero]

/-- The family of metric matrices `G - δ T`. -/
theorem metricFamily [T2Space M] {p : M} {R : ℝ} (hφ : IsNormalChart g φ p R) (haR : a ≤ R) :
    MetricFamily R (metMat g φ) fun δ x => metMat g φ x - δ • tenMat (ringTen g d b ψ) φ x where
  smooth i j := by
    have hsub : Metric.ball (0 : E 2) R ⊆ φ.target :=
      Metric.ball_subset_closedBall.trans hφ.closedBall_subset
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => metMat g φ q.2 i j) (univ ×ˢ Metric.ball 0 R) :=
      (hφ.mat.smooth i j).comp contDiff_snd.contDiffOn fun q hq => hq.2
    have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => tenMat (ringTen g d b ψ) φ q.2 i j)
        (univ ×ˢ Metric.ball 0 R) :=
      ((h.smooth_ringTen.2 φ hφ.mem i j).mono hsub).comp contDiff_snd.contDiffOn fun q hq => hq.2
    exact h1.sub (contDiff_fst.contDiffOn.mul h2)
  symm δ x _ := by
    ext i j
    have h1 := (isSmoothSym_met g).1 (φ.symm x) (coordVec φ j x) (coordVec φ i x)
    have h2 := h.smooth_ringTen.1 (φ.symm x) (coordVec φ j x) (coordVec φ i x)
    exact congrArg₂ (fun s t => s - δ * t) h1 h2
  start x _ := by simp
  center := by
    refine ⟨r₀, h.pos, fun δ x hx => ?_⟩
    have h1 : tenMat (ringTen g d b ψ) φ x = 0 := by
      ext i j
      rw [tenMat_apply, h.ringTen_in ?_ hx]
      · rfl
      · exact (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (h.lt_a.le.trans haR))).trans hφ.closedBall_subset
    rw [h1, smul_zero, sub_zero]

/-- Off the annulus the family is `(1 - δ) G`. -/
lemma family_out {x : E 2} (hsub : Metric.ball 0 r₁ ⊆ φ.target) (hx : x ∈ φ.target) (hr : r₁ ≤ ‖x‖)
    (δ : ℝ) : metMat g φ x - δ • tenMat (ringTen g d b ψ) φ x = (1 - δ) • metMat g φ x := by
  have h1 : tenMat (ringTen g d b ψ) φ x = metMat g φ x := by
    ext i j
    rw [tenMat_apply, h.ringTen_out fun h1 => ?_]
    · rfl
    · exact (mem_ball_zero_iff.1 ((mem_image_iff hsub hx (subset_refl _)).1 h1)).not_ge hr
  rw [h1, sub_smul, one_smul]

end Ring

section Tolerance

/-- The tensor `γ + δ S`. -/
noncomputable def shifted (γ S : Ten M) (δ : ℝ) : Ten M := γ + (fun p => δ • S p : Ten M)

omit [IsManifold (𝓡 2) ∞ M] in
lemma tenMat_shifted (γ S : Ten M) (δ : ℝ) (φ : OpenPartialHomeomorph M (E 2)) (x : E 2) (i j : Fin 2) :
    tenMat (shifted γ S δ) φ x i j = tenMat γ φ x i j + δ * tenMat S φ x i j := rfl

lemma isSmoothSym_shifted {γ S : Ten M} (hγ : IsSmoothSym γ) (hS : IsSmoothSym S) (δ : ℝ) :
    IsSmoothSym (shifted γ S δ) := hγ.add (isSmoothSym_smul hS contMDiff_const)

omit [IsManifold (𝓡 2) ∞ M] in
/-- A smooth tensor is bounded in `C¹` on a closed disk. -/
lemma exists_bound_jet (d : CoordDisk M) {S : Ten M} (hS : IsSmoothSym S) :
    ∃ C > 0, ∀ x ∈ d.coord '' d.closedDisk, ∀ i j, |tenMat S d.coord x i j| ≤ C ∧
      ‖fderiv ℝ (fun y => tenMat S d.coord y i j) x‖ ≤ C := by
  have hK := isCompact_coord_image d
  have hKU := coord_image_subset d
  have h1 : ∀ i j, ∃ C, ∀ x ∈ d.coord '' d.closedDisk, |tenMat S d.coord x i j| ≤ C := fun i j =>
    hK.exists_bound_of_continuousOn ((hS.2 _ d.coord_mem i j).continuousOn.mono hKU)
  have h2 : ∀ i j, ∃ C, ∀ x ∈ d.coord '' d.closedDisk,
      ‖fderiv ℝ (fun y => tenMat S d.coord y i j) x‖ ≤ C := fun i j =>
    hK.exists_bound_of_continuousOn
      (((hS.2 _ d.coord_mem i j).continuousOn_fderiv_of_isOpen d.coord.open_target (by simp)).mono hKU)
  choose C hC using h1
  choose C' hC' using h2
  refine ⟨1 + ∑ i, ∑ j, (|C i j| + |C' i j|), by positivity, fun x hx i j => ?_⟩
  have h3 : |C i j| + |C' i j| ≤ ∑ i, ∑ j, (|C i j| + |C' i j|) :=
    (Finset.single_le_sum (f := fun j => |C i j| + |C' i j|) (fun j _ => by positivity)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, (|C i j| + |C' i j|)) (fun i _ => by positivity)
      (Finset.mem_univ i))
  have h4 := abs_nonneg (C i j)
  have h5 := abs_nonneg (C' i j)
  exact ⟨by linarith [hC i j x hx, le_abs_self (C i j)], by linarith [hC' i j x hx, le_abs_self (C' i j)]⟩

omit [IsManifold (𝓡 2) ∞ M] in
lemma ten_add_zero (T : Ten M) : T + 0 = T :=
  funext fun p => add_zero (T p : E 2 →L[ℝ] E 2 →L[ℝ] ℝ)

/-- The Hessian condition holds for `γ + δ S` with small `δ`. -/
theorem exists_hess_shift [T2Space M] (d : CoordDisk M) {γ S : Ten M} (hγ : IsSmoothSym γ)
    (hS : IsSmoothSym S) (hpos : ∀ q ∈ d.closedDisk, 0 < d.hess γ q) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ q ∈ d.closedDisk, 0 < d.hess (shifted γ S δ) q := by
  obtain ⟨t, ht, h1⟩ := exists_hess_tolerance d hγ hγ (actsBy_zero d.coord)
    (fun q hq => by rw [ten_add_zero]; exact hpos q hq)
  obtain ⟨C, hC, h2⟩ := exists_bound_jet d hS
  refine ⟨t / C, div_pos ht hC, fun δ hδ q hq => ?_⟩
  have h3 : δ * C < t := (lt_div_iff₀ hC).1 hδ.2
  have h4 := h1 (shifted γ S δ) (isSmoothSym_shifted hγ hS δ) (fun x hx i j => ?_) q hq
  · rwa [ten_add_zero] at h4
  · have hx' := coord_image_subset d hx
    have hd : ∀ {T : Ten M}, IsSmoothSym T →
        DifferentiableAt ℝ (fun y => tenMat T d.coord y i j) x := fun hT =>
      ((hT.2 _ d.coord_mem i j).contDiffAt (d.coord.open_target.mem_nhds hx')).differentiableAt
        (by simp)
    constructor
    · rw [tenMat_shifted, add_sub_cancel_left, abs_mul, abs_of_pos hδ.1]
      exact (mul_le_mul_of_nonneg_left (h2 x hx i j).1 hδ.1.le).trans_lt h3
    · have h5 : fderiv ℝ (fun y => tenMat (shifted γ S δ) d.coord y i j) x =
          fderiv ℝ (fun y => tenMat γ d.coord y i j) x +
            δ • fderiv ℝ (fun y => tenMat S d.coord y i j) x := by
        simp only [tenMat_shifted]
        rw [fderiv_fun_add (hd hγ) ((hd hS).const_mul δ), fderiv_const_mul (hd hS)]
      rw [h5, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.1.le]
      exact (mul_le_mul_of_nonneg_left (h2 x hx i j).2 hδ.1.le).trans_lt h3

/-- A common bound for a finite family of conditions on small parameters. -/
lemma exists_common {N : ℕ} {P : Fin N → ℝ → Prop}
    (h : ∀ i, ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁, P i δ) : ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁, ∀ i, P i δ := by
  choose t ht h1 using h
  obtain ⟨m, hm, h2⟩ : ∃ m > 0, ∀ i, m ≤ t i := by
    rcases isEmpty_or_nonempty (Fin N) with he | hne
    · exact ⟨1, one_pos, fun i => he.elim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min t
      exact ⟨t i₀, ht i₀, hi₀⟩
  exact ⟨m, hm, fun δ hδ i => h1 i δ ⟨hδ.1, hδ.2.trans_le (h2 i)⟩⟩

/-- The Hessian conditions of the fixed list for small `δ`. -/
theorem Ring.exists_hess [T2Space M] {g : Met M} {φ : OpenPartialHomeomorph M (E 2)} {a θ r₀ r₁ : ℝ}
    {N : ℕ} {d : Fin N → CoordDisk M} {b : Fin N → M → ℝ} {ψ : M → ℝ} {U : Set M}
    (h : Ring g φ a θ r₀ r₁ d b ψ U) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁, ∀ i, ∀ q ∈ (d i).closedDisk,
      0 < (d i).hess (shifted (fun q => g.inner q)
        ((∑ j with j < i, (d j).sq fun q => b j q ^ 2) - ringTen g d b ψ) δ) q :=
  exists_common fun i => exists_hess_shift (d i) (isSmoothSym_met g)
    ((isSmoothSym_sum _ (isSmoothSym_list h.list)).sub h.smooth_ringTen) (h.hess i)

end Tolerance

end SurfaceEmbedding.LocalCore
