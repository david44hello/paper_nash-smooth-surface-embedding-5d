-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.NormalFields.Index
public import SurfaceEmbedding.Paper.Core

@[expose] public section

/-!
# The index of a normal field at a quadratic zero

A normal field with the leading part `κ (y² - x², -2 s x y)` in an oriented normal frame has the index
`2 s`: the complex coordinate is `-κ z²` or `-κ (conj z)²` up to terms of higher order.
-/

namespace SurfaceEmbedding.CentreNormalDirect

open Set Topology Filter Manifold Asymptotics NormalFields
open scoped ContDiff Manifold ComplexConjugate

section Plane

/-- A function that is close to a function of order `k` has order `k`. -/
theorem hasOrd_of_close {f G : E 2 → ℂ} {y₀ : E 2} {k : ℤ} (hG : HasOrd G y₀ k)
    (hf : ∀ᶠ y in 𝓝[≠] y₀, ContDiffAt ℝ ∞ f y) (h : ∀ᶠ y in 𝓝[≠] y₀, ‖f y - G y‖ < ‖G y‖) :
    HasOrd f y₀ k := by
  have h1 : HasOrd (fun y => f y / G y) y₀ 0 := by
    refine ⟨fun y => Complex.log (f y / G y), ?_⟩
    filter_upwards [hf, h, hG.eventually] with y h1 h2 h3
    have h4 : f y / G y ∈ Complex.slitPlane := by
      have h5 : f y / G y = 1 + (f y - G y) / G y := by
        rw [sub_div, div_self h3.2]
        ring
      rw [h5]
      refine Complex.mem_slitPlane_of_norm_lt_one ?_
      rw [norm_div]
      exact (div_lt_one (norm_pos_iff.2 h3.2)).2 h2
    refine ⟨contDiffAt_clog (contDiffAt_cdiv h1 h3.1 h3.2) h4, ?_⟩
    rw [Complex.exp_log (Complex.slitPlane_ne_zero h4), zpow_zero, one_mul]
  have h2 := hG.mul h1
  rw [add_zero] at h2
  refine h2.congr ?_
  filter_upwards [hG.eventually] with y h3
  exact (mul_div_cancel₀ _ h3.2).symm

/-- The leading part of a quadratic zero, as a complex function. -/
noncomputable def lead (κ s : ℝ) (y : E 2) : ℂ :=
  ⟨κ * (y 1 ^ 2 - y 0 ^ 2), -(κ * (2 * s * (y 0 * y 1)))⟩

theorem lead_one (κ : ℝ) (y : E 2) : lead κ 1 y = -(κ : ℂ) * U 0 y ^ 2 := by
  apply Complex.ext
  · simp [lead, U, cx_re, cx_im, sq]
    ring
  · simp [lead, U, cx_re, cx_im, sq]
    left
    ring

theorem lead_neg_one (κ : ℝ) (y : E 2) : lead κ (-1) y = -(κ : ℂ) * conj (U 0 y) ^ 2 := by
  apply Complex.ext <;> simp [lead, U, cx_re, cx_im, sq] <;> ring

theorem norm_lead {κ s : ℝ} (hκ : 0 < κ) (hs : s = 1 ∨ s = -1) (y : E 2) :
    ‖lead κ s y‖ = κ * ‖y‖ ^ 2 := by
  have h1 : ‖U 0 y‖ = ‖y‖ := by rw [U, norm_cx, sub_zero]
  rcases hs with rfl | rfl
  · rw [lead_one, norm_mul, norm_pow, h1, norm_neg, Complex.norm_real, Real.norm_of_nonneg hκ.le]
  · rw [lead_neg_one, norm_mul, norm_pow, Complex.norm_conj, h1, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hκ.le]

theorem hasOrd_lead {κ : ℝ} {s : ℤ} (hκ : 0 < κ) (hs : s = 1 ∨ s = -1) :
    HasOrd (lead κ s) 0 (2 * s) := by
  have hc : HasOrd (fun _ => -(κ : ℂ)) 0 0 :=
    hasOrd_zero (Eventually.of_forall fun _ => contDiffAt_const) (by simpa using hκ.ne')
  have hU : HasOrd (U 0) 0 1 := by simpa using hasOrd_U (y₀ := 0) 0
  rcases hs with rfl | rfl
  · have h1 := hc.mul (hU.zpow 2)
    refine h1.congr (Eventually.of_forall fun y => ?_)
    simp only [Int.cast_one, lead_one]
    norm_cast
  · have h1 := hc.mul (hU.conjugate.zpow 2)
    refine h1.congr (Eventually.of_forall fun y => ?_)
    simp only [Int.cast_neg, Int.cast_one, lead_neg_one]
    norm_cast

end Plane

section Vectors

/-- The second vector of an oriented orthonormal frame of the normal plane is the rotated first one. -/
theorem rot_eq {a b ν₁ ν₂ : E 4} (h : 0 < gramDet a b) (h1a : inner ℝ a ν₁ = 0)
    (h1b : inner ℝ b ν₁ = 0) (h2a : inner ℝ a ν₂ = 0) (h2b : inner ℝ b ν₂ = 0) (hn₁ : ‖ν₁‖ = 1)
    (hn₂ : ‖ν₂‖ = 1) (h12 : inner ℝ ν₁ ν₂ = 0) (hdet : 0 < inner ℝ (cross a b ν₁) ν₂) :
    rot a b ν₁ = ν₂ := by
  have hn0 : ν₁ ≠ 0 := fun h0 => by simp [h0] at hn₁
  have h11 : inner ℝ ν₁ ν₁ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁, one_pow]
  have h22 : inner ℝ ν₂ ν₂ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂, one_pow]
  have key := act_coor h h1a h1b hn0 h2a h2b
  have hmm : inner ℝ (rot a b ν₁) (rot a b ν₁) = 1 := by rw [inner_rot_rot h h1a h1b, h11]
  have hc : cross a b ν₁ = √(gramDet a b) • rot a b ν₁ := by
    rw [rot, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]
  rw [hc, real_inner_smul_left, real_inner_comm] at hdet
  set m := rot a b ν₁ with hm
  have ht : 0 < inner ℝ ν₂ m := pos_of_mul_pos_right hdet (Real.sqrt_nonneg _)
  rw [act, ← hm] at key
  simp only [coor, ← hm, h11, div_one, real_inner_comm ν₁ ν₂, h12, zero_smul, zero_add] at key
  have h2 : inner ℝ ν₂ m * inner ℝ ν₂ m = 1 := by
    have h3 : inner ℝ (inner ℝ ν₂ m • m) (inner ℝ ν₂ m • m) = 1 := by rw [key, h22]
    rwa [real_inner_smul_left, real_inner_smul_right, hmm, mul_one] at h3
  have h4 : inner ℝ ν₂ m = 1 := by nlinarith
  rwa [h4, one_smul] at key

/-- The pairing of a vector function with its leading part, tested on a continuous vector. -/
theorem inner_isLittleO {T Q A : E 2 → E 4} {ν : E 4}
    (h1 : (fun y => T y - Q y) =o[𝓝 0] fun y => ‖y‖ ^ 2) (hQ : Q =O[𝓝 0] fun y => ‖y‖ ^ 2)
    (hA : Tendsto A (𝓝 0) (𝓝 ν)) :
    (fun y => inner ℝ (T y) (A y) - inner ℝ (Q y) ν) =o[𝓝 0] fun y => ‖y‖ ^ 2 := by
  have h2 : (fun y => ‖T y - Q y‖ * ‖A y‖) =o[𝓝 0] fun y : E 2 => ‖y‖ ^ 2 * (1 : ℝ) :=
    h1.norm_left.mul_isBigO (hA.norm.isBigO_one ℝ)
  have h3 : (fun y => ‖Q y‖ * ‖A y - ν‖) =o[𝓝 0] fun y : E 2 => ‖y‖ ^ 2 * (1 : ℝ) := by
    refine hQ.norm_left.mul_isLittleO ((isLittleO_one_iff ℝ).2 ?_)
    exact tendsto_iff_norm_sub_tendsto_zero.1 hA
  have h4 := h2.add h3
  simp only [mul_one] at h4
  refine (isBigO_of_le _ fun y => ?_).trans_isLittleO h4
  have h5 : inner ℝ (T y) (A y) - inner ℝ (Q y) ν =
      inner ℝ (T y - Q y) (A y) + inner ℝ (Q y) (A y - ν) := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [h5, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact (abs_add_le (inner ℝ (T y - Q y) (A y) : ℝ) (inner ℝ (Q y) (A y - ν))).trans
    (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))

/-- The leading part of a quadratic zero, as a vector. -/
noncomputable def leadV (κ s : ℝ) (ν₁ ν₂ : E 4) (y : E 2) : E 4 :=
  κ • ((y 1 ^ 2 - y 0 ^ 2) • ν₁ - (2 * s * (y 0 * y 1)) • ν₂)

theorem leadV_isBigO (κ s : ℝ) (ν₁ ν₂ : E 4) :
    leadV κ s ν₁ ν₂ =O[𝓝 0] fun y : E 2 => ‖y‖ ^ 2 := by
  refine IsBigO.of_bound (|κ| * (‖ν₁‖ + |s| * ‖ν₂‖)) (Eventually.of_forall fun y => ?_)
  have hy : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  have h1 : |y 1 ^ 2 - y 0 ^ 2| ≤ ‖y‖ ^ 2 := by
    rw [hy, abs_le]
    constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have h2 : |2 * (y 0 * y 1)| ≤ ‖y‖ ^ 2 := by
    rw [hy, abs_le]
    constructor <;> nlinarith [sq_nonneg (y 0 + y 1), sq_nonneg (y 0 - y 1)]
  have h3 : |2 * s * (y 0 * y 1)| ≤ |s| * ‖y‖ ^ 2 := by
    rw [show 2 * s * (y 0 * y 1) = s * (2 * (y 0 * y 1)) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  rw [leadV, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖y‖),
    mul_assoc |κ|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg κ)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h4 := mul_le_mul_of_nonneg_right h1 (norm_nonneg ν₁)
  have h5 := mul_le_mul_of_nonneg_right h3 (norm_nonneg ν₂)
  linarith

theorem inner_leadV_left {ν₁ ν₂ : E 4} (hn : ‖ν₁‖ = 1) (h12 : inner ℝ ν₁ ν₂ = 0) (κ s : ℝ) (y : E 2) :
    inner ℝ (leadV κ s ν₁ ν₂ y) ν₁ = (lead κ s y).re := by
  rw [leadV, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn, real_inner_comm, h12, lead]
  ring

theorem inner_leadV_right {ν₁ ν₂ : E 4} (hn : ‖ν₂‖ = 1) (h12 : inner ℝ ν₁ ν₂ = 0) (κ s : ℝ) (y : E 2) :
    inner ℝ (leadV κ s ν₁ ν₂ y) ν₂ = (lead κ s y).im := by
  rw [leadV, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn, h12, lead]
  ring

end Vectors

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {F τ : M → E 4} {p : M}

omit [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] in
theorem tendsto_chart_symm {φ : OpenPartialHomeomorph M (E 2)} (hp : p ∈ φ.source) :
    Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
  have := φ.continuousAt_symm (φ.map_source hp)
  rwa [ContinuousAt, φ.left_inv hp] at this

/-- **The index of a quadratic zero** of sign `s` is `2 s`. -/
theorem hasIdx_quad (hF : Imm F) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hτ : ∀ᶠ x in 𝓝 p, ContMDiffAt (𝓡 2) (𝓡 4) ∞ τ x ∧
      ∀ v : TangentSpace (𝓡 2) x, inner ℝ (dmap F x v) (τ x) = 0)
    (hq : Paper.QuadZero F τ p s) : HasIdx F τ p (2 * s) := by
  obtain ⟨φ, hφ, hp, h0, κ, hκ, ν₁, ν₂, hν₁, hν₂, hn₁, hn₂, h12, hdet, hlit⟩ := hq
  have hinv : φ.symm 0 = p := by rw [← h0, φ.left_inv hp]
  have hinv' : φ.symm (φ p) = p := φ.left_inv hp
  have ha : fderiv ℝ (F ∘ φ.symm) 0 (e 0) = tv F φ 0 p := by rw [tv, pdv, h0]
  have hb : fderiv ℝ (F ∘ φ.symm) 0 (e 1) = tv F φ 1 p := by rw [tv, pdv, h0]
  rw [ha, hb, det_rows] at hdet
  have hN : ∀ v ∈ normalSpace F p, inner ℝ (tv F φ 0 p) v = 0 ∧ inner ℝ (tv F φ 1 p) v = 0 :=
    fun v hv => (normal_iff hF.1 hφ hp).1 fun w => Submodule.inner_right_of_mem_orthogonal
      (K := LinearMap.range (dmap F p).toLinearMap) ⟨w, rfl⟩ hv
  have hpos := gramDet_tv_pos hF hφ hp
  have hrot := rot_eq hpos (hN _ hν₁).1 (hN _ hν₁).2 (hN _ hν₂).1 (hN _ hν₂).2 hn₁ hn₂ h12 hdet
  let n : M → E 4 := proj F ν₁
  have hnp : n p = ν₁ := by
    simp only [n, proj, Submodule.starProjection_eq_self_iff.2 hν₁]
  have hn0 : n p ≠ 0 := by
    rw [hnp]
    intro h
    simp [h] at hn₁
  have hn : ∀ᶠ x in 𝓝 p, Reg F n x := by
    filter_upwards [(contMDiff_proj hF ν₁).continuous.continuousAt.eventually_ne hn0] with x hx
    exact ⟨contMDiff_proj hF ν₁ x, inner_proj F ν₁ x, hx⟩
  let f : E 2 → ℂ := fun y => coor (tv F φ 0 (φ.symm y)) (tv F φ 1 (φ.symm y)) (n (φ.symm y))
    (τ (φ.symm y))
  have hgood : ∀ᶠ x in 𝓝 p, x ∈ φ.source ∧ Reg F n x ∧ ContMDiffAt (𝓡 2) (𝓡 4) ∞ τ x ∧
      ∀ v : TangentSpace (𝓡 2) x, inner ℝ (dmap F x v) (τ x) = 0 := by
    filter_upwards [φ.open_source.mem_nhds hp, hn, hτ] with x h1 h2 h3 using ⟨h1, h2, h3⟩
  have hf : ∀ᶠ y in 𝓝 (φ p), ContDiffAt ℝ ∞ f y := by
    filter_upwards [(tendsto_chart_symm hp).eventually hgood,
      φ.open_target.mem_nhds (φ.map_source hp)] with y h2 h3
    have h4 := contDiffAt_symm hφ h2.1
      (contMDiffAt_coor hF hφ h2.1 h2.2.1.smooth h2.2.1.ne_zero h2.2.2.1)
    rwa [φ.right_inv h3] at h4
  have hn' := contDiffAt_symm hφ hp hn.self_of_nhds.smooth
  have hr' := contDiffAt_rot (contDiffAt_symm hφ hp (contMDiffAt_tv hF.1 hφ hp 0))
    (contDiffAt_symm hφ hp (contMDiffAt_tv hF.1 hφ hp 1)) hn' (by rwa [hinv'])
  have h11 : inner ℝ ν₁ ν₁ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁, one_pow]
  have hi : ContDiffAt ℝ ∞ (fun y => (inner ℝ (n (φ.symm y)) (n (φ.symm y)))⁻¹) (φ p) :=
    (hn'.inner ℝ hn').inv (by rw [hinv', hnp, h11]; exact one_ne_zero)
  have hA : Tendsto (fun y => (inner ℝ (n (φ.symm y)) (n (φ.symm y)))⁻¹ • n (φ.symm y)) (𝓝 0)
      (𝓝 ν₁) := by
    have h1 := (hi.smul hn').continuousAt.tendsto
    simp only [h0, hinv, Pi.smul_apply', hnp, h11, inv_one, one_smul] at h1
    exact h1
  have hB : Tendsto (fun y => (inner ℝ (n (φ.symm y)) (n (φ.symm y)))⁻¹ •
      rot (tv F φ 0 (φ.symm y)) (tv F φ 1 (φ.symm y)) (n (φ.symm y))) (𝓝 0) (𝓝 ν₂) := by
    have h1 := (hi.smul hr').continuousAt.tendsto
    simp only [h0, hinv, Pi.smul_apply', hnp, h11, hrot, inv_one, one_smul] at h1
    exact h1
  have h1 := (inner_isLittleO (Q := leadV κ s ν₁ ν₂) hlit (leadV_isBigO _ _ _ _) hA).def
    (c := κ / 4) (by linarith)
  have h2 := (inner_isLittleO (Q := leadV κ s ν₁ ν₂) hlit (leadV_isBigO _ _ _ _) hB).def
    (c := κ / 4) (by linarith)
  have hs' : (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by
    rcases hs with rfl | rfl
    · exact .inl (by norm_num)
    · exact .inr (by norm_num)
  have hord : HasOrd f (φ p) (2 * s) := by
    rw [h0] at hf ⊢
    refine hasOrd_of_close (hasOrd_lead hκ hs) (nhdsWithin_le_nhds hf) ?_
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
      with y h3 h4 hy
    have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [inner_leadV_left hn₁ h12, Real.norm_of_nonneg (sq_nonneg ‖y‖), real_inner_smul_right,
      ← div_eq_inv_mul] at h3
    rw [inner_leadV_right hn₂ h12, Real.norm_of_nonneg (sq_nonneg ‖y‖), real_inner_smul_right,
      ← div_eq_inv_mul] at h4
    rw [norm_lead hκ hs']
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im]
    change |_| ≤ _ at h3
    change |_| ≤ _ at h4
    change |(inner ℝ _ _ / inner ℝ _ _ : ℝ) - _| + |(inner ℝ _ _ / inner ℝ _ _ : ℝ) - _| < _
    nlinarith [mul_pos hκ (pow_pos hy' 2)]
  refine HasIdxIn.hasIdx ⟨n, f, hn, hord, nhdsWithin_le_nhds ?_⟩ hF hφ hp
  filter_upwards [hgood] with x hx
  have h1 := (normal_iff hF.1 hφ hx.1).1 hx.2.1.normal
  have h2 := (normal_iff hF.1 hφ hx.1).1 hx.2.2.2
  simp only [f, φ.left_inv hx.1]
  exact (act_coor (gramDet_tv_pos hF hφ hx.1) h1.1 h1.2 hx.2.1.ne_zero h2.1 h2.2).symm

end SurfaceEmbedding.CentreNormalDirect
