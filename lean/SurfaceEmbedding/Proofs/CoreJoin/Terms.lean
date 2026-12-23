-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.ClosedAssembly.Tolerance
public import SurfaceEmbedding.Proofs.CoreAssembly.Combine

@[expose] public section

/-!
# The terms of a disk list

A term is `b² c dx²` with a coefficient `c` that is smooth near the closed disk. The operator `T H` of a disk
is the term with the coefficient `ℓ(H)`. It depends linearly on `H`, also with functions as factors.
-/

namespace SurfaceEmbedding.CoreJoin

open Set Topology Manifold Filter Paper ClosedAssembly
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

section Pointwise

/-- The product of a function and a tensor. -/
noncomputable def smulT (c : M → ℝ) (T : Ten M) : Ten M := fun p => c p • T p

/-- The term `b² c dx²` of a disk. -/
noncomputable def term (d : CoordDisk M) (b c : M → ℝ) : Ten M := d.sq fun p => b p ^ 2 * c p

/-- The coefficients of the linear form `H ↦ ℓ(χ H)`. -/
noncomputable def cut (d : CoordDisk M) (χ : M → ℝ) (lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    E 2 → Matrix (Fin 2) (Fin 2) ℝ := fun x => χ (d.coord.symm x) • lam x

lemma ten_ext_apply {S T : Ten M} (h : ∀ p, ∀ v w : TangentSpace (𝓡 2) p, S p v w = T p v w) :
    S = T :=
  funext fun p => ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => h p v w

lemma add_apply₂ (S T : Ten M) (p : M) (v w : TangentSpace (𝓡 2) p) :
    (S + T) p v w = S p v w + T p v w := rfl

lemma smul_apply₂ (r : ℝ) (T : Ten M) (p : M) (v w : TangentSpace (𝓡 2) p) :
    (r • T) p v w = r * T p v w := rfl

lemma sub_apply₂ (S T : Ten M) (p : M) (v w : TangentSpace (𝓡 2) p) :
    (S - T) p v w = S p v w - T p v w := rfl

lemma ten_add_zero (T : Ten M) : T + 0 = T := ten_ext_apply fun p v w => add_zero (T p v w)

lemma ten_sub_self (T : Ten M) : T - T = 0 := ten_ext_apply fun p v w => sub_self (T p v w)

lemma ten_add_assoc (S T B : Ten M) : S + T + B = S + (T + B) :=
  ten_ext_apply fun p v w => add_assoc (S p v w) (T p v w) (B p v w)

lemma ten_add_sub_add (S T B : Ten M) : S + B - (T + B) = S - T :=
  ten_ext_apply fun p v w => add_sub_add_right_eq_sub (S p v w) (T p v w) (B p v w)

lemma ten_add_add_sub (S T B : Ten M) : T + (B + (S - T)) = S + B :=
  ten_ext_apply fun p v w => by
    rw [add_apply₂, add_apply₂, add_apply₂, sub_apply₂]
    ring

lemma smulT_apply (c : M → ℝ) (T : Ten M) (p : M) (v w : TangentSpace (𝓡 2) p) :
    smulT c T p v w = c p * T p v w := rfl

lemma term_apply (d : CoordDisk M) (b c : M → ℝ) (p : M) (v w : TangentSpace (𝓡 2) p) :
    term d b c p v w = b p ^ 2 * c p * (d.dxL p v * d.dxL p w) := rfl

lemma diskOp_eq_term (d : CoordDisk M) (b : M → ℝ) (lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (H : Ten M) : diskOp d b lam H = term d b (ell d lam H) := rfl

lemma term_one (d : CoordDisk M) (b : M → ℝ) : term d b (fun _ => 1) = d.sq fun p => b p ^ 2 :=
  congrArg d.sq (funext fun _ => mul_one _)

lemma term_add (d : CoordDisk M) (b c c' : M → ℝ) :
    term d b (fun p => c p + c' p) = term d b c + term d b c' :=
  ten_ext_apply fun p v w => by
    rw [add_apply₂, term_apply, term_apply, term_apply]
    ring

lemma term_smul (d : CoordDisk M) (b c : M → ℝ) (r : ℝ) :
    term d b (fun p => r * c p) = r • term d b c :=
  ten_ext_apply fun p v w => by
    rw [smul_apply₂, term_apply, term_apply]
    ring

/-- Two terms are equal if the coefficients agree on the open disk. -/
lemma term_congr (d : CoordDisk M) {b c c' : M → ℝ} (h0 : ∀ p ∉ d.carrier, b p = 0)
    (h : ∀ p ∈ d.carrier, c p = c' p) : term d b c = term d b c' :=
  ten_ext_apply fun p v w => by
    rw [term_apply, term_apply]
    by_cases hp : p ∈ d.carrier
    · rw [h p hp]
    · rw [h0 p hp]
      ring

lemma ell_add (d : CoordDisk M) (lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (S T : Ten M) (p : M) :
    ell d lam (S + T) p = ell d lam S p + ell d lam T p := by
  simp only [ell, tenMat_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma ell_smulT (d : CoordDisk M) (lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (c : M → ℝ) (T : Ten M)
    {p : M} (hp : p ∈ d.coord.source) : ell d lam (smulT c T) p = c p * ell d lam T p := by
  have h1 : tenMat (smulT c T) d.coord (d.coord p) = c p • tenMat T d.coord (d.coord p) := by
    refine (tenMat_smul c T d.coord (d.coord p)).trans ?_
    rw [d.coord.left_inv hp]
  simp only [ell, h1, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma ell_cut (d : CoordDisk M) (lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (χ : M → ℝ) (T : Ten M)
    {p : M} (hp : p ∈ d.coord.source) : ell d (cut d χ lam) T p = χ p * ell d lam T p := by
  simp only [ell, cut, d.coord.left_inv hp, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma ell_eq_zero (d : CoordDisk M) (lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ) {T : Ten M} {p : M}
    (hp : p ∈ d.coord.source) (h : T p = 0) : ell d lam T p = 0 := by
  have h1 : T (d.coord.symm (d.coord p)) = 0 := by
    rw [d.coord.left_inv hp]
    exact h
  have h2 : tenMat T d.coord (d.coord p) = 0 := by
    ext i j
    rw [tenMat_apply, h1]
    rfl
  simp only [ell, h2, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]

variable (d : CoordDisk M) {b : M → ℝ} (lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ)

lemma diskOp_zero : diskOp d b lam 0 = 0 :=
  ten_ext_apply fun p v w => by
    have h1 : ell d lam (0 : Ten M) p = 0 := by
      have h2 : tenMat (0 : Ten M) d.coord (d.coord p) = 0 := rfl
      simp only [ell, h2, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [diskOp_eq_term, term_apply, h1]
    exact (by ring : b p ^ 2 * 0 * (d.dxL p v * d.dxL p w) = 0)

lemma mem_source_of_mem {p : M} (hp : p ∈ d.carrier) : p ∈ d.coord.source :=
  d.image_subset (d.carrier_subset hp)

lemma diskOp_smulT (h0 : ∀ p ∉ d.carrier, b p = 0) (c : M → ℝ) (T : Ten M) :
    diskOp d b lam (smulT c T) = term d b fun p => c p * ell d lam T p :=
  term_congr d h0 fun _ hp => ell_smulT d lam c T (mem_source_of_mem d hp)

lemma diskOp_cut (h0 : ∀ p ∉ d.carrier, b p = 0) (χ : M → ℝ) (T : Ten M) :
    diskOp d b (cut d χ lam) T = diskOp d b lam (smulT χ T) := by
  rw [diskOp_smulT d lam h0]
  exact term_congr d h0 fun _ hp => ell_cut d lam χ T (mem_source_of_mem d hp)

lemma diskOp_apply_zero (h0 : ∀ p ∉ d.carrier, b p = 0) {T : Ten M} {p : M}
    (h : p ∈ d.carrier → T p = 0) : diskOp d b lam T p = 0 := by
  refine CoreAssembly.sq_eq_zero d ?_
  by_cases hp : p ∈ d.carrier
  · rw [ell_eq_zero d lam (mem_source_of_mem d hp) (h hp), mul_zero]
  · rw [h0 p hp, zero_pow two_ne_zero, zero_mul]

end Pointwise

section Smoothness

lemma contMDiffAt_ell (d : CoordDisk M) {lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {O : Set (E 2)}
    (hO : IsOpen O) (hdO : d.coord '' d.closedDisk ⊆ O)
    (hlam : ∀ j k, ContDiffOn ℝ ∞ (fun x => lam x j k) O) {H : Ten M} (hH : IsSmoothSym H) {p : M}
    (hp : p ∈ d.closedDisk) : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (ell d lam H) p := by
  have hs : p ∈ d.coord.source := d.image_subset hp
  exact ContMDiffAt.comp (g := fun y => ∑ i, ∑ j, lam y i j * tenMat H d.coord y i j)
    (f := d.coord) p (contDiffAt_ell d hO hlam hH (hdO (mem_image_of_mem _ hp))
      (d.coord.map_source hs)).contMDiffAt (contMDiffAt_of_mem_maximalAtlas d.coord_mem hs)

/-- The product of the bump function and a function that is smooth near the closed disk. -/
lemma contMDiff_bump_mul [T2Space M] (d : CoordDisk M) {b c : M → ℝ}
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ b) (h0 : ∀ p ∉ d.carrier, b p = 0)
    (hc : ∀ p ∈ d.closedDisk, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ c p) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun p => b p * c p := by
  intro p
  by_cases hp : p ∈ d.closedDisk
  · exact (hb p).mul (hc p hp)
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_zero_of_notMem d h0 hp] with q hq
    rw [hq, zero_mul]

variable [IsManifold (𝓡 2) ∞ M]

lemma isSmoothSym_term [T2Space M] (d : CoordDisk M) {b c : M → ℝ}
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ b) (h0 : ∀ p ∉ d.carrier, b p = 0)
    (hc : ∀ p ∈ d.closedDisk, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ c p) : IsSmoothSym (term d b c) := by
  have h1 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun p => b p ^ 2 := hb.pow 2
  exact isSmoothSym_sq d (contMDiff_bump_mul d h1 (fun p hp => by rw [h0 p hp, zero_pow two_ne_zero])
    hc) fun p hp => by rw [h0 p hp, zero_pow two_ne_zero, zero_mul]

lemma isSmoothSym_diskOp [T2Space M] (d : CoordDisk M) {b : M → ℝ}
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ b) (h0 : ∀ p ∉ d.carrier, b p = 0)
    {lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hlam : ∃ O : Set (E 2), IsOpen O ∧ d.coord '' d.closedDisk ⊆ O ∧
      ∀ j k, ContDiffOn ℝ ∞ (fun x => lam x j k) O) {H : Ten M} (hH : IsSmoothSym H) :
    IsSmoothSym (diskOp d b lam H) := by
  obtain ⟨O, hO, hdO, hl⟩ := hlam
  exact isSmoothSym_term d hb h0 fun p hp => contMDiffAt_ell d hO hdO hl hH hp

omit [IsManifold (𝓡 2) ∞ M] in
/-- The coefficients of `H ↦ ℓ(χ H)` are smooth near the closed disk. -/
lemma smooth_cut (d : CoordDisk M) {lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hlam : ∃ O : Set (E 2), IsOpen O ∧ d.coord '' d.closedDisk ⊆ O ∧
      ∀ j k, ContDiffOn ℝ ∞ (fun x => lam x j k) O) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ χ) :
    ∃ O : Set (E 2), IsOpen O ∧ d.coord '' d.closedDisk ⊆ O ∧
      ∀ j k, ContDiffOn ℝ ∞ (fun x => cut d χ lam x j k) O := by
  obtain ⟨O, hO, hdO, hl⟩ := hlam
  refine ⟨O ∩ d.coord.target, hO.inter d.coord.open_target,
    subset_inter hdO (coord_image_subset d), fun j k => ?_⟩
  exact ((contDiffOn_read_real hχ d.coord_mem).mono inter_subset_right).mul
    ((hl j k).mono inter_subset_left)

omit [IsManifold (𝓡 2) ∞ M] in
/-- The amplitude `b √c` is smooth if `c` is smooth and positive near the closed disk. -/
lemma contMDiff_bump_sqrt [T2Space M] (d : CoordDisk M) {b c : M → ℝ}
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ b) (h0 : ∀ p ∉ d.carrier, b p = 0)
    (hc : ∀ p ∈ d.closedDisk, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ c p)
    (hpos : ∀ p ∈ d.closedDisk, 0 < c p) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun p => b p * √(c p) :=
  contMDiff_bump_mul d hb h0 fun p hp =>
    ContMDiffAt.comp (g := fun t : ℝ => √t) (f := c) p
      (Real.contDiffAt_sqrt (hpos p hp).ne').contMDiffAt (hc p hp)

omit [IsManifold (𝓡 2) ∞ M] in
lemma sq_bump_sqrt (d : CoordDisk M) {b c : M → ℝ} (h0 : ∀ p ∉ d.carrier, b p = 0)
    (hpos : ∀ p ∈ d.closedDisk, 0 < c p) : (d.sq fun p => (b p * √(c p)) ^ 2) = term d b c := by
  refine congrArg d.sq (funext fun p => ?_)
  by_cases hp : p ∈ d.carrier
  · rw [mul_pow, Real.sq_sqrt (hpos p (d.carrier_subset hp)).le]
  · rw [h0 p hp]
    ring

lemma isSmoothSym_smulT {T : Ten M} (hT : IsSmoothSym T) {c : M → ℝ}
    (hc : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ c) : IsSmoothSym (smulT c T) := isSmoothSym_smul hT hc

lemma isSmoothSym_const_smul {T : Ten M} (hT : IsSmoothSym T) (r : ℝ) : IsSmoothSym (r • T) :=
  isSmoothSym_smul hT (c := fun _ => r) contMDiff_const

end Smoothness

end SurfaceEmbedding.CoreJoin
