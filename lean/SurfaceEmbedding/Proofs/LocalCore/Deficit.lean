-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LocalCore.Family

@[expose] public section

/-!
# The tensor of the deficit

The tensor `h` is `δ g` on the inner ball and `g - γ(F)` off it. Both agree on an annulus, so `h` is smooth.
-/

namespace SurfaceEmbedding.LocalCore

open Set Topology Manifold Filter Paper CoreAssembly
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

section Pointwise

variable {φ : OpenPartialHomeomorph M (E 2)}

/-- Two tensors with the same matrix at a point of a chart are equal there. -/
lemma ten_eq_at {S T : Ten M} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) (h : tenMat S φ x = tenMat T φ x) : S (φ.symm x) = T (φ.symm x) := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  obtain ⟨a, rfl⟩ := eq_sum_coordVec hφ hx v
  obtain ⟨b, rfl⟩ := eq_sum_coordVec hφ hx w
  rw [ten_apply_sum, ten_apply_sum, h]

/-- A tensor with a positive definite matrix at a point of a chart is positive there. -/
lemma pos_of_posDef_at {T : Ten M} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) (h : (tenMat T φ x).PosDef) {v : TangentSpace (𝓡 2) (φ.symm x)} (hv : v ≠ 0) :
    0 < T (φ.symm x) v v := by
  obtain ⟨c, rfl⟩ := eq_sum_coordVec hφ hx v
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hv
  rw [ten_apply_sum]
  refine (h.dotProduct_mulVec_pos hc).trans_eq ?_
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial]
  ring

omit [IsManifold (𝓡 2) ∞ M] in
/-- A tensor that is near each point equal to a smooth one is smooth. -/
lemma isSmoothSym_of_local {T : Ten M}
    (h : ∀ p : M, ∃ S : Ten M, IsSmoothSym S ∧ ∀ᶠ q in 𝓝 p, T q = S q) : IsSmoothSym T := by
  refine ⟨fun p v w => ?_, fun φ hφ i j x hx => ContDiffAt.contDiffWithinAt ?_⟩
  · obtain ⟨S, hS, h1⟩ := h p
    rw [h1.self_of_nhds]
    exact hS.1 p v w
  · obtain ⟨S, hS, h1⟩ := h (φ.symm x)
    refine ((hS.2 φ hφ i j).contDiffAt (φ.open_target.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [(φ.continuousAt_symm hx).eventually h1] with z hz
    have hz' : T (φ.symm z) = S (φ.symm z) := hz
    simp only [tenMat, hz']

end Pointwise

open Classical in
/-- The tensor `δ g` on the set `B` and `g - γ(F)` off it. -/
noncomputable def hTen (g : Met M) (F : M → E 4) (B : Set M) (δ : ℝ) : Ten M := fun q =>
  if q ∈ B then δ • g.inner q else g.inner q - gam F q

section Deficit

variable {g : Met M} {F : M → E 4} {B C : Set M} {δ : ℝ}

lemma hTen_in {q : M} (hq : q ∈ B) : hTen g F B δ q = δ • g.inner q := ite_eq_left hq

lemma hTen_out {q : M} (hq : q ∉ B) : hTen g F B δ q = g.inner q - gam F q := ite_eq_right hq

lemma isSmoothSym_hTen (hF : Smooth F) (hB : IsOpen B) (hC : IsClosed C) (hCB : C ⊆ B)
    (h : ∀ q ∈ B, q ∉ C → gam F q = (1 - δ) • g.inner q) : IsSmoothSym (hTen g F B δ) := by
  refine isSmoothSym_of_local fun p => ?_
  by_cases hp : p ∈ B
  · refine ⟨fun q => δ • g.inner q, isSmoothSym_smul (isSmoothSym_met g) contMDiff_const, ?_⟩
    filter_upwards [hB.mem_nhds hp] with q hq using hTen_in hq
  · refine ⟨(fun q => g.inner q : Ten M) - gam F, (isSmoothSym_met g).sub (isSmoothSym_gam hF), ?_⟩
    filter_upwards [hC.isOpen_compl.mem_nhds fun h1 => hp (hCB h1)] with q hq
    by_cases hqB : q ∈ B
    · rw [hTen_in hqB]
      refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
      have h1 : gam F q v w = (1 - δ) * g.inner q v w :=
        congrArg (fun X : E 2 →L[ℝ] E 2 →L[ℝ] ℝ => X v w) (h q hqB hq)
      change δ * g.inner q v w = g.inner q v w - gam F q v w
      rw [h1]
      ring
    · exact hTen_out hqB

lemma hTen_pos (hδ : 0 < δ) {q : M}
    (h : q ∉ B → ∀ v : TangentSpace (𝓡 2) q, v ≠ 0 → gam F q v v < g.inner q v v)
    {v : TangentSpace (𝓡 2) q} (hv : v ≠ 0) : 0 < hTen g F B δ q v v := by
  by_cases hq : q ∈ B
  · rw [hTen_in hq]
    exact mul_pos hδ (g.pos q v hv)
  · rw [hTen_out hq]
    exact sub_pos.2 (h hq v hv)

end Deficit

section List

variable {g : Met M} {φ : OpenPartialHomeomorph M (E 2)} {a θ r₀ r₁ δ : ℝ} {N : ℕ}
  {d : Fin N → CoordDisk M} {b : Fin N → M → ℝ} {ψ : M → ℝ} {U C : Set M} {F : M → E 4}

/-- The scaled bump functions. -/
noncomputable def scaledBump (δ : ℝ) (b : Fin N → M → ℝ) (i : Fin N) (q : M) : ℝ := √δ * b i q

omit [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] in
lemma scaledBump_sq (hδ : 0 < δ) (i : Fin N) (q : M) : scaledBump δ b i q ^ 2 = δ * b i q ^ 2 := by
  rw [scaledBump, mul_pow, Real.sq_sqrt hδ.le]

omit [IsManifold (𝓡 2) ∞ M] in
lemma fixedList_scaled (h : FixedList d b U) (hδ : 0 < δ) : FixedList d (scaledBump δ b) U where
  position := h.position
  fields := h.fields
  smooth_b i := contMDiff_const.mul (h.smooth_b i)
  pos_b i q hq := mul_pos (Real.sqrt_pos.2 hδ) (h.pos_b i q hq)
  zero_b i q hq := by rw [scaledBump, h.zero_b i q hq, mul_zero]
  spanning := h.spanning

omit [IsManifold (𝓡 2) ∞ M] in
lemma sum_scaled (hδ : 0 < δ) (S : Finset (Fin N)) (q : M) (v w : TangentSpace (𝓡 2) q) :
    (∑ i ∈ S, (d i).sq fun q => scaledBump δ b i q ^ 2) q v w =
      δ * (∑ i ∈ S, (d i).sq fun q => b i q ^ 2) q v w := by
  have h1 : ∀ c : Fin N → M → ℝ, (∑ i ∈ S, (d i).sq (c i)) q v w =
      ∑ i ∈ S, c i q * ((d i).dxL q v * (d i).dxL q w) := fun c => by
    simp only [Finset.sum_apply, sum_apply]
    rfl
  rw [h1, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scaledBump_sq hδ, mul_assoc]

/-- The equation for the metric on the inner ball. -/
lemma metric_in (hδ : 0 < δ) {q : M} (hB : q ∈ C) (h : ∀ v w : TangentSpace (𝓡 2) q,
      gam F q v w = g.inner q v w - δ * ringTen g d b ψ q v w) :
    g.inner q = (gam F + ∑ i, (d i).sq fun q => scaledBump δ b i q ^ 2) q + ψ q • hTen g F C δ q := by
  rw [hTen_in hB]
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have h1 : ringTen g d b ψ q v w =
      (∑ i, (d i).sq fun q => b i q ^ 2) q v w + ψ q * g.inner q v w := rfl
  change g.inner q v w = gam F q v w + (∑ i, (d i).sq fun q => scaledBump δ b i q ^ 2) q v w +
    ψ q * (δ * g.inner q v w)
  rw [h v w, h1, sum_scaled hδ]
  ring

/-- The equation for the metric off the inner ball. -/
lemma metric_out (hδ : 0 < δ) {q : M} (hB : q ∉ C) (hψ : ψ q = 1)
    (h : (∑ i, (d i).sq fun q => b i q ^ 2) q = 0) :
    g.inner q = (gam F + ∑ i, (d i).sq fun q => scaledBump δ b i q ^ 2) q + ψ q • hTen g F C δ q := by
  rw [hTen_out hB]
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have h1 : (∑ i, (d i).sq fun q => b i q ^ 2) q v w = 0 := by rw [h]; rfl
  change g.inner q v w = gam F q v w + (∑ i, (d i).sq fun q => scaledBump δ b i q ^ 2) q v w +
    ψ q * (g.inner q v w - gam F q v w)
  rw [sum_scaled hδ, h1, hψ]
  ring

/-- The partial metrics of the list are `g + δ S`. -/
lemma partial_eq (hδ : 0 < δ) {q : M} (h : ∀ v w : TangentSpace (𝓡 2) q,
      gam F q v w = g.inner q v w - δ * ringTen g d b ψ q v w) (S : Finset (Fin N)) :
    (gam F + ∑ j ∈ S, (d j).sq fun q => scaledBump δ b j q ^ 2) q =
      shifted (fun q => g.inner q) ((∑ j ∈ S, (d j).sq fun q => b j q ^ 2) - ringTen g d b ψ) δ q := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  change gam F q v w + (∑ i ∈ S, (d i).sq fun q => scaledBump δ b i q ^ 2) q v w = g.inner q v w +
    δ * ((∑ i ∈ S, (d i).sq fun q => b i q ^ 2) q v w - ringTen g d b ψ q v w)
  rw [h v w, sum_scaled hδ]
  ring

end List

end SurfaceEmbedding.LocalCore
