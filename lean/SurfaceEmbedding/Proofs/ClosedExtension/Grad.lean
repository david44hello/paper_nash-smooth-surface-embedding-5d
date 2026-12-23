-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Tensors

@[expose] public section

/-!
# The gradient of a linear form in the image of an injective linear map

For an injective linear map `A : ℝ² → ℝⁿ` and a linear form `l` on `ℝ²` there is a unique vector `u` in
the image of `A` with `⟨u, A v⟩ = l v`. It depends smoothly on `A` and `l`.
-/

namespace SurfaceEmbedding.ClosedExtension

open Set Topology Filter Module
open scoped ContDiff

variable {n : ℕ}

/-- The vector `u` in the image of `A` with `⟨u, A v⟩ = l v`. -/
noncomputable def gradVec (A : E 2 →L[ℝ] E n) (l : E 2 →L[ℝ] ℝ) : E n :=
  A ((pullInner A).inverse l)

theorem pullInner_apply (A : E 2 →L[ℝ] E n) (v w : E 2) :
    pullInner A v w = inner ℝ (A v) (A w) := rfl

theorem finrank_dual_plane : finrank ℝ (E 2) = finrank ℝ (E 2 →L[ℝ] ℝ) := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E 2) (F' := ℝ)).finrank_eq]
  exact (Subspace.dual_finrank_eq (K := ℝ) (V := E 2)).symm

theorem isInvertible_pullInner {A : E 2 →L[ℝ] E n} (hA : Function.Injective A) :
    (pullInner A).IsInvertible := by
  have hi : Function.Injective (pullInner A).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : inner ℝ (A v) (A v) = 0 := congrArg (fun l : E 2 →L[ℝ] ℝ => l v) hv
    exact hA ((inner_self_eq_zero.1 h1).trans (map_zero A).symm)
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hi finrank_dual_plane).toContinuousLinearEquiv, rfl⟩

theorem inner_gradVec {A : E 2 →L[ℝ] E n} (hA : Function.Injective A) (l : E 2 →L[ℝ] ℝ) (v : E 2) :
    inner ℝ (gradVec A l) (A v) = l v := by
  have h1 := (isInvertible_pullInner hA).self_apply_inverse l
  exact congrArg (fun l : E 2 →L[ℝ] ℝ => l v) h1

theorem gradVec_unique {A : E 2 →L[ℝ] E n} (hA : Function.Injective A) {l : E 2 →L[ℝ] ℝ} {z : E 2}
    (hz : ∀ v, inner ℝ (A z) (A v) = l v) : A z = gradVec A l := by
  have h1 : inner ℝ (A (z - (pullInner A).inverse l)) (A (z - (pullInner A).inverse l)) = 0 := by
    rw [map_sub A z, inner_sub_left, ← map_sub A z, hz]
    exact sub_eq_zero.2 (inner_gradVec hA l _).symm
  rw [inner_self_eq_zero, map_sub, sub_eq_zero] at h1
  exact h1

/-- The vector does not depend on the coordinates of `ℝ²`. -/
theorem gradVec_comp {A : E 2 →L[ℝ] E n} (hA : Function.Injective A) (l : E 2 →L[ℝ] ℝ)
    {B : E 2 →L[ℝ] E 2} (hB : Function.Bijective B) :
    gradVec (A.comp B) (l.comp B) = gradVec A l := by
  obtain ⟨z, hz⟩ := hB.2 ((pullInner A).inverse l)
  have h1 : (A.comp B) z = gradVec A l := congrArg A hz
  rw [← h1]
  refine (gradVec_unique (A := A.comp B) (hA.comp hB.1) fun v => ?_).symm
  rw [h1]
  exact inner_gradVec hA l (B v)

theorem gradVec_zero (A : E 2 →L[ℝ] E n) : gradVec A 0 = 0 := by simp [gradVec]

theorem contDiff_pullInner : ContDiff ℝ ∞ (pullInner : (E 2 →L[ℝ] E n) → _) := by
  refine contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2 fun w => ?_
  simp only [pullInner_apply]
  exact (contDiff_id.clm_apply contDiff_const).inner ℝ (contDiff_id.clm_apply contDiff_const)

/-- The vector depends smoothly on `A` and `l`. -/
theorem contDiffAt_gradVec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V → E 2 →L[ℝ] E n} {l : V → E 2 →L[ℝ] ℝ} {z : V} (hA : ContDiffAt ℝ ∞ A z)
    (hl : ContDiffAt ℝ ∞ l z) (hi : Function.Injective (A z)) :
    ContDiffAt ℝ ∞ (fun y => gradVec (A y) (l y)) z := by
  have h1 : ContDiffAt ℝ ∞ (fun y => pullInner (A y)) z := contDiff_pullInner.contDiffAt.comp z hA
  have h2 : ContDiffAt ℝ ∞ (fun y => (pullInner (A y)).inverse) z :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse) z
      (isInvertible_pullInner hi).contDiffAt_map_inverse h1
  exact hA.clm_apply (h2.clm_apply hl)

end SurfaceEmbedding.ClosedExtension
