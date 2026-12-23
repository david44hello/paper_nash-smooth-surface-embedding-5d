-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Steps
public import SurfaceEmbedding.Defs.All
public import SurfaceEmbedding.Proofs.Isotopy
public import SurfaceEmbedding.Proofs.Join
public import SurfaceEmbedding.Proofs.ClosedModels.Descent
public import SurfaceEmbedding.Proofs.ClosedModels.Shapes

@[expose] public section

/-!
# The sphere, the torus and the Klein bottle in `ℝ⁴`, with a unit normal field
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

namespace ClosedModels

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The inclusion of `ℝ³` in `ℝ⁴`. -/
noncomputable def incl : E 3 →L[ℝ] E 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![x 0, x 1, x 2, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

theorem incl_apply (x : E 3) : incl x = WithLp.toLp 2 ![x 0, x 1, x 2, 0] := rfl

theorem injective_incl : Function.Injective incl := by
  intro x y h
  rw [incl_apply, incl_apply] at h
  ext i
  fin_cases i
  · exact congrArg (fun v : E 4 => v 0) h
  · exact congrArg (fun v : E 4 => v 1) h
  · exact congrArg (fun v : E 4 => v 2) h

theorem inner_incl_e3 (x : E 3) : inner ℝ (incl x) e3 = 0 := by
  rw [incl_apply, e3, EuclideanSpace.inner_single_right]
  simp

/-- An embedding in `ℝ³` gives an embedding in `ℝ⁴` with a constant unit normal. -/
theorem exists_of_space {f : M → E 3} (hf : SmEmb f) :
    ∃ f n : M → E 4, SmEmb f ∧ IsUnitNormalOn f n univ := by
  have hd : ∀ (p : M) (v : TangentSpace (𝓡 2) p),
      dmap (fun p => incl (f p)) p v = incl (dmap f p v) := dmap_clm_comp incl hf.1.1
  refine ⟨fun p => incl (f p), fun _ => e3, ⟨⟨incl.contDiff.contMDiff.comp hf.1.1, fun p v w h => ?_⟩,
    ?_⟩, ⟨contMDiffOn_const, fun p _ v => ?_⟩, fun p _ => ?_⟩
  · exact hf.1.2 p (injective_incl ((hd p v).symm.trans (h.trans (hd p w))))
  · exact (LinearMap.isClosedEmbedding_of_injective (f := incl.toLinearMap)
      (LinearMap.ker_eq_bot.2 injective_incl)).isEmbedding.comp hf.2
  · rw [hd]
    exact inner_incl_e3 _
  · simp [e3]

/-- The unit sphere of `ℝ³`. -/
abbrev Sph : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1

/-- A surface diffeomorphic to the sphere embeds in `ℝ³`. -/
theorem exists_of_sphere (Φ : Diffeomorph (𝓡 2) (𝓡 2) M Sph ∞) : ∃ f : M → E 3, SmEmb f := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩
  have h1 : ContMDiff (𝓡 2) (𝓡 3) ∞ ((↑) : Sph → E 3) :=
    contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (2 + 1)))
  refine ⟨fun p => (Φ p : E 3), ⟨h1.comp Φ.contMDiff, fun p => ?_⟩,
    IsEmbedding.subtypeVal.comp Φ.toHomeomorph.isEmbedding⟩
  have h2 : dmap (fun p => (Φ p : E 3)) p = (mfderiv (𝓡 2) (𝓡 3) ((↑) : Sph → E 3) (Φ p)).comp
      (mfderiv (𝓡 2) (𝓡 2) Φ p) :=
    mfderiv_comp p ((h1 (Φ p)).mdifferentiableAt (by simp))
      ((Φ.contMDiff p).mdifferentiableAt (by simp))
  have h3 : Function.Injective (mfderiv (𝓡 2) (𝓡 3) ((↑) : Sph → E 3) (Φ p)) :=
    injective_mvfderiv_subtypeVal_sphere (E := EuclideanSpace ℝ (Fin (2 + 1))) (n := 2) (Φ p)
  have h4 : Function.Injective (mfderiv (𝓡 2) (𝓡 2) Φ p) := by
    obtain ⟨A, hA⟩ := (Φ.isLocalDiffeomorph p).isInvertible_mfderiv (by simp)
    rw [← hA]
    exact A.injective
  rw [h2]
  exact h3.comp h4

end ClosedModels

open ClosedModels in
/-- The starting embeddings of closed surfaces, from Gauss-Bonnet with the classification and from
Whitney's theorem. The Klein bottle is embedded by an explicit formula. -/
theorem closedStart (hN : NonnegativelyCurvedSurfaces.{u}) (hW : WhitneyClosedSurfaces.{u}) :
    ClosedStart.{u} := by
  intro M _ _ _ _ _ _ _
  refine ⟨hW M, fun g hg hRP => ?_⟩
  rcases hN M g hg with ⟨⟨Φ⟩⟩ | ⟨⟨h⟩⟩ | h | h
  · obtain ⟨f, hf⟩ := exists_of_sphere Φ
    exact exists_of_space hf
  · exact (hRP.false h).elim
  · exact exists_of_quotient h contDiff_torusMap torus_eq_iff torus_immersion
  · exact exists_of_quotient h contDiff_kleinMap klein_eq_iff klein_immersion

end SurfaceEmbedding
