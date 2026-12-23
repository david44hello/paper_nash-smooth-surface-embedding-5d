-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Core
public import SurfaceEmbedding.Proofs.ResidualCurvature
public import SurfaceEmbedding.Proofs.TensorBasics

@[expose] public section

/-!
# The choice of the centres

The curvature is continuous in a chart. So a surface with negative curvature at one point has any finite
number of points with negative curvature, and they have disjoint neighbourhoods.
-/

namespace SurfaceEmbedding.CoreAssembly

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

/-- The curvature of a smooth metric matrix is continuous. -/
lemma continuousOn_curvLocal {G : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {W : Set (E 2)} (hW : IsOpen W)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) W) (hdet : ∀ y ∈ W, (G y).det ≠ 0) :
    ContinuousOn (curvLocal G) W := by
  have h1 : ∀ k i j, ContinuousOn (christoffel G k i j) W := fun k i j =>
    (Residual.contDiffOn_christoffel hW hG hdet k i j).continuousOn
  have h2 : ∀ m k i j, ContinuousOn (pd m (christoffel G k i j)) W := fun m k i j =>
    (Residual.contDiffOn_pd hW (Residual.contDiffOn_christoffel hW hG hdet k i j) m).continuousOn
  have h3 : ContinuousOn (fun x => (G x).det) W := by
    simp only [Matrix.det_fin_two]
    exact (((hG 0 0).continuousOn.mul (hG 1 1).continuousOn).sub
      ((hG 0 1).continuousOn.mul (hG 1 0).continuousOn))
  refine ContinuousOn.div ?_ h3 hdet
  refine continuousOn_finsetSum _ fun l _ => ContinuousOn.mul ?_ (hG l 0).continuousOn
  refine ((h2 0 l 1 1).sub (h2 1 l 0 1)).add (continuousOn_finsetSum _ fun m _ => ?_)
  exact ((h1 m 1 1).mul (h1 l 0 m)).sub ((h1 m 0 1).mul (h1 l 1 m))

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

lemma isPos_met (g : Met M) : IsPos (fun p => g.inner p : Ten M) := fun p v hv => g.pos p v hv

/-- Any number of points with negative curvature. -/
theorem exists_centres (hcur : CurvatureInvariance.{u}) (g : Met M) {p : M} (hK : gaussK g p < 0)
    (m : ℕ) : ∃ c : Fin m → M, Function.Injective c ∧ ∀ i, gaussK g (c i) < 0 := by
  set φ := chartAt (E 2) p with hφ
  have hm : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hS : IsSmoothSym (fun p => g.inner p : Ten M) := isSmoothSym_met g
  have hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => metMat g φ x i j) φ.target := hS.2 φ hm
  have hdet : ∀ y ∈ φ.target, (metMat g φ y).det ≠ 0 := fun y hy =>
    ((isPos_met g).posDef_tenMat hS.1 hm hy).det_pos.ne'
  have hc := continuousOn_curvLocal φ.open_target hG hdet
  have hx : φ p ∈ φ.target := mem_chart_target (E 2) p
  have hn : {x | x ∈ φ.target ∧ curvLocal (metMat g φ) x < 0} ∈ 𝓝 (φ p) := by
    filter_upwards [φ.open_target.mem_nhds hx,
      (hc.continuousAt (φ.open_target.mem_nhds hx)).eventually_lt_const hK] with x h1 h2
      using ⟨h1, h2⟩
  have hinf := infinite_of_mem_nhds (φ p) hn
  let f := hinf.natEmbedding
  refine ⟨fun i => φ.symm (f i), fun i j hij => ?_, fun i => ?_⟩
  · have h1 := φ.symm.injOn (f i).2.1 (f j).2.1 hij
    exact Fin.ext (f.injective (Subtype.ext h1))
  · have h1 := (f i).2
    rw [hcur M g φ hm _ (φ.map_target h1.1), φ.right_inv h1.1]
    exact h1.2

omit [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] in
/-- Finitely many different points have pairwise disjoint open neighbourhoods. -/
theorem exists_neighbourhoods [T2Space M] {m : ℕ} {c : Fin m → M} (hc : Function.Injective c) :
    ∃ W : Fin m → Set M, (∀ i, IsOpen (W i) ∧ c i ∈ W i) ∧ ∀ i j, i ≠ j → Disjoint (W i) (W j) := by
  obtain ⟨U, hU, hd⟩ := (finite_range c).t2_separation
  exact ⟨fun i => U (c i), fun i => ⟨(hU _).2, (hU _).1⟩,
    fun i j hij => hd (mem_range_self i) (mem_range_self j) (hc.ne hij)⟩

end SurfaceEmbedding.CoreAssembly
