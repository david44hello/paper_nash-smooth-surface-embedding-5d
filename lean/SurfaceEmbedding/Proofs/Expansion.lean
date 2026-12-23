-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Expansion.Surface

@[expose] public section

/-!
# The finite periodic expansion of the metric of the fast map

For a velocity loop and every `n ≥ 2` there are periodic correctors `U₁, …, Uₙ`, given by operators that are
polynomial above order two, such that the coefficients of the orders `1, …, n - 1` of the metric of
`G + ∑ zʲ Uⱼ(G; x/z)` do not depend on the phase. The proof:

* `Expansion/Param.lean`, `Mean.lean`, `Coef.lean`: smooth periodic coefficients, their means, primitives and
  derivatives;
* `Expansion/Quantity.lean`, `Deriv.lean`: the quantities that are given by operators are closed under sums,
  products, derivatives, means and primitives;
* `Expansion/Frame.lean`, `Step.lean`: the linear equations for one corrector;
* `Expansion/Recursion.lean`, `Planar.lean`: the recursion, and the metric in coordinates;
* `Expansion/Surface.lean`: the extension by zero to the surface.
-/

namespace SurfaceEmbedding

open Set Topology Filter Manifold
open scoped ContDiff Manifold

universe u

namespace Expansion

open RealizationCq (osc)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F : M → E 4} {d : CoordDisk M}
  {a : M → ℝ}

section Operators

variable (V : VelocityLoop F d a)

/-- The first corrector as an operator. -/
noncomputable def firstOp : JetOp d V.N (E 4) where
  terms := [⟨fun j => prim (osc V j), []⟩]
  smooth t ht := by
    obtain rfl := List.mem_singleton.1 ht
    exact ((coef_osc V).prim V.isOpen_N).smooth
  periodic t ht := by
    obtain rfl := List.mem_singleton.1 ht
    exact ((coef_osc V).prim V.isOpen_N).periodic
  support t ht := by
    obtain rfl := List.mem_singleton.1 ht
    exact ((coef_osc V).prim V.isOpen_N).vanish

theorem eval_firstOp (G : E 2 → E 4) (x : E 2) (θ : ℝ) : (firstOp V).eval G x θ = firstU V G x θ := by
  simp [firstOp, JetOp.eval, JetTerm.eval, firstU]

/-- The phase derivative of the first corrector is `V - v`. -/
theorem hasDerivAt_firstOp {G : E 2 → E 4} {x : E 2} (h : (x, jet G x) ∈ V.N) (θ : ℝ) :
    HasDerivAt (fun t => (firstOp V).eval G x t) (V.V (x, jet G x) θ - loopMean (x, jet G x)) θ := by
  have h1 := hasDerivAt_prim (continuous_osc V h) θ
  rw [mean_osc V h, sub_zero] at h1
  exact h1.congr_of_eventuallyEq (.of_forall fun t => eval_firstOp V G x t)

variable {V} {n : ℕ} {u : ℕ → Qty (E 4)}

/-- The operators of the correctors. -/
theorem Stage.exists_U (hu : Stage V n u) : ∃ U : ℕ → JetOp d V.N (E 4), U 1 = firstOp V ∧
    ∀ i G x θ, Good V.N G x → (U (i + 1)).eval G x θ = u i G x θ := by
  choose B hB using fun i => (hu.op i).exists_jetOp
  refine ⟨fun j => if j = 1 then firstOp V else B (j - 1), ite_eq_left rfl, fun i G x θ hG => ?_⟩
  change (if i + 1 = 1 then firstOp V else B (i + 1 - 1)).eval G x θ = _
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [ite_eq_left (zero_add 1), eval_firstOp, hu.first]
  · rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    exact hB i G x θ hG

/-- The operators of the metric coefficients. -/
theorem Stage.exists_A (hu : Stage V n u) (hZ : Coef.Thick V.N (offDisk d)) :
    ∃ A : ℕ → JetOp d V.N (Fin 2 → Fin 2 → ℝ), (∀ r, (A r).IsSym) ∧
      ∀ r, 1 ≤ r → ∀ G x θ, Good V.N G x → (A r).eval G x θ = qMet u r G x θ := by
  have h1 : ∀ r, ∃ A : JetOp d V.N (Fin 2 → Fin 2 → ℝ), A.IsSym ∧
      (1 ≤ r → ∀ G x θ, Good V.N G x → A.eval G x θ = qMet u r G x θ) := by
    intro r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · obtain ⟨A, hA, -⟩ := exists_jetOp_sym (f := fun _ _ _ => 0)
        (IsOp.zero (N := V.N) (Z := offDisk d)) fun _ _ _ => map_zero symL
      exact ⟨A, hA, fun h => by omega⟩
    · obtain ⟨A, hA, hA'⟩ := exists_jetOp_sym (isOp_qMet V.isOpen_N hZ hu.op hr)
        fun _ _ _ => symL_symMat _ _ _
      exact ⟨A, hA, fun _ => hA'⟩
  choose A hA hA' using h1
  exact ⟨A, hA, hA'⟩

end Operators

section Identity

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] {V : VelocityLoop F d a} {n : ℕ} {u : ℕ → Qty (E 4)}
  {U : ℕ → JetOp d V.N (E 4)} {A : ℕ → JetOp d V.N (Fin 2 → Fin 2 → ℝ)} {G : M → E 4}

/-- The metric of the fast map at a point of the closed disk, in the coordinates of the disk. -/
theorem metric_in (hu : Stage V n u) (hn : 1 ≤ n)
    (hU : ∀ i G x θ, Good V.N G x → (U (i + 1)).eval G x θ = u i G x θ)
    (hA : ∀ r, 1 ≤ r → ∀ G x θ, Good V.N G x → (A r).eval G x θ = qMet u r G x θ) (hG : Smooth G)
    (h : ∀ p ∈ d.closedDisk, (d.coord p, jet (d.read G) (d.coord p)) ∈ V.N) {z : ℝ} (hz : z ≠ 0) {x : E 2}
    (hx : x ∈ d.coord.target) (hp : d.coord.symm x ∈ d.closedDisk) (i j : Fin 2) :
    tenMat (gam (fastMap U n z G)) d.coord x i j =
      tenMat ((d.sq fun p => a p ^ 2) + pertMetric A (n - 1) z G +
        ∑ r ∈ Finset.Icc n (2 * n), z ^ r • d.toTen ((A r).ext G (d.phase z))) d.coord x i j := by
  have h1 := h _ hp
  rw [d.coord.right_inv hx] at h1
  have hGx : Good V.N (d.read G) x := good_read hG hx h1
  have h2 := hu.metric hn hGx hz (read_fastMap V.isOpen_N hu.op hU hx hGx z) i j
  have h3 : ∀ r, 1 ≤ r → ∀ θ : M → ℝ, (A r).ext G θ (d.coord.symm x) i j =
      qMet u r (d.read G) x (θ (d.coord.symm x)) i j := fun r hr θ => by
    rw [ext_apply hx hp, hA r hr _ _ _ hGx]
  rw [SurfaceEmbedding.tenMat_gam (smooth_fast V.isOpen_N hu.op hU hG h z) d.coord_mem hx]
  refine h2.trans ?_
  rw [pertMetric, tenMat_add, tenMat_add, tenMat_add]
  simp only [Matrix.add_apply]
  rw [tenMat_sum, tenMat_sum, tenMat_sq_self _ hx, SurfaceEmbedding.tenMat_gam hG d.coord_mem hx,
    ← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun r hr => ?_))
    (Finset.sum_congr rfl fun r hr => ?_)
  · rw [tenMat_const_smul, tenMat_toTen_self _ hx, h3 r (Finset.mem_Icc.1 hr).1]
  · rw [tenMat_const_smul, tenMat_toTen_self _ hx, h3 r (hn.trans (Finset.mem_Icc.1 hr).1),
      CoordDisk.phase, d.coord.right_inv hx]

omit [IsManifold (𝓡 2) ∞ M] in
/-- The metric of the fast map off the closed disk. -/
theorem metric_out (ha : ∀ p ∉ d.carrier, a p = 0) {z : ℝ} {p : M} (hp : p ∉ d.closedDisk) :
    gam (fastMap U n z G) p = ((d.sq fun p => a p ^ 2) + pertMetric A (n - 1) z G +
      ∑ r ∈ Finset.Icc n (2 * n), z ^ r • d.toTen ((A r).ext G (d.phase z))) p := by
  have h1 : fastMap U n z G =ᶠ[𝓝 p] G := by
    filter_upwards [(Oblique.isCompact_closedDisk d).isClosed.isOpen_compl.mem_nhds hp] with q hq
    rw [fastMap, Finset.sum_eq_zero fun j _ => by rw [ext_apply_out hq, smul_zero], add_zero]
  have h2 : ∀ (r : ℕ) (θ : M → ℝ), (z ^ r • d.toTen ((A r).ext G θ)) p = 0 := fun r θ => by
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun v' => ?_
    change z ^ r * d.toTen ((A r).ext G θ) p v v' = 0
    rw [toTen_eq_zero (ext_apply_out hp)]
    exact mul_zero _
  have h3 : gam (fastMap U n z G) p = gam G p := by
    have h4 : dmap (fastMap U n z G) p = dmap G p := by
      rw [dmap, dmap, h1.mfderiv_eq]
      rfl
    rw [gam, gam, h4]
  have h4 : (fun p => a p ^ 2) p = 0 := by
    change a p ^ 2 = 0
    rw [ha p fun h => hp (Oblique.carrier_subset d h), zero_pow two_ne_zero]
  rw [h3, pertMetric, Pi.add_apply, Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_eq_zero fun r _ => h2 r _, Finset.sum_eq_zero fun r _ => h2 r _, sq_apply_zero (d := d) (c := fun p => a p ^ 2) h4,
    add_zero, add_zero]
  exact (zero_add (gam G p)).symm

end Identity

end Expansion

open Expansion in
/-- **Finite periodic expansion.** For a velocity loop and every `n ≥ 2` there are periodic correctors such that
the metric of the fast map is `a² dx²` plus a perturbed metric without phase, up to the order `n`. -/
theorem periodicExpansion : PeriodicExpansion.{u} := by
  intro M _ _ _ _ _ _ F d a V _ _ ha _ ha0 n hn
  have hZ := thick_offDisk V.N_subset
  obtain ⟨u, hu⟩ := exists_stage (V := V) ha hZ n (by omega)
  obtain ⟨U, hU1, hU⟩ := hu.exists_U
  obtain ⟨A, hAs, hA⟩ := hu.exists_A hZ
  refine ⟨U, A, A, hAs, fun G x θ h => by rw [hU1]; exact hasDerivAt_firstOp V h θ, fun G hG h z hz => ?_⟩
  refine ten_ext fun p => ?_
  by_cases hp : p ∈ d.closedDisk
  · have hps := d.image_subset hp
    refine ⟨d.coord, d.coord_mem, hps, ?_⟩
    ext i j
    exact metric_in hu (by omega) hU hA hG h hz.ne' (d.coord.map_source hps)
      (by rwa [d.coord.left_inv hps]) i j
  · have hps := mem_chart_source (E 2) p
    refine ⟨chartAt (E 2) p, IsManifold.chart_mem_maximalAtlas p, hps, ?_⟩
    ext i j
    have h1 := metric_out (U := U) (A := A) (G := G) (n := n) (z := z) ha0
      (p := (chartAt (E 2) p).symm (chartAt (E 2) p p)) (by rwa [(chartAt (E 2) p).left_inv hps])
    rw [tenMat_apply, tenMat_apply, h1]

end SurfaceEmbedding
