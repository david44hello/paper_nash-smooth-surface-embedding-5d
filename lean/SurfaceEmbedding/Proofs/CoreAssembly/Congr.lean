-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Core
public import SurfaceEmbedding.Proofs.MeanCurvature

@[expose] public section

/-!
# The conditions at a centre depend only on the map near the centre
-/

namespace SurfaceEmbedding.CoreAssembly

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

section Germs

lemma dmap_congr {n : ℕ} {F F' : M → E n} {q : M} (h : F =ᶠ[𝓝 q] F') : dmap F q = dmap F' q :=
  h.mfderiv_eq

lemma gam_congr {n : ℕ} {F F' : M → E n} {q : M} (h : F =ᶠ[𝓝 q] F') : gam F q = gam F' q :=
  congrArg (fun A : E 2 →L[ℝ] E n => pullInner A) (dmap_congr h)

lemma normalSpace_congr {F F' : M → E 4} {q : M} (h : F =ᶠ[𝓝 q] F') :
    normalSpace F q = normalSpace F' q := by
  simp only [normalSpace, dmap_congr h]

omit [ChartedSpace (E 2) M] in
lemma read_congr {X : Type*} {F F' : M → X} {q : M} (h : F =ᶠ[𝓝 q] F')
    {φ : OpenPartialHomeomorph M (E 2)} (hq : q ∈ φ.source) :
    F ∘ φ.symm =ᶠ[𝓝 (φ q)] F' ∘ φ.symm :=
  (φ.tendsto_symm hq).eventually h

lemma secondForm_congr {F F' : M → E 4} {q : M} (h : F =ᶠ[𝓝 q] F') :
    secondForm F q = secondForm F' q := by
  have h1 := read_congr h (mem_chart_source (E 2) q)
  funext v w
  simp only [secondForm, secondFormIn, normalSpace_congr h, h1.fderiv.fderiv_eq]

lemma crossTest_congr {F F' : M → E 4} {q : M} (h : F =ᶠ[𝓝 q] F') (v w : E 2) :
    crossTest F q v w = crossTest F' q v w := by
  simp only [crossTest, secondForm_congr h]

lemma hess_congr (d : CoordDisk M) {T T' : Ten M} {q : M} (h : ∀ᶠ x in 𝓝 q, T x = T' x)
    (hq : q ∈ d.coord.source) : d.hess T q = d.hess T' q := by
  have h1 : tenMat T d.coord =ᶠ[𝓝 (d.coord q)] tenMat T' d.coord := by
    filter_upwards [(d.coord.tendsto_symm hq).eventually h] with x hx
    simp only [tenMat, hx]
  rw [CoordDisk.hess, CoordDisk.hess, christoffel_congr h1]

lemma quadZero_congr {F F' τ : M → E 4} {p : M} {s : ℝ} (h : F =ᶠ[𝓝 p] F')
    (hq : QuadZero F τ p s) : QuadZero F' τ p s := by
  obtain ⟨φ, hφ, hp, h0, κ, hκ, ν₁, ν₂, h1, h2, h3, h4, h5, h6, h7⟩ := hq
  have h8 : fderiv ℝ (F ∘ φ.symm) 0 = fderiv ℝ (F' ∘ φ.symm) 0 := by
    have := read_congr h hp
    rw [h0] at this
    exact this.fderiv_eq
  rw [normalSpace_congr h] at h1 h2
  rw [h8] at h6
  exact ⟨φ, hφ, hp, h0, κ, hκ, ν₁, ν₂, h1, h2, h3, h4, h5, h6, h7⟩

end Germs

lemma circle_subset (d : CoordDisk M) : d.circle ⊆ d.closedDisk :=
  image_mono Metric.sphere_subset_closedBall

lemma carrier_subset (d : CoordDisk M) : d.carrier ⊆ d.closedDisk :=
  image_mono Metric.ball_subset_closedBall

lemma isOpen_carrier (d : CoordDisk M) : IsOpen d.carrier :=
  d.round.isOpen_image_symm_of_subset_target Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans d.closedBall_subset)

variable [IsManifold (𝓡 2) ∞ M]

/-- The conditions at a centre pass to a map that agrees on `W`. -/
lemma coreAt_congr {g : Met M} {F F' : M → E 4} {s : ℝ} {p : M} {W : Set M} {D : CoordDisk M} {N : ℕ}
    {d : Fin N → CoordDisk M} {b : Fin N → M → ℝ} {ψ : M → ℝ} {h : Ten M} {U V : Set M}
    {τ : M → E 4} (hW : IsOpen W) (hF : ∀ q ∈ W, F q = F' q)
    (hc : CoreAt g F s p W D d b ψ h U V τ) : CoreAt g F' s p W D d b ψ h U V τ := by
  have hg : ∀ q ∈ W, F =ᶠ[𝓝 q] F' := fun q hq => by
    filter_upwards [hW.mem_nhds hq] with x hx using hF x hx
  have hDW : D.carrier ⊆ W := (carrier_subset D).trans hc.disk_subset
  have hdW : ∀ i, (d i).closedDisk ⊆ W := fun i => (hc.list_subset i).trans hDW
  refine { hc with
    metric := fun q hq => ?_
    hess := fun i q hq => ?_
    normal := ⟨hc.normal.1, fun q hq v => ?_⟩
    quad := quadZero_congr (hg p (hDW hc.center)) hc.quad
    nonzero := fun q hq => ?_
    pairing := fun i q hq => ?_
    cross := fun i j hij q hq => ?_ }
  · rw [hc.metric q hq, Pi.add_apply, Pi.add_apply, gam_congr (hg q hq)]
  · rw [← hess_congr (d i) (T := gam F + ∑ j with j < i, (d j).sq fun q => b j q ^ 2) ?_
      ((d i).image_subset hq)]
    · exact hc.hess i q hq
    · filter_upwards [hW.mem_nhds (hdW i hq)] with x hx
      rw [Pi.add_apply, Pi.add_apply, gam_congr (hg x hx)]
  · rw [← dmap_congr (hg q (hc.V_subset hq))]
    exact hc.normal.2 q hq v
  · rw [← secondForm_congr (hg q (hDW hq))]
    exact hc.nonzero q hq
  · rw [← secondForm_congr (hg q (hdW i (circle_subset _ hq)))]
    exact hc.pairing i q hq
  · rw [← crossTest_congr (hg q (hdW i (circle_subset _ hq.1)))]
    exact hc.cross i j hij q hq

end SurfaceEmbedding.CoreAssembly
