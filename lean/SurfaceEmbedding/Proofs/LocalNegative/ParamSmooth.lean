-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.ResidualCurvature

@[expose] public section

/-!
# Christoffel symbols and curvature of a smooth family of metrics
-/

namespace SurfaceEmbedding.LocalNegative

open Set Topology
open scoped ContDiff

variable {S : Set ℝ} {W : Set (E 2)}

/-- Joint smoothness in the parameter and the position. -/
def Joint (S : Set ℝ) (W : Set (E 2)) (φ : ℝ → E 2 → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => φ q.1 q.2) (S ×ˢ W)

lemma Joint.slice {φ : ℝ → E 2 → ℝ} (h : Joint S W φ) {δ : ℝ} (hδ : δ ∈ S) :
    ContDiffOn ℝ ∞ (φ δ) W :=
  ContDiffOn.comp (g := fun q : ℝ × E 2 => φ q.1 q.2) (f := fun x : E 2 => (δ, x)) h
    (by fun_prop) fun _ hx => ⟨hδ, hx⟩

lemma Joint.add {φ ψ : ℝ → E 2 → ℝ} (h : Joint S W φ) (k : Joint S W ψ) :
    Joint S W fun δ x => φ δ x + ψ δ x := ContDiffOn.add h k

lemma Joint.sub {φ ψ : ℝ → E 2 → ℝ} (h : Joint S W φ) (k : Joint S W ψ) :
    Joint S W fun δ x => φ δ x - ψ δ x := ContDiffOn.sub h k

lemma Joint.mul {φ ψ : ℝ → E 2 → ℝ} (h : Joint S W φ) (k : Joint S W ψ) :
    Joint S W fun δ x => φ δ x * ψ δ x := ContDiffOn.mul h k

lemma Joint.neg {φ : ℝ → E 2 → ℝ} (h : Joint S W φ) : Joint S W fun δ x => -φ δ x :=
  ContDiffOn.neg h

lemma Joint.div {φ ψ : ℝ → E 2 → ℝ} (h : Joint S W φ) (k : Joint S W ψ)
    (h0 : ∀ δ ∈ S, ∀ x ∈ W, ψ δ x ≠ 0) : Joint S W fun δ x => φ δ x / ψ δ x :=
  ContDiffOn.div h k fun _ hq => h0 _ hq.1 _ hq.2

lemma Joint.const (c : ℝ) : Joint S W fun _ _ => c := contDiffOn_const

lemma Joint.sum {ι : Type*} {s : Finset ι} {φ : ι → ℝ → E 2 → ℝ} (h : ∀ i ∈ s, Joint S W (φ i)) :
    Joint S W fun δ x => ∑ i ∈ s, φ i δ x := ContDiffOn.sum h

lemma Joint.of_const {φ : E 2 → ℝ} (h : ContDiffOn ℝ ∞ φ W) : Joint S W fun _ => φ :=
  h.comp contDiffOn_snd fun _ hq => hq.2

lemma Joint.congr {φ ψ : ℝ → E 2 → ℝ} (h : Joint S W φ) (k : ∀ δ ∈ S, ∀ x ∈ W, ψ δ x = φ δ x) :
    Joint S W ψ := ContDiffOn.congr h fun _ hq => k _ hq.1 _ hq.2

lemma Joint.mono {S' : Set ℝ} {W' : Set (E 2)} {φ : ℝ → E 2 → ℝ} (h : Joint S W φ) (hS : S' ⊆ S)
    (hW : W' ⊆ W) : Joint S' W' φ := ContDiffOn.mono h (prod_mono hS hW)

lemma Joint.pd (hS : IsOpen S) (hW : IsOpen W) {φ : ℝ → E 2 → ℝ} (h : Joint S W φ) (i : Fin 2) :
    Joint S W fun δ => pd i (φ δ) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => fderiv ℝ (fun q : ℝ × E 2 => φ q.1 q.2) q (0, e i))
      (S ×ˢ W) :=
    (h.fderiv_of_isOpen (hS.prod hW) (by simp)).clm_apply contDiffOn_const
  refine h1.congr fun q hq => ?_
  have h2 : HasFDerivAt (fun q : ℝ × E 2 => φ q.1 q.2)
      (fderiv ℝ (fun q : ℝ × E 2 => φ q.1 q.2) q) (q.1, q.2) :=
    ((h.contDiffAt ((hS.prod hW).mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have h3 := (h2.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
  exact congrArg (fun T : E 2 →L[ℝ] ℝ => T (e i)) h3

section Metric

variable {G : ℝ → E 2 → Matrix (Fin 2) (Fin 2) ℝ}

lemma Joint.inv (hG : ∀ i j, Joint S W fun δ x => G δ x i j)
    (hdet : ∀ δ ∈ S, ∀ x ∈ W, (G δ x).det ≠ 0) (k l : Fin 2) :
    Joint S W fun δ x => (G δ x)⁻¹ k l := by
  have hd : Joint S W fun δ x => (G δ x).det := by
    simp only [Matrix.det_fin_two]
    exact ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))
  have ha : Joint S W fun δ x => (G δ x).adjugate k l := by
    simp only [Matrix.adjugate_fin_two]
    fin_cases k <;> fin_cases l
    · exact hG 1 1
    · exact (hG 0 1).neg
    · exact (hG 1 0).neg
    · exact hG 0 0
  refine (ha.div hd hdet).congr fun δ _ x _ => ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]

lemma Joint.christoffel (hS : IsOpen S) (hW : IsOpen W) (hG : ∀ i j, Joint S W fun δ x => G δ x i j)
    (hdet : ∀ δ ∈ S, ∀ x ∈ W, (G δ x).det ≠ 0) (k i j : Fin 2) :
    Joint S W fun δ => christoffel (G δ) k i j := by
  refine (Joint.const (1 / 2)).mul (Joint.sum fun l _ => (Joint.inv hG hdet k l).mul ?_)
  exact (((hG j l).pd hS hW i).add ((hG i l).pd hS hW j)).sub ((hG i j).pd hS hW l)

lemma Joint.det (hG : ∀ i j, Joint S W fun δ x => G δ x i j) : Joint S W fun δ x => (G δ x).det := by
  simp only [Matrix.det_fin_two]
  exact ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))

lemma Joint.curvLocal (hS : IsOpen S) (hW : IsOpen W) (hG : ∀ i j, Joint S W fun δ x => G δ x i j)
    (hdet : ∀ δ ∈ S, ∀ x ∈ W, (G δ x).det ≠ 0) : Joint S W fun δ => curvLocal (G δ) := by
  have hΓ := Joint.christoffel hS hW hG hdet
  refine Joint.div (Joint.sum fun l _ => Joint.mul ?_ (hG l 0)) (Joint.det hG) hdet
  refine (((hΓ l 1 1).pd hS hW 0).sub ((hΓ l 0 1).pd hS hW 1)).add (Joint.sum fun m _ => ?_)
  exact ((hΓ m 1 1).mul (hΓ l 0 m)).sub ((hΓ m 0 1).mul (hΓ l 1 m))

end Metric

/-- The curvature of a smooth metric is smooth. -/
lemma contDiffOn_curvLocal {G : E 2 → Matrix (Fin 2) (Fin 2) ℝ} (hW : IsOpen W)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) W) (hdet : ∀ x ∈ W, (G x).det ≠ 0) :
    ContDiffOn ℝ ∞ (curvLocal G) W :=
  (Joint.curvLocal (S := univ) (G := fun _ => G) isOpen_univ hW (fun i j => Joint.of_const (hG i j))
    fun _ _ => hdet).slice (mem_univ 0)

end SurfaceEmbedding.LocalNegative
