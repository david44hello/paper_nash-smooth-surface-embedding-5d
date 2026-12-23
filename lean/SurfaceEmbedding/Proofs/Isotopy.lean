-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Tensors

@[expose] public section

/-!
# Joining smooth families in time, and lifts without extra coordinates
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

theorem Smooth.const_mul {n : ℕ} {f : M → E n} (hf : Smooth f) (c : ℝ) :
    Smooth fun p => c • f p :=
  (c • ContinuousLinearMap.id ℝ (E n)).contDiff.contMDiff.comp hf

theorem Smooth.mdifferentiableAt {n : ℕ} {f : M → E n} (hf : Smooth f) (p : M) :
    MDifferentiableAt (𝓡 2) (𝓡 n) f p := (hf p).mdifferentiableAt (by simp)

theorem Smooth.dmap_const_mul {n : ℕ} {f : M → E n} (hf : Smooth f) (c : ℝ) (p : M) :
    dmap (fun p => c • f p) p = c • dmap f p :=
  const_smul_mfderiv (hf.mdifferentiableAt p) c

/-- Two maps joined by a jointly smooth family of maps with the property `Q`. -/
def SmoothPath {n : ℕ} (Q : (M → E n) → Prop) (F₀ F₁ : M → E n) : Prop :=
  ∃ H : ℝ → M → E n,
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ (fun z : ℝ × M => H z.1 z.2) ∧
    H 0 = F₀ ∧ H 1 = F₁ ∧ ∀ t ∈ Icc (0 : ℝ) 1, Q (H t)

theorem SmoothPath.refl {n : ℕ} {Q : (M → E n) → Prop} {F : M → E n} (hF : Smooth F) (hQ : Q F) :
    SmoothPath Q F F :=
  ⟨fun _ => F, hF.comp contMDiff_snd, rfl, rfl, fun _ _ => hQ⟩

/-- A smooth family precomposed with a smooth change of time. -/
theorem contMDiff_reparam {n : ℕ} {H : ℝ → M → E n}
    (hH : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ (fun z : ℝ × M => H z.1 z.2)) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ (fun z : ℝ × M => H (τ z.1) z.2) :=
  hH.comp ((hτ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

theorem SmoothPath.trans {n : ℕ} {Q : (M → E n) → Prop} {F₀ F₁ F₂ : M → E n}
    (h : SmoothPath Q F₀ F₁) (h' : SmoothPath Q F₁ F₂) : SmoothPath Q F₀ F₂ := by
  obtain ⟨H, hs, h0, h1, hQ⟩ := h
  obtain ⟨H', hs', h0', h1', hQ'⟩ := h'
  set σ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t) with hσ
  set τ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 2) with hτ
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hτs : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hσ1 : ∀ t, 1 / 3 ≤ t → σ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hτ0 : ∀ t, t ≤ 2 / 3 → τ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  refine ⟨fun t => if t < 1 / 2 then H (σ t) else H' (τ t), ?_, ?_, ?_, ?_⟩
  · intro z
    rcases lt_or_ge z.1 (1 / 2) with hz | hz
    · refine ((contMDiff_reparam hs hσs) z).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hz] with w hw
      exact congrFun (ite_eq_left (show w.1 < 1 / 2 from hw)) w.2
    · refine ((contMDiff_reparam hs' hτs) z).congr_of_eventuallyEq ?_
      have hz3 : (1 / 3 : ℝ) < z.1 := by linarith
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hz3] with w hw
      by_cases hw2 : w.1 < 1 / 2
      · simp only [hw2, ite_true, hσ1 _ (le_of_lt hw), hτ0 w.1 (by linarith), h1, h0']
      · simp only [hw2, ite_false]
  · simp only [show (0 : ℝ) < 1 / 2 by norm_num, ite_true]
    rw [show σ 0 = 0 from Real.smoothTransition.zero_of_nonpos (by norm_num), h0]
  · simp only [show ¬ (1 : ℝ) < 1 / 2 by norm_num, ite_false]
    rw [show τ 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num), h1']
  · intro t _
    by_cases ht : t < 1 / 2
    · simp only [ht, ite_true]
      exact hQ _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · simp only [ht, ite_false]
      exact hQ' _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem isotopic_iff {n : ℕ} {F₀ F₁ : M → E n} : Isotopic F₀ F₁ ↔ SmoothPath SmEmb F₀ F₁ := Iff.rfl

theorem liftIsotopic_iff {k : ℕ} {u : M → E k} {F₀ F₁ : M → E 4} :
    LiftIsotopic u F₀ F₁ ↔ SmoothPath (LiftEmb u) F₀ F₁ := Iff.rfl

theorem Isotopic.trans {n : ℕ} {F₀ F₁ F₂ : M → E n} (h : Isotopic F₀ F₁) (h' : Isotopic F₁ F₂) :
    Isotopic F₀ F₂ := SmoothPath.trans h h'

theorem LiftIsotopic.trans {k : ℕ} {u : M → E k} {F₀ F₁ F₂ : M → E 4} (h : LiftIsotopic u F₀ F₁)
    (h' : LiftIsotopic u F₁ F₂) : LiftIsotopic u F₀ F₂ := SmoothPath.trans h h'

/-- Without extra coordinates a lift is an embedding exactly when the map is. -/
theorem liftEmb_zero_iff {F : M → E 4} : LiftEmb (fun _ : M => (0 : E 0)) F ↔ SmEmb F := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · exact ((Homeomorph.prodUnique (E 4) (E 0)).isEmbedding.comp h :)
  · have h1 : (fun p => (F p, (0 : E 0))) = (Homeomorph.prodUnique (E 4) (E 0)).symm ∘ F :=
      funext fun p => Prod.ext rfl (Subsingleton.elim _ _)
    exact h1 ▸ (Homeomorph.prodUnique (E 4) (E 0)).symm.isEmbedding.comp h

theorem LiftIsotopic.isotopic {F₀ F₁ : M → E 4} (h : LiftIsotopic (fun _ : M => (0 : E 0)) F₀ F₁) :
    Isotopic F₀ F₁ := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  exact ⟨H, h1, h2, h3, fun t ht => liftEmb_zero_iff.mp (h4 t ht)⟩

/-- Multiplication by a positive factor is an isotopy. -/
theorem Isotopic.smul {n : ℕ} {f : M → E n} (hf : SmEmb f) {c : ℝ} (hc : 0 < c) :
    Isotopic f (fun p => c • f p) := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 + t * (c - 1) := fun t ht => by
    nlinarith [ht.1, ht.2, mul_nonneg ht.1 hc.le]
  refine ⟨fun t p => (1 + t * (c - 1)) • f p, ?_, ?_, ?_, fun t ht => ?_⟩
  · have h0 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 1 + t * (c - 1)) :=
      ContDiff.contMDiff (by fun_prop)
    have h1 : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => 1 + z.1 * (c - 1)) := h0.comp contMDiff_fst
    exact h1.smul (hf.1.1.comp contMDiff_snd)
  · funext p; simp
  · funext p; simp
  · have hne := (hpos t ht).ne'
    set b := 1 + t * (c - 1)
    have hsm : Smooth fun p => b • f p := hf.1.1.const_mul b
    refine ⟨⟨hsm, fun p => ?_⟩, ?_⟩
    · rw [hf.1.1.dmap_const_mul b p]
      intro v w hvw
      exact hf.1.2 p (smul_right_injective _ hne hvw)
    · exact (Homeomorph.smulOfNeZero b hne).isEmbedding.comp hf.2

end SurfaceEmbedding
