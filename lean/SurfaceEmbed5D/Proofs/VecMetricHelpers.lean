-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbed5D.Defs.Geometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.Compact

@[expose] public section

namespace SurfaceEmbed5D.Core

open scoped BigOperators

/-! ### Euclidean `vecDist` metric properties and coordinate-lift helpers -/

lemma vecNormSq_nonneg {n : ℕ} (x : Vec n) : 0 ≤ vecNormSq x := by
  unfold vecNormSq vecInner
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

lemma vecNorm_nonneg {n : ℕ} (x : Vec n) : 0 ≤ vecNorm x :=
  Real.sqrt_nonneg _

lemma vecDist_nonneg {n : ℕ} (x y : Vec n) : 0 ≤ vecDist x y :=
  vecNorm_nonneg _

lemma vecDist_self {n : ℕ} (x : Vec n) : vecDist x x = 0 := by
  unfold vecDist vecNorm vecNormSq vecInner
  simp

lemma vecDist_comm {n : ℕ} (x y : Vec n) : vecDist x y = vecDist y x := by
  unfold vecDist vecNorm vecNormSq vecInner
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

/-- Equality of `vecDist` with the standard `EuclideanSpace ℝ (Fin n)` metric distance. -/
lemma vecDist_eq_eucDist {n : ℕ} (x y : Vec n) :
    vecDist x y = dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))
                       (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) := by
  rw [EuclideanSpace.dist_eq]
  unfold vecDist vecNorm vecNormSq vecInner
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Real.dist_eq, sq_abs, sq]

lemma vecNorm_eq_eucNorm {n : ℕ} (x : Vec n) :
    vecNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold vecNorm vecNormSq vecInner
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Real.norm_eq_abs, sq_abs, sq]

lemma vecDist_triangle {n : ℕ} (x y z : Vec n) :
    vecDist x z ≤ vecDist x y + vecDist y z := by
  rw [vecDist_eq_eucDist, vecDist_eq_eucDist, vecDist_eq_eucDist]
  exact dist_triangle _ _ _

lemma vecDist_eq_zero {n : ℕ} {x y : Vec n} : vecDist x y = 0 ↔ x = y := by
  rw [vecDist_eq_eucDist, dist_eq_zero]
  constructor
  · intro h
    funext i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp i) h
  · intro h
    subst h
    rfl

lemma vecDist_pos_of_ne {n : ℕ} {x y : Vec n} (h : x ≠ y) : 0 < vecDist x y :=
  lt_of_le_of_ne (vecDist_nonneg x y) (fun h0 => h (vecDist_eq_zero.mp h0.symm))

/-- Changing only the first four coordinates of a lift `(F, u)` changes the Euclidean distance
by exactly the four-dimensional distance `|F'(p) - F(p)|`. -/
lemma vecDist_liftMap_eq {M : Type*} {k : ℕ}
    (F' F : M → Vec 4) (u : M → Vec k) (p : M) :
    vecDist (liftMap F' u p) (liftMap F u p) = vecDist (F' p) (F p) := by
  unfold vecDist vecNorm vecNormSq vecInner liftMap
  congr 1
  rw [Fin.sum_univ_add]
  have h1 : ∑ i : Fin 4,
      (Fin.append (F' p) (u p) (Fin.castAdd k i) - Fin.append (F p) (u p) (Fin.castAdd k i)) *
      (Fin.append (F' p) (u p) (Fin.castAdd k i) - Fin.append (F p) (u p) (Fin.castAdd k i)) =
      ∑ i : Fin 4, (F' p i - F p i) * (F' p i - F p i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Fin.append_left]
  have h2 : ∑ j : Fin k,
      (Fin.append (F' p) (u p) (Fin.natAdd 4 j) - Fin.append (F p) (u p) (Fin.natAdd 4 j)) *
      (Fin.append (F' p) (u p) (Fin.natAdd 4 j) - Fin.append (F p) (u p) (Fin.natAdd 4 j)) = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    simp [Fin.append_right]
  rw [h1, h2, add_zero]

/-- Lifting `f : M → ℝ^4` by constant `0 : Vec k` preserves the Euclidean norm identically. -/
lemma vecNorm_liftMap_zero {M : Type*} {k : ℕ} (f : M → Vec 4) (p : M) :
    vecNorm (liftMap f (fun _ => (0 : Vec k)) p) = vecNorm (f p) := by
  unfold vecNorm vecNormSq vecInner liftMap
  congr 1
  rw [Fin.sum_univ_add]
  have h1 : ∑ i : Fin 4,
      Fin.append (f p) (0 : Vec k) (Fin.castAdd k i) *
      Fin.append (f p) (0 : Vec k) (Fin.castAdd k i) =
      ∑ i : Fin 4, f p i * f p i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Fin.append_left]
  have h2 : ∑ j : Fin k,
      Fin.append (f p) (0 : Vec k) (Fin.natAdd 4 j) *
      Fin.append (f p) (0 : Vec k) (Fin.natAdd 4 j) = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    simp [Fin.append_right]
  rw [h1, h2, add_zero]

/-- Appending a constant `c : Vec k` to a topological embedding `f : M → ℝ^4` yields a
topological embedding `liftMap f (fun _ => c) : M → ℝ^{4 + k}`. -/
lemma isEmbedding_liftMap_const {M : Type*} [TopologicalSpace M] {k : ℕ}
    {f : M → Vec 4} (hf : Topology.IsEmbedding f) (c : Vec k) :
    Topology.IsEmbedding (liftMap f (fun _ => c)) := by
  have hcomp : liftMap f (fun _ => c) = (fun x : Vec 4 => Fin.append x c) ∘ f := rfl
  rw [hcomp]
  have hleft : Function.LeftInverse (fun y : Vec (4 + k) => fun i : Fin 4 => y (Fin.castAdd k i))
      (fun x : Vec 4 => Fin.append x c) := by
    intro x
    funext i
    simp [Fin.append_left]
  have hcont_app : Continuous (fun x : Vec 4 => Fin.append x c) := by
    refine continuous_pi (fun i => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [Fin.append_left] using continuous_apply j
    · simpa [Fin.append_right] using (continuous_const : Continuous (fun _ : Vec 4 => c j))
  have hcont_proj : Continuous (fun y : Vec (4 + k) => fun i : Fin 4 => y (Fin.castAdd k i)) :=
    continuous_pi (fun i => continuous_apply (Fin.castAdd k i))
  have hemb_app : Topology.IsEmbedding (fun x : Vec 4 => Fin.append x c) :=
    hleft.isEmbedding hcont_proj hcont_app
  exact hemb_app.comp hf

/-- On a compact space, every continuous positive function has a positive uniform lower bound. -/
lemma exists_pos_lower_bound_of_compact {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (η : M → ℝ) (hcont : Continuous η) (hpos : ∀ p : M, 0 < η p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : M, ε ≤ η p := by
  by_cases hne : (Set.univ : Set M).Nonempty
  · obtain ⟨p₀, -, hmin⟩ := isCompact_univ.exists_isMinOn hne hcont.continuousOn
    exact ⟨η p₀, hpos p₀, fun p => hmin (Set.mem_univ p)⟩
  · refine ⟨1, zero_lt_one, fun p => ?_⟩
    exact absurd ⟨p, Set.mem_univ p⟩ hne

/-- Uniform closeness implies fine closeness whenever `ε ≤ η p` everywhere. -/
lemma fineClose_of_uniformClose_le {M : Type*} {m : ℕ}
    {f f₀ : M → Vec m} {ε : ℝ} {η : M → ℝ}
    (hunif : UniformClose f f₀ ε) (hle : ∀ p, ε ≤ η p) :
    FineClose f f₀ η :=
  fun p => lt_of_lt_of_le (hunif p) (hle p)

lemma uniformClose_trans {M : Type*} {m : ℕ}
    {f₂ f₁ f₀ : M → Vec m} {ε₁ ε₂ : ℝ}
    (h1 : UniformClose f₁ f₀ ε₁) (h2 : UniformClose f₂ f₁ ε₂) :
    UniformClose f₂ f₀ (ε₁ + ε₂) := by
  intro p
  calc vecDist (f₂ p) (f₀ p)
      ≤ vecDist (f₂ p) (f₁ p) + vecDist (f₁ p) (f₀ p) := vecDist_triangle _ _ _
    _ < ε₂ + ε₁ := add_lt_add (h2 p) (h1 p)
    _ = ε₁ + ε₂ := add_comm _ _

lemma fineClose_trans {M : Type*} {m : ℕ}
    {f₂ f₁ f₀ : M → Vec m} {η₁ η₂ : M → ℝ}
    (h1 : FineClose f₁ f₀ η₁) (h2 : FineClose f₂ f₁ η₂) :
    FineClose f₂ f₀ (fun p => η₁ p + η₂ p) := by
  intro p
  calc vecDist (f₂ p) (f₀ p)
      ≤ vecDist (f₂ p) (f₁ p) + vecDist (f₁ p) (f₀ p) := vecDist_triangle _ _ _
    _ < η₂ p + η₁ p := add_lt_add (h2 p) (h1 p)
    _ = η₁ p + η₂ p := add_comm _ _

/-- Equivalence between `EuclideanSpace ℝ (Fin n)` and `Vec n` (product topology) as a
homeomorphism, useful for compactness and metric-space arguments on `Vec n`. -/
def vecHomeomorphEuc (n : ℕ) : Vec n ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun := WithLp.toLp 2
  invFun := WithLp.ofLp
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := PiLp.continuous_toLp 2 _
  continuous_invFun := PiLp.continuous_ofLp 2 _

/-- The `vecDist` open ball `{y : Vec m | vecDist y c < r}` is open in `Vec m`. -/
lemma isOpen_vecDist_ball {m : ℕ} (c : Vec m) (r : ℝ) :
    IsOpen {y : Vec m | vecDist y c < r} := by
  have hpre : {y : Vec m | vecDist y c < r} =
      (vecHomeomorphEuc m) ⁻¹' Metric.ball (vecHomeomorphEuc m c) r := by
    ext y
    simp only [Set.mem_preimage, Metric.mem_ball]
    change vecDist y c < r ↔ dist (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))
                                  (WithLp.toLp 2 c : EuclideanSpace ℝ (Fin m)) < r
    rw [vecDist_eq_eucDist]
  rw [hpre]
  exact Metric.isOpen_ball.preimage (vecHomeomorphEuc m).continuous

end SurfaceEmbed5D.Core
