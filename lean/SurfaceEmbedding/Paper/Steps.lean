-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Tensors
public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# The numbered lemmas and propositions of the paper

Each is a proposition over real surfaces. They are proved in `Proofs/`. The main theorems follow from
them.
-/

namespace SurfaceEmbedding.Paper

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

section Assembly

/-- Lemma 2.2, one primitive addition on a closed surface. `U` is a neighbourhood of the closed disk
and stands for the disk with its thin exterior collar. -/
def Lemma22 : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] (F n : M → E 4) (N : ℕ)
    (d : Fin (N + 1) → CoordDisk M) (P : Set M) (a : M → ℝ) (q : ℕ) (U : Set M),
    Imm F → NonzeroOn F univ → P.Finite → (∀ i, Disjoint P (d i).closedDisk) →
    IsUnitNormalOn F n Pᶜ → Position d → BoundaryOn F n d univ →
    (∀ p ∈ (d 0).closedDisk, 0 < (d 0).hess (gam F) p) →
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a → (∀ p ∈ (d 0).carrier, 0 < a p) → (∀ p ∉ (d 0).carrier, a p = 0) →
    2 ≤ q → IsOpen U → (d 0).closedDisk ⊆ U →
    ∃ f ν : ℝ → M → E 4,
      (∀ᶠ z in 𝓝[>] 0, Imm (f z) ∧ gam (f z) = gam F + (d 0).sq (fun p => a p ^ 2) ∧
        NonzeroOn (f z) univ ∧ IsUnitNormalOn (f z) (ν z) Pᶜ ∧
        BoundaryOn (f z) (ν z) (fun i : Fin N => d i.succ) univ ∧
        ∀ p ∉ U, p ∉ P → ν z p = transport (f z) n p) ∧
      TendstoUniformly f F (𝓝[>] 0) ∧ TendstoCq q f F (d 0).carrierᶜ ∧
      ∀ (k : ℕ) (u : M → E k), Smooth u → LiftEmb u F →
        ∀ᶠ z in 𝓝[>] 0, ∀ s ∈ Icc (0 : ℝ) 1, LiftEmb u (fun p => F p + s • (f z p - F p))

/-- Lemma 2.3, a finite prepared list on a closed surface. -/
def Lemma23 : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] (g : Met M) (F n : M → E 4) (N : ℕ)
    (d : Fin N → CoordDisk M) (P : Set M) (a : Fin N → M → ℝ) (k : ℕ) (u : M → E k),
    Smooth u → LiftEmb u F → NonzeroOn F univ → P.Finite → (∀ i, Disjoint P (d i).closedDisk) →
    IsUnitNormalOn F n Pᶜ → Position d → BoundaryOn F n d univ →
    (∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (a i) ∧ (∀ p ∈ (d i).carrier, 0 < a i p) ∧
      ∀ p ∉ (d i).carrier, a i p = 0) →
    (∀ p v w, g.inner p v w = (gam F + ∑ i, (d i).sq fun p => a i p ^ 2) p v w) →
    (∀ i, ∀ p ∈ (d i).closedDisk,
      0 < (d i).hess (gam F + ∑ j with j < i, (d j).sq fun p => a j p ^ 2) p) →
    ∀ ε > 0, ∃ f : M → E 4, LiftEmb u f ∧ Iso g f ∧ (∀ p, dist (f p) (F p) < ε) ∧ LiftIsotopic u F f

/-- Proposition 2.1, for closed and for open surfaces. The short immersion `F` has a unit normal field `n`. -/
def Proposition21 : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M], (CompactSpace M ∨ IsOpenSurface M) →
    ∀ (g : Met M) (F n : M → E 4) (k : ℕ) (u : M → E k), Smooth u → LiftEmb u F → Short g F →
      IsUnitNormalOn F n univ → ∀ η : M → ℝ, Continuous η → (∀ p, 0 < η p) →
        ∃ f : M → E 4, LiftEmb u f ∧ Iso g f ∧ (∀ p, dist (f p) (F p) < η p) ∧
          (CompactSpace M → LiftIsotopic u F f)

/-- Proposition 3.1, closed connected surfaces with negative curvature somewhere. -/
def Proposition31 : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    (g : Met M) (F : M → E 4) (k : ℕ) (u : M → E k), Smooth u → LiftEmb u F → Short g F →
      (∃ p, gaussK g p < 0) →
      ∀ ε > 0, ∃ f : M → E 4, LiftEmb u f ∧ Iso g f ∧ (∀ p, dist (f p) (F p) < ε) ∧ LiftIsotopic u F f

end Assembly

section Starting

/-- Proposition 4.2, first half: bounded short embeddings of connected open surfaces. -/
def Proposition42Bounded : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M], IsOpenSurface M → ∀ g : Met M,
    ∃ f : M → E 4, SmEmb f ∧ Short g f ∧ Bornology.IsBounded (range f) ∧
      ∃ G : OnePoint M → E 4, IsEmbedding G ∧ ∀ p : M, G p = f p

/-- Proposition 4.2, bounded short embeddings of connected open surfaces, and proper ones if the metric is
complete. -/
def Proposition42 : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M], IsOpenSurface M → ∀ g : Met M,
    (∃ f : M → E 4, SmEmb f ∧ Short g f ∧ Bornology.IsBounded (range f) ∧
      ∃ G : OnePoint M → E 4, IsEmbedding G ∧ ∀ p : M, G p = f p) ∧
    (IsComplete g → ∃ f : M → E 4, SmEmb f ∧ Short g f ∧ IsProperMap f)

/-- Lemma 4.3 at a point of a chart. `G` is the matrix of `g`, and `u` maps into `ℝᵏ`. Suppose that
`h = g - duᵀ du` is positive definite. Then `Q = (1 - du g⁻¹ duᵀ)⁻¹` is positive definite, and
`K_h det h = K_g det g - ⟨Q U₀₀, U₁₁⟩ + ⟨Q U₀₁, U₀₁⟩` for the Hessian `U` of `u` with respect to `g`. -/
def Lemma43 : Prop :=
  ∀ (k : ℕ) (W : Set (E 2)) (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (u : E 2 → E k), IsOpen W →
    (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) W) → ContDiffOn ℝ ∞ u W → (∀ x ∈ W, (G x).PosDef) →
    let J : E 2 → Matrix (Fin k) (Fin 2) ℝ := fun x => .of fun α i => pdv i u x α
    let H : E 2 → Matrix (Fin 2) (Fin 2) ℝ := fun x => G x - (J x).transpose * J x
    (∀ x ∈ W, (H x).PosDef) → ∀ x ∈ W,
      let Q : Matrix (Fin k) (Fin k) ℝ := (1 - J x * (G x)⁻¹ * (J x).transpose)⁻¹
      let U : Fin 2 → Fin 2 → Fin k → ℝ := fun i j α =>
        pdv i (pdv j u) x α - ∑ l, christoffel G l i j x * pdv l u x α
      Q.PosDef ∧ curvLocal H x * (H x).det = curvLocal G x * (G x).det -
        (Q.mulVec (U 0 0)) ⬝ᵥ (U 1 1) + (Q.mulVec (U 0 1)) ⬝ᵥ (U 0 1)

/-- Proposition 4.4, closed surfaces. The metric `h` is `g - du·du`. -/
def Proposition44Closed : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] (g : Met M) (k : ℕ), 1 ≤ k →
    ∀ f₀ : M → E (4 + k), Nonexp g f₀ → ∀ ε > 0,
      ∃ (F : M → E 4) (u : M → E k) (h : Met M), Smooth u ∧ LiftEmb u F ∧
        Short g (fun p => join (F p) (u p)) ∧ (∀ p, dist (join (F p) (u p)) (f₀ p) < ε) ∧
        (∀ p v w, h.inner p v w = g.inner p v w - gam u p v w) ∧ Short h F ∧
        ∀ p, ∃ p' ∈ connectedComponent p, gaussK h p' < 0

/-- Proposition 4.4, open surfaces. -/
def Proposition44Open : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M], IsOpenSurface M → ∀ (g : Met M) (k : ℕ), 1 ≤ k →
    ∀ f₀ : M → E (4 + k), Short g f₀ → IsProperMap f₀ → ∀ η : M → ℝ, Continuous η → (∀ p, 0 < η p) →
      ∃ (F : M → E 4) (u : M → E k) (h : Met M), Smooth u ∧ LiftEmb u F ∧
        Short g (fun p => join (F p) (u p)) ∧ IsProperMap (fun p => join (F p) (u p)) ∧
        (∀ p, dist (join (F p) (u p)) (f₀ p) < η p) ∧
        (∀ p v w, h.inner p v w = g.inner p v w - gam u p v w) ∧ Short h F

end Starting

section Background

/-- The normal bundle of an immersion of a closed connected surface with normal Euler number zero
has a unit section. -/
def NormalOfEulerZero : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] (F : M → E 4), Imm F →
    HasNormalEuler F 0 → ∃ n, IsUnitNormalOn F n univ

/-- The normal bundle of an immersion of an open surface has a unit section. -/
def NormalOfOpen : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] (F : M → E 4), IsOpenSurface M → Imm F →
    ∃ n, IsUnitNormalOn F n univ

/-- A closed connected surface with nonnegative curvature that is not the projective plane has a smooth
embedding in `ℝ⁴` with a unit normal field. Every closed connected surface has a smooth embedding in
`ℝ⁴`. -/
def ClosedStart : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M],
    (∃ f : M → E 4, SmEmb f) ∧
    ∀ g : Met M, (∀ p, 0 ≤ gaussK g p) → IsEmpty (M ≃ₜ RP2) →
      ∃ f n : M → E 4, SmEmb f ∧ IsUnitNormalOn f n univ

end Background

end SurfaceEmbedding.Paper
