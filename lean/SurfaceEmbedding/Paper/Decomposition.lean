-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Loops
public import SurfaceEmbedding.Paper.Steps

@[expose] public section

/-!
# Lemma 2.2 for one order of convergence, and Lemmas 2.4 and 2.5
-/

namespace SurfaceEmbedding.Paper

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

/-- Lemma 2.2 with convergence in `C^q` on the exterior, for one `q`. -/
def Lemma22At (q : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] (F n : M → E 4) (N : ℕ)
    (d : Fin (N + 1) → CoordDisk M) (P : Set M) (a : M → ℝ) (U : Set M),
    PrimitiveData F n d P a → IsOpen U → (d 0).closedDisk ⊆ U →
    ∃ f ν : ℝ → M → E 4,
      (∀ᶠ z in 𝓝[>] 0, Imm (f z) ∧ gam (f z) = gam F + (d 0).sq (fun p => a p ^ 2) ∧
        NonzeroOn (f z) univ ∧ IsUnitNormalOn (f z) (ν z) Pᶜ ∧
        BoundaryOn (f z) (ν z) (fun i : Fin N => d i.succ) univ ∧
        ∀ p ∉ U, p ∉ P → ν z p = transport (f z) n p) ∧
      TendstoUniformly f F (𝓝[>] 0) ∧ TendstoCq q f F (d 0).carrierᶜ ∧
      ∀ (k : ℕ) (u : M → E k), Smooth u → LiftEmb u F →
        ∀ᶠ z in 𝓝[>] 0, ∀ s ∈ Icc (0 : ℝ) 1, LiftEmb u (fun p => F p + s • (f z p - F p))

section Decomposition

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The value of the linear form with coefficient matrix `lam` on a tensor, in the coordinates of a
disk. -/
noncomputable def ell (d : CoordDisk M) (lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (H : Ten M) (p : M) :
    ℝ :=
  ∑ i, ∑ j, lam (d.coord p) i j * tenMat H d.coord (d.coord p) i j

/-- The operator `T H = b² ℓ(H) dx²` of a disk. -/
noncomputable def diskOp (d : CoordDisk M) (b : M → ℝ) (lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (H : Ten M) : Ten M :=
  d.sq fun p => b p ^ 2 * ell d lam H p

/-- The conclusion of Lemma 2.4 for the tensors `γ` and `h`, where the partial sums in the Hessian
condition use the tensor `h'`. -/
structure IsDecomposition {ι : Type} [LinearOrder ι] [LocallyFiniteOrderBot ι] (γ h h' : Ten M)
    (d : ι → CoordDisk M) (b : ι → M → ℝ) (lam : ι → E 2 → Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  position : Position d
  smooth_b : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (b i)
  pos_b : ∀ i, ∀ p ∈ (d i).carrier, 0 < b i p
  zero_b : ∀ i, ∀ p ∉ (d i).carrier, b i p = 0
  smooth_lam : ∀ i, ∃ O : Set (E 2), IsOpen O ∧ (d i).coord '' (d i).closedDisk ⊆ O ∧
    ∀ j k, ContDiffOn ℝ ∞ (fun x => lam i x j k) O
  sum_eq : ∀ H : Ten M, (∀ p v w, H p v w = H p w v) →
    ∀ p, H p = ∑ᶠ i, diskOp (d i) (b i) (lam i) H p
  ell_pos : ∀ i, ∀ p ∈ (d i).closedDisk, 0 < ell (d i) (lam i) h p
  hess_pos : ∀ i, ∀ p ∈ (d i).closedDisk,
    0 < (d i).hess (γ + ∑ j ∈ Finset.Iio i, diskOp (d j) (b j) (lam j) h') p

end Decomposition

/-- Lemma 2.4. For a closed surface the list is finite, and the Hessian condition may use `ψ h` with a
smooth `ψ ≥ 0`. For a nonempty open surface the list is a sequence. -/
def Lemma24 : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] (γ h : Ten M) (𝒰 : Set (Set M)), IsSmoothSym γ → IsPos γ →
    IsSmoothSym h → IsPos h → (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    (CompactSpace M → ∀ ψ : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ψ → (∀ p, 0 ≤ ψ p) →
      ∃ (N : ℕ) (d : Fin N → CoordDisk M) (b : Fin N → M → ℝ)
        (lam : Fin N → E 2 → Matrix (Fin 2) (Fin 2) ℝ),
        IsDecomposition γ h (fun p => ψ p • h p) d b lam ∧ ∀ i, ∃ U ∈ 𝒰, (d i).closedDisk ⊆ U) ∧
    (IsOpenSurface M → Nonempty M →
      ∃ (d : ℕ → CoordDisk M) (b : ℕ → M → ℝ) (lam : ℕ → E 2 → Matrix (Fin 2) (Fin 2) ℝ),
        IsDecomposition γ h h d b lam ∧ ∀ i, ∃ U ∈ 𝒰, (d i).closedDisk ⊆ U)

/-- Lemma 2.5. A neighbourhood of the closed set `L ⊇ P` is left fixed. For `P = ∅` and `L = ∅` this is the
version without a prescribed region. -/
def Lemma25 : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] (F n : M → E 4) (k : ℕ) (u : M → E k) (ι : Type) [LinearOrder ι]
    (d : ι → CoordDisk M) (P L O : Set M),
    Smooth u → LiftEmb u F → P.Finite → P ⊆ L → IsClosed L → IsOpen O → L ⊆ O →
    IsUnitNormalOn F n Pᶜ → Position d → (∀ i, Disjoint P (d i).closedDisk) → NonzeroOn F O →
    BoundaryOn F n d O →
    (∀ i, ∀ p ∈ (d i).circle ∩ O, 0 < inner ℝ (secondForm F p ((d i).Y p) ((d i).Y p)) (n p)) →
    ∀ β : FineBound M, ∃ F' n' : M → E 4, LiftEmb u F' ∧ NonzeroOn F' univ ∧
      IsUnitNormalOn F' n' Pᶜ ∧ BoundaryOn F' n' d univ ∧ β.MapClose F F' ∧
      β.TenClose (gam F) (gam F') ∧ (∃ O', IsOpen O' ∧ L ⊆ O' ∧ ∀ p ∈ O', F' p = F p ∧ n' p = n p) ∧
      (CompactSpace M → LiftIsotopic u F F')

end SurfaceEmbedding.Paper
