-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace SurfaceEmbed5D

open scoped BigOperators Matrix

/-! ### Euclidean vectors, inner products, distances, and lift operations -/

/-- Standard Euclidean `n`-space represented as coordinate tuples `Fin n → ℝ`. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Euclidean inner product on `Vec n`. -/
noncomputable def vecInner {n : ℕ} (x y : Vec n) : ℝ :=
  ∑ i : Fin n, x i * y i

/-- Squared Euclidean norm on `Vec n`. -/
noncomputable def vecNormSq {n : ℕ} (x : Vec n) : ℝ :=
  vecInner x x

/-- Euclidean norm on `Vec n`. -/
noncomputable def vecNorm {n : ℕ} (x : Vec n) : ℝ :=
  Real.sqrt (vecNormSq x)

/-- Euclidean distance between two points in `Vec n`. -/
noncomputable def vecDist {n : ℕ} (x y : Vec n) : ℝ :=
  vecNorm (fun i => x i - y i)

/-- Coordinate lift `(F, u) : M → ℝ^{4 + k}` formed from `F : M → ℝ^4` and fixed extra
coordinates `u : M → ℝ^k`. -/
def liftMap {M : Type*} {k : ℕ} (F : M → Vec 4) (u : M → Vec k) : M → Vec (4 + k) :=
  fun p => Fin.append (F p) (u p)

/-- Trivial extra-coordinate map `M → ℝ^0` used for four-dimensional theorems (`k = 0`). -/
def zeroExtra {M : Type*} : M → Vec 0 :=
  fun _ i => Fin.elim0 i

/-- Extract the first four coordinates of a map into `ℝ^{4 + k}`. -/
def proj4 {M : Type*} {k : ℕ} (f : M → Vec (4 + k)) : M → Vec 4 :=
  fun p i => f p (Fin.castAdd k i)

/-- Extract the last `k` coordinates of a map into `ℝ^{4 + k}`. -/
def projExtra {M : Type*} {k : ℕ} (f : M → Vec (4 + k)) : M → Vec k :=
  fun p j => f p (Fin.natAdd 4 j)

/-- Embed `Vec m` into `Vec (m + r)` by appending zeros. -/
def padZeros {m r : ℕ} (x : Vec m) : Vec (m + r) :=
  Fin.append x (fun _ => 0)

/-- Pointwise fine `C^0` closeness `|f(p) - f₀(p)| < η(p)`. -/
def FineClose {M : Type*} {m : ℕ} (f f₀ : M → Vec m) (η : M → ℝ) : Prop :=
  ∀ p : M, vecDist (f p) (f₀ p) < η p

/-- Uniform `C^0` closeness `|f(p) - f₀(p)| < ε` everywhere. -/
def UniformClose {M : Type*} {m : ℕ} (f f₀ : M → Vec m) (ε : ℝ) : Prop :=
  ∀ p : M, vecDist (f p) (f₀ p) < ε

/-- Boundedness of a map into `Vec m`. -/
def IsBoundedMap {M : Type*} {m : ℕ} (f : M → Vec m) : Prop :=
  ∃ R : ℝ, ∀ p : M, vecNorm (f p) ≤ R

/-- Extension of `f : M → ℝ^4` to a topological embedding of the one-point compactification
`OnePoint M → ℝ^4`. -/
def ExtendsToOnePointEmbedding {M : Type*} [TopologicalSpace M] (f : M → Vec 4) : Prop :=
  ∃ F : OnePoint M → Vec 4, Topology.IsEmbedding F ∧ ∀ p : M, F (OnePoint.some p) = f p

/-! ### Section 2.1: Crossing form `Q(v, w)` -/

/-- The normal crossing form `Q(v, w) = ⟨A(v), A(w)⟩ - |Z - ⟨Z, Â(v)⟩ Â(v)|^2` from Section 2.1,
expressed directly in terms of `A_v = B_F(v, v)`, `A_w = B_F(w, w)`, and `Z = B_F(v, w)` in `ℝ^2`. -/
noncomputable def crossingQ (A_v A_w Z : Vec 2) : ℝ :=
  vecInner A_v A_w - (vecNormSq Z - (vecInner Z A_v) ^ 2 / vecNormSq A_v)

/-! ### Section 3.2–3.3: Codazzi hyperbolic system, local second form, and winding -/

/-- Principal symbol matrix of the `2 × 2` Codazzi system in Lemma 3.2:
`[[0, 1], [-(P^2 - D)/L^2, 2P/L]]`. -/
noncomputable def codazziMatrix (L P D : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -(P ^ 2 - D) / L ^ 2, 2 * P / L]

/-- Characteristic speeds `(P ∓ √D) / L` of the Codazzi system in Lemma 3.2. -/
noncomputable def codazziSpeedPlus (L P D : ℝ) : ℝ := (P - Real.sqrt D) / L
noncomputable def codazziSpeedMinus (L P D : ℝ) : ℝ := (P + Real.sqrt D) / L

/-- Left eigenvectors `(-(P ± √D)/L, 1)` of `codazziMatrix L P D`. -/
noncomputable def codazziLeftVecPlus (L P D : ℝ) : Vec 2 := ![-(P + Real.sqrt D) / L, 1]
noncomputable def codazziLeftVecMinus (L P D : ℝ) : Vec 2 := ![-(P - Real.sqrt D) / L, 1]

/-- Diagonalizing coordinate map `(L, P) ↦ ((P + √D)/L, (P - √D)/L)` in Lemma 3.2. -/
noncomputable def codazziDiag (D : ℝ) (LP : ℝ × ℝ) : ℝ × ℝ :=
  ((LP.2 + Real.sqrt D) / LP.1, (LP.2 - Real.sqrt D) / LP.1)

/-- Explicit inverse of `codazziDiag D` on `{r₁ > r₂}` when `D > 0`. -/
noncomputable def codazziDiagInv (D : ℝ) (r : ℝ × ℝ) : ℝ × ℝ :=
  (2 * Real.sqrt D / (r.1 - r.2), Real.sqrt D * (r.1 + r.2) / (r.1 - r.2))

/-- Prescribed local second fundamental form `B_I(v, v) = κ (v₁² - v₂², 2 ε v₁ v₂)` at the center
in Lemma 3.2. -/
def localSecondForm (κ ε : ℝ) (v : Vec 2) : Vec 2 :=
  ![κ * ((v 0) ^ 2 - (v 1) ^ 2), κ * (2 * ε * v 0 * v 1)]

/-- Polar unit angular tangent `T(θ) = (-sin θ, cos θ)` from Section 3.3. -/
noncomputable def unitCircleTangent (θ : ℝ) : Vec 2 :=
  ![-Real.sin θ, Real.cos θ]

/-- Continuous angle lift `θ ↦ π + 2 ε θ` realizing winding number `2 ε` for `B_I(T(θ), T(θ))`. -/
noncomputable def localNormalAngle (ε θ : ℝ) : ℝ :=
  Real.pi + 2 * ε * θ

/-! ### Section 4.2: Residual metric curvature identity (Lemma 4.3) -/

/-- The matrix `Q⁻¹ = I_k - du · g⁻¹ · duᵀ` of Lemma 4.3 for a `2 × 2` metric `g` and
differential `du : ℝ² → ℝᵏ`. -/
noncomputable def residualQInv {k : ℕ}
    (g : Matrix (Fin 2) (Fin 2) ℝ) (du : Matrix (Fin k) (Fin 2) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (1 : Matrix (Fin k) (Fin k) ℝ) - du * g⁻¹ * duᵀ

/-- The residual metric `h = g - duᵀ · du` in local coordinates (Lemma 4.3). -/
def residualLocalMetric {k : ℕ}
    (g : Matrix (Fin 2) (Fin 2) ℝ) (du : Matrix (Fin k) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  g - duᵀ * du

/-- Ambient pseudo-Riemannian inner product `g ⊕ (-δ_k)` on `ℝ² × ℝᵏ` in the proof of Lemma 4.3. -/
noncomputable def ambientInner {k : ℕ} (g : Matrix (Fin 2) (Fin 2) ℝ)
    (v w : Vec 2 × Vec k) : ℝ :=
  vecInner v.1 (g.mulVec w.1) - vecInner v.2 w.2

/-- Graph tangent vector `E(v) = (v, du · v)` in the proof of Lemma 4.3. -/
def graphTangent {k : ℕ} (du : Matrix (Fin k) (Fin 2) ℝ) (v : Vec 2) : Vec 2 × Vec k :=
  (v, du.mulVec v)

/-- Ambient normal vector `N(a) = (g⁻¹ duᵀ a, a)` in the proof of Lemma 4.3. -/
noncomputable def graphNormal {k : ℕ}
    (g : Matrix (Fin 2) (Fin 2) ℝ) (du : Matrix (Fin k) (Fin 2) ℝ) (a : Vec k) :
    Vec 2 × Vec k :=
  ((g⁻¹ * duᵀ).mulVec a, a)

/-- Curvature-times-determinant formula of Lemma 4.3:
`K_g det g - ⟨Q U₁₁, U₂₂⟩ + ⟨Q U₁₂, U₁₂⟩`. -/
noncomputable def residualCurvDet {k : ℕ}
    (KgDetg : ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (U11 U12 U22 : Vec k) : ℝ :=
  KgDetg - vecInner (Q.mulVec U11) U22 + vecInner (Q.mulVec U12) U12

/-! ### Section 5: Gauss equation in `ℝ⁴` and explicit Wu–Peng Klein bottle embedding -/

/-- Gauss curvature `K = ⟨B₁₁, B₂₂⟩ - |B₁₂|²` in an orthonormal tangent frame of an isometric
immersion into `ℝ⁴`. -/
noncomputable def gaussCurvFromB (B11 B12 B22 : Vec 2) : ℝ :=
  vecInner B11 B22 - vecNormSq B12

/-- Mean curvature vector `H = ½ (B₁₁ + B₂₂)` in an orthonormal tangent frame. -/
noncomputable def meanCurvFromB (B11 B22 : Vec 2) : Vec 2 :=
  fun i => (B11 i + B22 i) / 2

/-- Traceless part `½ (B₁₁ - B₂₂)` in the Gauss equation identity of Section 5. -/
noncomputable def diffCurvFromB (B11 B22 : Vec 2) : Vec 2 :=
  fun i => (B11 i - B22 i) / 2

/-- First rotated figure-eight component `a(u, v)` in the Klein bottle embedding of Section 5
(Wu–Peng, Lemma 4.2). -/
noncomputable def kleinA (u v : ℝ) : ℝ :=
  Real.cos (u / 2) * Real.sin v - Real.sin (u / 2) * Real.sin (2 * v)

/-- Second rotated figure-eight component `b(u, v)` in the Klein bottle embedding of Section 5
(Wu–Peng, Lemma 4.2). -/
noncomputable def kleinB (u v : ℝ) : ℝ :=
  Real.sin (u / 2) * Real.sin v + Real.cos (u / 2) * Real.sin (2 * v)

/-- Explicit embedding of the Klein bottle into `ℝ⁴` from Section 5 (Wu–Peng, Lemma 4.2):
`((3 + a) cos u, (3 + a) sin u, b, cos v)`. -/
noncomputable def kleinMap (u v : ℝ) : Vec 4 :=
  ![(3 + kleinA u v) * Real.cos u, (3 + kleinA u v) * Real.sin u, kleinB u v, Real.cos v]

/-- First three coordinates of `kleinMap` (the figure-eight immersion into `ℝ³`). -/
noncomputable def kleinMap3 (u v : ℝ) : Vec 3 :=
  ![(3 + kleinA u v) * Real.cos u, (3 + kleinA u v) * Real.sin u, kleinB u v]

/-- Fundamental Klein bottle deck equivalence `(u + 2π, v) ~ (u, -v)` and `(u, v + 2π) ~ (u, v)`. -/
def kleinEquiv (p q : ℝ × ℝ) : Prop :=
  ∃ k m : ℤ, q.1 = p.1 + 2 * Real.pi * (k : ℝ) ∧
    q.2 = (-1 : ℝ) ^ k * p.2 + 2 * Real.pi * (m : ℝ)

/-- Partial derivatives of `kleinMap3` with respect to `u` and `v`. -/
noncomputable def kleinA_u (u v : ℝ) : ℝ :=
  -(1 / 2) * Real.sin (u / 2) * Real.sin v - (1 / 2) * Real.cos (u / 2) * Real.sin (2 * v)

noncomputable def kleinA_v (u v : ℝ) : ℝ :=
  Real.cos (u / 2) * Real.cos v - 2 * Real.sin (u / 2) * Real.cos (2 * v)

noncomputable def kleinB_u (u v : ℝ) : ℝ :=
  (1 / 2) * Real.cos (u / 2) * Real.sin v - (1 / 2) * Real.sin (u / 2) * Real.sin (2 * v)

noncomputable def kleinB_v (u v : ℝ) : ℝ :=
  Real.sin (u / 2) * Real.cos v + 2 * Real.cos (u / 2) * Real.cos (2 * v)

noncomputable def kleinMap3_u (u v : ℝ) : Vec 3 :=
  ![kleinA_u u v * Real.cos u - (3 + kleinA u v) * Real.sin u,
    kleinA_u u v * Real.sin u + (3 + kleinA u v) * Real.cos u,
    kleinB_u u v]

noncomputable def kleinMap3_v (u v : ℝ) : Vec 3 :=
  ![kleinA_v u v * Real.cos u, kleinA_v u v * Real.sin u, kleinB_v u v]

/-- Standard cross product in `ℝ³`. -/
def cross3 (x y : Vec 3) : Vec 3 :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- Partial derivatives of the full four-dimensional Klein bottle embedding `kleinMap`. -/
noncomputable def kleinMap_u (u v : ℝ) : Vec 4 :=
  ![kleinA_u u v * Real.cos u - (3 + kleinA u v) * Real.sin u,
    kleinA_u u v * Real.sin u + (3 + kleinA u v) * Real.cos u,
    kleinB_u u v, 0]

noncomputable def kleinMap_v (u v : ℝ) : Vec 4 :=
  ![kleinA_v u v * Real.cos u, kleinA_v u v * Real.sin u, kleinB_v u v, -Real.sin v]

/-- Fourth standard basis vector `e₄ = (0, 0, 0, 1) ∈ ℝ⁴`. -/
def e4 : Vec 4 := ![0, 0, 0, 1]

end SurfaceEmbed5D
