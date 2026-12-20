-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbed5D.Defs.Geometry
public import SurfaceEmbed5D.Defs.SurfaceModel
public import SurfaceEmbed5D.Defs.Inputs
import SurfaceEmbed5D.Proofs.MainTheorems
import SurfaceEmbed5D.Proofs.ResidualCurvature
import SurfaceEmbed5D.Proofs.CodazziWinding
import SurfaceEmbed5D.Proofs.GaussObstruction
import SurfaceEmbed5D.Proofs.KleinBottle
import SurfaceEmbed5D.Proofs.ErrorAbsorption
import SurfaceEmbed5D.Proofs.LimitEmbedding
import SurfaceEmbed5D.Proofs.GraphDegree
import SurfaceEmbed5D.Proofs.ShortStartAnalysis
import SurfaceEmbed5D.Proofs.DisjointBalls
import SurfaceEmbed5D.Proofs.ModelWitness

@[expose] public section

namespace SurfaceEmbed5D

open scoped BigOperators Matrix

/-! ### Part I: Main Theorems and Corollaries (Section 1) -/

/-- Theorem 1.1 (existence in `ℝ⁵`): Every smooth Riemannian surface without boundary admits a
smooth isometric embedding in `ℝ⁵`. -/
theorem theorem_1_1_existence_R5
    (T : SurfaceTheory) (I : PaperInputs T)
    (S : T.Surface) (g : T.Metric S) :
    ∃ f : T.Carrier S → Vec 5, T.IsIsometricEmbedding g f :=
  Proofs.theorem_1_1_existence_R5 T I S g

/-- Theorem 1.1 (lower bound): No dimension `m ≤ 4` admits a smooth isometric embedding of every
smooth Riemannian surface, even among connected closed surfaces (obstructed by the round real
projective plane via the Gauss equation and Massey's theorem). -/
theorem theorem_1_1_lower_bound
    (T : SurfaceTheory) (I : PaperInputs T) :
    ∀ m : ℕ, m ≤ 4 →
      ¬ (∀ (S : T.Surface), T.isClosed S → T.isConnected S →
          ∀ g : T.Metric S, ∃ f : T.Carrier S → Vec m, T.IsIsometricEmbedding g f) :=
  Proofs.theorem_1_1_lower_bound T I

/-- Theorem 1.1(1) (closed surfaces, `m = 4 + k ≥ 5`): On a closed Riemannian surface every
distance-nonincreasing map into `ℝ^{4 + k}` (`k ≥ 1`) is uniformly approximable by smooth
isometric embeddings. -/
theorem theorem_1_1_part1_closed_approx
    (T : SurfaceTheory) (I : PaperInputs T)
    {S : T.Surface} {k : ℕ} (hk : 1 ≤ k)
    (g : T.Metric S) (f₀ : T.Carrier S → Vec (4 + k))
    (hclosed : T.isClosed S) (hshort : T.IsDistNonincreasing g f₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : T.Carrier S → Vec (4 + k),
      T.IsIsometricEmbedding g f ∧ UniformClose f f₀ ε :=
  Proofs.theorem_1_1_part1_closed_approx T I hk g f₀ hclosed hshort ε hε

/-- Theorem 1.1(2) (open surfaces, `m = 4 + k ≥ 5`): On an open Riemannian surface every proper
smooth strictly short map into `ℝ^{4 + k}` (`k ≥ 1`) admits approximations by proper smooth
isometric embeddings with pointwise error smaller than any prescribed positive continuous
function `η`. -/
theorem theorem_1_1_part2_open_approx
    (T : SurfaceTheory) (I : PaperInputs T)
    {S : T.Surface} {k : ℕ} (hk : 1 ≤ k)
    (g : T.Metric S) (f₀ : T.Carrier S → Vec (4 + k)) (η : T.Carrier S → ℝ)
    (hopen : T.isOpen S) (hsmooth : T.IsSmoothMap f₀)
    (hshort : T.IsStrictlyShort g f₀) (hproper : T.IsProperVecMap f₀)
    (hη : T.IsPositiveTolerance η) :
    ∃ f : T.Carrier S → Vec (4 + k),
      T.IsIsometricEmbedding g f ∧ T.IsProperVecMap f ∧ FineClose f f₀ η :=
  Proofs.theorem_1_1_part2_open_approx T I hk g f₀ η hopen hsmooth hshort hproper hη

/-- Theorem 1.2(1) (`ℝ⁴`, open connected surface): Every smooth strictly short embedding of a
connected open surface into `ℝ⁴` can be approximated in the fine `C⁰` topology by smooth
isometric embeddings. -/
theorem theorem_1_2_part1_open
    (T : SurfaceTheory) (I : PaperInputs T)
    {S : T.Surface} (g : T.Metric S) (f₀ : T.Carrier S → Vec 4) (η : T.Carrier S → ℝ)
    (hconn : T.isConnected S) (hopen : T.isOpen S)
    (hemb : T.IsSmoothEmbedding f₀) (hshort : T.IsStrictlyShort g f₀)
    (hη : T.IsPositiveTolerance η) :
    ∃ f : T.Carrier S → Vec 4,
      T.IsIsometricEmbedding g f ∧ FineClose f f₀ η :=
  Proofs.theorem_1_2_part1_open T I g f₀ η hconn hopen hemb hshort hη

/-- Theorem 1.2(2) (`ℝ⁴`, closed connected surface with vanishing normal Euler number): Every
smooth strictly short embedding with `e(f₀) = 0` admits fine `C⁰` approximation by smooth
isometric embeddings smoothly isotopic to `f₀`. -/
theorem theorem_1_2_part2_euler_zero
    (T : SurfaceTheory) (I : PaperInputs T)
    {S : T.Surface} (g : T.Metric S) (f₀ : T.Carrier S → Vec 4) (η : T.Carrier S → ℝ)
    (hconn : T.isConnected S) (hclosed : T.isClosed S)
    (hemb : T.IsSmoothEmbedding f₀) (hshort : T.IsStrictlyShort g f₀)
    (heuler : T.normalEuler f₀ = 0) (hη : T.IsPositiveTolerance η) :
    ∃ f : T.Carrier S → Vec 4,
      T.IsIsometricEmbedding g f ∧ FineClose f f₀ η ∧ T.SmoothIsotopic f₀ f :=
  Proofs.theorem_1_2_part2_euler_zero T I g f₀ η hconn hclosed hemb hshort heuler hη

/-- Theorem 1.2(3) (`ℝ⁴`, connected surface with `K_g(p) < 0` somewhere): Every smooth strictly
short embedding admits fine `C⁰` approximation by smooth isometric embeddings; when `S` is
closed, `f` may be chosen smoothly isotopic to `f₀`. -/
theorem theorem_1_2_part3_neg_curv
    (T : SurfaceTheory) (I : PaperInputs T)
    {S : T.Surface} (g : T.Metric S) (f₀ : T.Carrier S → Vec 4) (η : T.Carrier S → ℝ)
    (hconn : T.isConnected S)
    (hemb : T.IsSmoothEmbedding f₀) (hshort : T.IsStrictlyShort g f₀)
    (hneg : T.HasNegCurvSomewhere g) (hη : T.IsPositiveTolerance η) :
    ∃ f : T.Carrier S → Vec 4,
      T.IsIsometricEmbedding g f ∧ FineClose f f₀ η ∧
      (T.isClosed S → T.SmoothIsotopic f₀ f) :=
  Proofs.theorem_1_2_part3_neg_curv T I g f₀ η hconn hemb hshort hneg hη

/-- Corollary 1.3 (open bounded + one-point compactification): Every connected open Riemannian
surface has a bounded smooth isometric embedding into `ℝ⁴` extending to a topological embedding
of its one-point compactification. -/
theorem corollary_1_3_open_bounded_onepoint
    (T : SurfaceTheory) (I : PaperInputs T)
    (S : T.Surface) (g : T.Metric S)
    (hconn : T.isConnected S) (hopen : T.isOpen S) :
    ∃ f : T.Carrier S → Vec 4, T.IsBoundedOnePointIsoEmbed g f :=
  Proofs.corollary_1_3_open_bounded_onepoint T I S g hconn hopen

/-- Corollary 1.3 (open complete proper): Every complete connected open Riemannian surface
admits a proper smooth isometric embedding into `ℝ⁴`. -/
theorem corollary_1_3_open_complete_proper
    (T : SurfaceTheory) (I : PaperInputs T)
    (S : T.Surface) (g : T.Metric S)
    (hconn : T.isConnected S) (hopen : T.isOpen S) (hcomp : T.isComplete g) :
    ∃ f : T.Carrier S → Vec 4,
      T.IsIsometricEmbedding g f ∧ T.IsProperVecMap f :=
  Proofs.corollary_1_3_open_complete_proper T I S g hconn hopen hcomp

/-- Corollary 1.3 (closed surfaces other than `ℝP²`): Every connected closed Riemannian surface
other than the real projective plane embeds smoothly and isometrically in `ℝ⁴`. -/
theorem corollary_1_3_closed_non_RP2
    (T : SurfaceTheory) (I : PaperInputs T)
    (S : T.Surface) (g : T.Metric S)
    (hconn : T.isConnected S) (hclosed : T.isClosed S) (hnotRP2 : ¬ T.isRP2 S) :
    ∃ f : T.Carrier S → Vec 4, T.IsIsometricEmbedding g f :=
  Proofs.corollary_1_3_closed_non_RP2 T I S g hconn hclosed hnotRP2

/-- Corollary 1.3 (negative curvature somewhere, every isotopy class): On a connected closed
surface with Gaussian curvature negative somewhere (including `ℝP²`), every smooth isotopy class
of embeddings in `ℝ⁴` contains a smooth isometric embedding. -/
theorem corollary_1_3_neg_curv_every_isotopy
    (T : SurfaceTheory) (I : PaperInputs T)
    (S : T.Surface) (g : T.Metric S) (f₀ : T.Carrier S → Vec 4)
    (hconn : T.isConnected S) (hclosed : T.isClosed S)
    (hneg : T.HasNegCurvSomewhere g) (hemb : T.IsSmoothEmbedding f₀) :
    ∃ f : T.Carrier S → Vec 4,
      T.IsIsometricEmbedding g f ∧ T.SmoothIsotopic f₀ f :=
  Proofs.corollary_1_3_neg_curv_every_isotopy T I S g f₀ hconn hclosed hneg hemb

/-! ### Part II: Supporting Propositions and Lemmas (Sections 2–4) -/

/-- Lemma 2.3 (prepared finite sequence on a closed surface): Applying Lemma 2.2 in order across
`n` prepared disks yields uniform approximation and fixed-`u` lift isotopy to an immersion with
`γ(f) = g` and embedded lift `(f, u)`. -/
theorem lemma_2_3_prepared
    (T : SurfaceTheory) (A : AssemblyInputs T)
    {S : T.Surface} {k : ℕ} (g : T.Metric S)
    (F : T.Carrier S → Vec 4) (u : T.Carrier S → Vec k) (n : ℕ)
    (hclosed : T.isClosed S) (hprep : A.PreparedState g F u n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : T.Carrier S → Vec 4,
      T.IsImmersion f ∧ T.pullbackMetric f = g ∧
      UniformClose f F ε ∧ T.IsEmbeddedLift f u ∧ T.LiftIsotopicFixedU F f u :=
  Proofs.lemma_2_3_prepared T A g F u n hclosed hprep ε hε

/-- Proposition 2.1 (closed surface assembly with fixed extra coordinates `u`): Given `γ(F) < g`,
embedded lift `(F, u)`, and a smooth unit normal to `F`, produces immersions `f` with `γ(f) = g`,
fine `C⁰` bound `|f - F| < η`, embedded lift `(f, u)`, and fixed-`u` lift isotopy. -/
theorem prop_2_1_assembly_closed
    (T : SurfaceTheory) (A : AssemblyInputs T)
    {S : T.Surface} {k : ℕ} (g : T.Metric S)
    (F : T.Carrier S → Vec 4) (u : T.Carrier S → Vec k) (η : T.Carrier S → ℝ)
    (hclosed : T.isClosed S) (himm : T.IsImmersion F)
    (hshort : T.metricLt (T.pullbackMetric F) g) (hlift : T.IsEmbeddedLift F u)
    (hnorm : T.HasSmoothUnitNormal F) (hη : T.IsPositiveTolerance η) :
    ∃ f : T.Carrier S → Vec 4,
      T.IsImmersion f ∧ T.pullbackMetric f = g ∧
      FineClose f F η ∧ T.IsEmbeddedLift f u ∧ T.LiftIsotopicFixedU F f u :=
  Proofs.prop_2_1_assembly_closed T A g F u η hclosed himm hshort hlift hnorm hη

/-- Proposition 2.1 (open surface assembly with fixed extra coordinates `u`): Given `γ(F) < g`,
embedded lift `(F, u)`, and a smooth unit normal to `F`, produces immersions `f` with `γ(f) = g`,
fine `C⁰` bound `|f - F| < η`, and embedded lift `(f, u)`. -/
theorem prop_2_1_assembly_open
    (T : SurfaceTheory) (A : AssemblyInputs T)
    {S : T.Surface} {k : ℕ} (g : T.Metric S)
    (F : T.Carrier S → Vec 4) (u : T.Carrier S → Vec k) (η : T.Carrier S → ℝ)
    (hopen : T.isOpen S) (himm : T.IsImmersion F)
    (hshort : T.metricLt (T.pullbackMetric F) g) (hlift : T.IsEmbeddedLift F u)
    (hnorm : T.HasSmoothUnitNormal F) (hη : T.IsPositiveTolerance η) :
    ∃ f : T.Carrier S → Vec 4,
      T.IsImmersion f ∧ T.pullbackMetric f = g ∧
      FineClose f F η ∧ T.IsEmbeddedLift f u :=
  Proofs.prop_2_1_assembly_open T A g F u η hopen himm hshort hlift hnorm hη

/-- Proposition 3.1 (placing the normal Euler class in negative curvature): On a closed connected
surface with `γ(F) < g`, embedded lift `(F, u)`, and `K_g < 0` somewhere, approximates `F`
uniformly by smooth isometric immersions `F'` of `g` in `ℝ⁴` with embedded lift `(F', u)`
smoothly isotopic to `(F, u)` keeping `u` fixed. -/
theorem prop_3_1_negative
    (T : SurfaceTheory) (A : AssemblyInputs T) (N : NegativeCurvInputs T A)
    {S : T.Surface} {k : ℕ} (g : T.Metric S)
    (F : T.Carrier S → Vec 4) (u : T.Carrier S → Vec k)
    (hclosed : T.isClosed S) (hconn : T.isConnected S) (himm : T.IsImmersion F)
    (hshort : T.metricLt (T.pullbackMetric F) g) (hlift : T.IsEmbeddedLift F u)
    (hneg : T.HasNegCurvSomewhere g) (ε : ℝ) (hε : 0 < ε) :
    ∃ F' : T.Carrier S → Vec 4,
      T.IsImmersion F' ∧ T.pullbackMetric F' = g ∧
      UniformClose F' F ε ∧ T.IsEmbeddedLift F' u ∧ T.LiftIsotopicFixedU F F' u :=
  Proofs.prop_3_1_negative T A N g F u hclosed hconn himm hshort hlift hneg ε hε

/-- Proposition 4.2 (short starting embeddings on open surfaces): Every connected open surface
admits a bounded smooth strictly short embedding in `ℝ⁴` extending to its one-point
compactification; if complete, it also admits a proper smooth strictly short embedding. -/
theorem prop_4_2_shortstart
    (T : SurfaceTheory) (H : ShortStartInputs T)
    (S : T.Surface) (g : T.Metric S)
    (hconn : T.isConnected S) (hopen : T.isOpen S) :
    (∃ f₀ : T.Carrier S → Vec 4,
      T.IsSmoothEmbedding f₀ ∧ T.IsStrictlyShort g f₀ ∧
      IsBoundedMap f₀ ∧ @ExtendsToOnePointEmbedding (T.Carrier S) (T.topSpace S) f₀) ∧
    (T.isComplete g →
      ∃ f₁ : T.Carrier S → Vec 4,
        T.IsSmoothEmbedding f₁ ∧ T.IsStrictlyShort g f₁ ∧ T.IsProperVecMap f₁) :=
  Proofs.prop_4_2_shortstart T H S g hconn hopen

/-- Proposition 4.4 (connected closed and open `C⁰` residual-shortness consequences in dimension
`m = 4 + k ≥ 5`): given the supplied generic approximants on connected closed surfaces and open
surfaces (recording the fine `C⁰` bound `FineClose` on open surfaces), derives strict shortness
of `F` for the residual metric `g - du · du` in both cases. -/
theorem prop_4_4_generic
    (T : SurfaceTheory) (G : HighDimInputs T)
    {k : ℕ} (hk : 1 ≤ k) :
    (∀ (S : T.Surface) (g : T.Metric S) (f₀ : T.Carrier S → Vec (4 + k)) (ε : ℝ),
      T.isClosed S → T.isConnected S → T.IsDistNonincreasing g f₀ → 0 < ε →
        ∃ (F : T.Carrier S → Vec 4) (u : T.Carrier S → Vec k),
          T.IsImmersion F ∧ T.IsSmoothMap u ∧ T.IsEmbeddedLift F u ∧
          T.metricLt (T.pullbackMetric F) (T.residualMetric g u) ∧
          T.HasNegCurvSomewhere (T.residualMetric g u) ∧
          UniformClose (liftMap F u) f₀ ε) ∧
    (∀ (S : T.Surface) (g : T.Metric S) (f₀ : T.Carrier S → Vec (4 + k)) (η : T.Carrier S → ℝ),
      T.isOpen S → T.IsSmoothMap f₀ → T.IsStrictlyShort g f₀ → T.IsProperVecMap f₀ →
      T.IsPositiveTolerance η →
        ∃ (F : T.Carrier S → Vec 4) (u : T.Carrier S → Vec k),
          T.IsImmersion F ∧ T.IsSmoothMap u ∧ T.IsEmbeddedLift F u ∧
          T.metricLt (T.pullbackMetric F) (T.residualMetric g u) ∧
          T.IsProperVecMap (liftMap F u) ∧
          FineClose (liftMap F u) f₀ η) :=
  Proofs.prop_4_4_generic T G hk

/-! ### Part III: Unconditional Concrete Mathematical Core (Zero External Surface Hypotheses) -/

/-- Lemma 4.3 (positive definiteness of `Q`): If `g` and `h = g - duᵀ du` are symmetric positive
definite `2 × 2` matrices, then `Q⁻¹ = I_k - du · g⁻¹ · duᵀ` and its inverse `Q` are symmetric
positive definite, with strictly positive diagonal entries `Q i i > 0`. -/
theorem lemma_4_3_Q_posDef
    {k : ℕ} (g : Matrix (Fin 2) (Fin 2) ℝ) (du : Matrix (Fin k) (Fin 2) ℝ)
    (hg : g.PosDef) (hh : (residualLocalMetric g du).PosDef) :
    (residualQInv g du).PosDef ∧ (residualQInv g du)⁻¹.PosDef ∧
    ∀ i : Fin k, 0 < (residualQInv g du)⁻¹ i i :=
  Core.lemma_4_3_Q_posDef g du hg hh

/-- Lemma 4.3 (ambient graph normals and Gauss curvature identity): Under `g > 0` and
`h = g - duᵀ du > 0`, the graph in `(ℝ², g) × (ℝᵏ, -δ_k)` has induced metric `h`, orthogonal
normals `N(a) = (g⁻¹ duᵀ a, a)` with metric `-Q⁻¹`, normal projection `N(Q U)` for `(0, U)`,
and exact Gauss curvature shift `K_h det h = K_g det g - ⟨Q U₁₁, U₂₂⟩ + ⟨Q U₁₂, U₁₂⟩`. -/
theorem lemma_4_3_residual_curvature_identity
    {k : ℕ} (g : Matrix (Fin 2) (Fin 2) ℝ) (du : Matrix (Fin k) (Fin 2) ℝ)
    (hg : g.PosDef) (hh : (residualLocalMetric g du).PosDef) :
    let Q := (residualQInv g du)⁻¹
    (∀ v w : Vec 2,
      ambientInner g (graphTangent du v) (graphTangent du w) =
        vecInner v ((residualLocalMetric g du).mulVec w)) ∧
    (∀ (v : Vec 2) (a : Vec k),
      ambientInner g (graphTangent du v) (graphNormal g du a) = 0) ∧
    (∀ a b : Vec k,
      ambientInner g (graphNormal g du a) (graphNormal g du b) =
        -vecInner ((residualQInv g du).mulVec a) b) ∧
    (∀ U b : Vec k,
      ambientInner g (0, U) (graphNormal g du b) =
        ambientInner g (graphNormal g du (Q.mulVec U)) (graphNormal g du b)) ∧
    (∀ (KgDetg : ℝ) (U11 U12 U22 : Vec k),
      KgDetg +
        ambientInner g (graphNormal g du (Q.mulVec U11)) (graphNormal g du (Q.mulVec U22)) -
        ambientInner g (graphNormal g du (Q.mulVec U12)) (graphNormal g du (Q.mulVec U12)) =
        residualCurvDet KgDetg Q U11 U12 U22) :=
  Core.lemma_4_3_residual_curvature_identity g du hg hh

/-- Proposition 4.4 (quadratic negative-curvature mechanism): Adding `t e_{i₀}` to both `U₁₁`
and `U₂₂` makes `K_h det h` a quadratic in `t` with leading coefficient `-Q_{i₀ i₀} < 0`, so
sufficiently large `t > 0` forces `K_h det h < 0`. -/
theorem prop_4_4_quadratic_neg_curv
    {k : ℕ} (i₀ : Fin k) (Q : Matrix (Fin k) (Fin k) ℝ) (hQ : Q.PosDef)
    (KgDetg : ℝ) (U11 U12 U22 : Vec k) :
    let e : Vec k := fun i => if i = i₀ then 1 else 0
    (∀ t : ℝ,
      residualCurvDet KgDetg Q (fun i => U11 i + t * e i) U12 (fun i => U22 i + t * e i) =
        -(Q i₀ i₀) * t ^ 2 -
          (vecInner (Q.mulVec U11) e + vecInner (Q.mulVec U22) e) * t +
          residualCurvDet KgDetg Q U11 U12 U22) ∧
    (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t →
      residualCurvDet KgDetg Q (fun i => U11 i + t * e i) U12 (fun i => U22 i + t * e i) < 0) :=
  Core.prop_4_4_quadratic_neg_curv i₀ Q hQ KgDetg U11 U12 U22

/-- Lemma 3.2 (fourth coordinate curvature shift): For `K < 0`, `ε = ±1`, and `κ = √(-K/2)`,
the fourth coordinate `w(x, y) = ε κ x y` has Hessian determinant `-κ²`, yielding residual
three-dimensional metric curvature `K_b = K - det D²w = -κ² < 0`. -/
theorem lemma_3_2_fourth_coord_curvature
    (K ε : ℝ) (hK : K < 0) (hε : ε = 1 ∨ ε = -1) :
    let κ := Real.sqrt (-K / 2)
    0 < κ ∧
    (0 * 0 - (ε * κ) * (ε * κ) = -(κ ^ 2)) ∧
    (K - (0 * 0 - (ε * κ) * (ε * κ)) = -(κ ^ 2)) ∧
    -(κ ^ 2) < 0 :=
  Core.lemma_3_2_fourth_coord_curvature K ε hK hε

/-- Lemma 3.2 (Codazzi symmetric hyperbolic diagonalization): For `L > 0` and `D > 0`, the `2 × 2`
Codazzi principal matrix has strictly distinct real characteristic speeds `(P ∓ √D) / L`, exact
left eigenvectors `(-(P ± √D)/L, 1)`, and globally invertible diagonalizing coordinates
`(L, P) ↦ ((P + √D)/L, (P - √D)/L)` onto `{r₁ > r₂}`. -/
theorem lemma_3_2_codazzi_diagonalization
    (L P D : ℝ) (hL : 0 < L) (hD : 0 < D) :
    codazziSpeedPlus L P D < codazziSpeedMinus L P D ∧
    (codazziMatrix L P D)ᵀ.mulVec (codazziLeftVecPlus L P D) =
      codazziSpeedPlus L P D • codazziLeftVecPlus L P D ∧
    (codazziMatrix L P D)ᵀ.mulVec (codazziLeftVecMinus L P D) =
      codazziSpeedMinus L P D • codazziLeftVecMinus L P D ∧
    codazziDiagInv D (codazziDiag D (L, P)) = (L, P) ∧
    (∀ r : ℝ × ℝ, r.2 < r.1 →
      codazziDiag D (codazziDiagInv D r) = r ∧ 0 < (codazziDiagInv D r).1) :=
  Core.lemma_3_2_codazzi_diagonalization L P D hL hD

/-- Lemma 3.2 and Section 3.3 (local angular normal winding `2ε` and crossing form): On concentric
circles, `B_I(T(θ), T(θ)) = -κ (cos 2θ, ε sin 2θ)` has constant positive norm `κ`, continuous
angle lift `π + 2εθ` with winding number `2ε`, and strictly positive self-crossing form
`Q(T, T) = κ² > 0`. -/
theorem lemma_3_2_local_winding_and_Q
    (κ ε : ℝ) (hκ : 0 < κ) (hε : ε = 1 ∨ ε = -1) (θ : ℝ) :
    localSecondForm κ ε (unitCircleTangent θ) =
      ![-κ * Real.cos (2 * θ), -κ * ε * Real.sin (2 * θ)] ∧
    vecNorm (localSecondForm κ ε (unitCircleTangent θ)) = κ ∧
    localSecondForm κ ε (unitCircleTangent θ) =
      ![κ * Real.cos (localNormalAngle ε θ), κ * Real.sin (localNormalAngle ε θ)] ∧
    localNormalAngle ε (θ + 2 * Real.pi) - localNormalAngle ε θ = 2 * ε * (2 * Real.pi) ∧
    crossingQ (localSecondForm κ ε (unitCircleTangent θ))
      (localSecondForm κ ε (unitCircleTangent θ))
      (localSecondForm κ ε (unitCircleTangent θ)) = κ ^ 2 :=
  Core.lemma_3_2_local_winding_and_Q κ ε hκ hε θ

/-- Section 5 (Gauss equation positive-curvature obstruction for Theorem 1.1 lower bound):
In an orthonormal tangent frame of a surface in `ℝ⁴`,
`K = |½(B₁₁ + B₂₂)|² - |½(B₁₁ - B₂₂)|² - |B₁₂|²`, so `K > 0` forces a nonzero mean curvature
normal vector `H ≠ 0`. -/
theorem gauss_equation_pos_curv_mean_ne_zero
    (B11 B12 B22 : Vec 2) :
    gaussCurvFromB B11 B12 B22 =
      vecNormSq (meanCurvFromB B11 B22) - vecNormSq (diffCurvFromB B11 B22) - vecNormSq B12 ∧
    (0 < gaussCurvFromB B11 B12 B22 → meanCurvFromB B11 B22 ≠ 0) :=
  Core.gauss_equation_pos_curv_mean_ne_zero B11 B12 B22

/-- Section 2.1 and Lemma 2.5 (prescribed jet crossing form): When `B_F(v, w) = γ(v, w) n` with
unit normal `|n| = 1`, the crossing form satisfies `Q(v, w) = γ(v, v) γ(w, w) > 0` and
`⟨A(v), n⟩ = γ(v, v) > 0`. -/
theorem lemma_2_5_crossing_Q_pos
    (n : Vec 2) (hn : vecNormSq n = 1) (gvv gww gvw : ℝ) (hv : 0 < gvv) (hw : 0 < gww) :
    let Av : Vec 2 := fun i => gvv * n i
    let Aw : Vec 2 := fun i => gww * n i
    let Z : Vec 2 := fun i => gvw * n i
    crossingQ Av Aw Z = gvv * gww ∧ 0 < crossingQ Av Aw Z ∧
    vecInner Av n = gvv ∧ 0 < vecInner Av n :=
  Core.lemma_2_5_crossing_Q_pos n hn gvv gww gvw hv hw

/-- Corollary 1.3 (explicit Wu–Peng Klein bottle embedding — quotient injectivity):
The explicit map `((3 + a) cos u, (3 + a) sin u, b, cos v)` satisfies `3 + a > 1` everywhere
and descends injectively to the Klein bottle quotient `(u + 2π, v) ~ (u, -v)`, `(u, v + 2π) ~ (u, v)`. -/
theorem klein_bottle_well_defined_and_injective :
    (∀ u v : ℝ, 1 < 3 + kleinA u v) ∧
    (∀ p q : ℝ × ℝ, kleinMap p.1 p.2 = kleinMap q.1 q.2 ↔ kleinEquiv p q) :=
  Core.klein_bottle_well_defined_and_injective

/-- Corollary 1.3 (explicit Wu–Peng Klein bottle embedding — 3D immersion and global normal):
The first three coordinates have everywhere nonvanishing cross product `∂_u K₃ × ∂_v K₃ ≠ 0`,
and the fourth coordinate vector `e₄` never lies in the tangent plane of `kleinMap` (so its
normal projection is nowhere zero, giving `e = 0`). -/
theorem klein_bottle_immersion_and_normal :
    (∀ u v : ℝ, cross3 (kleinMap3_u u v) (kleinMap3_v u v) ≠ 0) ∧
    (∀ u v α β : ℝ, α • kleinMap_u u v + β • kleinMap_v u v ≠ e4) :=
  Core.klein_bottle_immersion_and_normal

/-- Section 2.4 (signed error absorption identity (2.4)–(2.5) for Proposition 2.1):
Induction on `j` yields the exact partial-metric formula with error remainders `(Id - ∑_{k<j} T_k) E_i`,
and exact cancellation `γ_N = γ₀ + h` once all disk operators covering `h` and `E_i` have acted. -/
theorem prop_2_1_signed_error_absorption
    {V : Type*} [AddCommGroup V]
    (T : ℕ → (V →+ V)) (γ₀ h : V) (E γ : ℕ → V)
    (h0 : γ 0 = γ₀)
    (hstep : ∀ j : ℕ, γ (j + 1) = γ j + T j (h - ∑ i ∈ Finset.range j, E i) + E j)
    (hdisj : ∀ k i : ℕ, k ≤ i → T k (E i) = 0) :
    (∀ j : ℕ,
      γ j = γ₀ + (∑ k ∈ Finset.range j, T k h) +
        ∑ i ∈ Finset.range j, (E i - ∑ k ∈ Finset.range j, T k (E i))) ∧
    (∀ N : ℕ,
      (∑ k ∈ Finset.range N, T k h = h) →
      (∀ i : ℕ, i < N → ∑ k ∈ Finset.range N, T k (E i) = E i) →
      γ N = γ₀ + h) :=
  Core.prop_2_1_signed_error_absorption T γ₀ h E γ h0 hstep hdisj

/-- Section 2.4 (limit embedding and inverse continuity for Proposition 2.1):
A sequence of continuous maps `L_j : M → ℝ^m` on a metric space with monotone exhaustion `K_r`
and uniform step bounds `≤ 2^{-(j+3)} min(1, Δ_0, ..., Δ_j)` converges pointwise with uniform
geometric tail `≤ 2 · 2^{-(a+3)}` to a topological embedding `L_∞ : M → ℝ^m` preserving half
the pairwise separations `Δ_r / 2`. -/
theorem prop_2_1_limit_embedding
    {M : Type*} [MetricSpace M] {m : ℕ}
    (K : ℕ → Set M) (hK : ∀ p : M, ∃ r : ℕ, p ∈ K r)
    (hKmono : ∀ r : ℕ, K r ⊆ K (r + 1))
    (Δ : ℕ → ℝ) (hΔpos : ∀ r : ℕ, 0 < Δ r)
    (L : ℕ → M → Vec m) (hLcont : ∀ j : ℕ, Continuous (L j))
    (hsep : ∀ (r : ℕ) (p q : M), p ∈ K r →
      (1 : ℝ) / ((r : ℝ) + 1) ≤ dist p q → Δ r ≤ vecDist (L r p) (L r q))
    (hstep1 : ∀ (j : ℕ) (p : M), vecDist (L (j + 1) p) (L j p) ≤ (1 / 2 : ℝ) ^ (j + 3))
    (hstepΔ : ∀ (j r : ℕ), r ≤ j → ∀ p : M,
      vecDist (L (j + 1) p) (L j p) ≤ (1 / 2 : ℝ) ^ (j + 3) * Δ r) :
    ∃ L_inf : M → Vec m,
      (∀ p : M, Filter.Tendsto (fun j => L j p) Filter.atTop (nhds (L_inf p))) ∧
      (∀ (a : ℕ) (p : M), vecDist (L_inf p) (L a p) ≤ 2 * (1 / 2 : ℝ) ^ (a + 3)) ∧
      (∀ (r : ℕ) (p q : M), p ∈ K r →
        (1 : ℝ) / ((r : ℝ) + 1) ≤ dist p q → Δ r / 2 ≤ vecDist (L_inf p) (L_inf q)) ∧
      Topology.IsEmbedding L_inf :=
  Core.prop_2_1_limit_embedding K hK hKmono Δ hΔpos L hLcont hsep hstep1 hstepΔ

/-- Section 3.1 (finite spanning-tree degree transfer): On any finite rooted tree, moving integer
face degrees along edges towards the root zeroes every non-root face and concentrates the total
degree sum at the root; all faces vanish simultaneously iff the total initial sum is zero. -/
theorem graph_degree_transfer_finite
    (n : ℕ) (parent : Fin (n + 1) → Fin (n + 1))
    (hroot : parent 0 = 0)
    (hdec : ∀ i : Fin (n + 1), i ≠ 0 → (parent i).val < i.val)
    (deg : Fin (n + 1) → ℤ) :
    ∃ shift : Fin (n + 1) → ℤ,
      shift 0 = 0 ∧
      (∀ i : Fin (n + 1), i ≠ 0 →
        deg i - shift i +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j ≠ 0 ∧ parent j = i), shift j = 0) ∧
      (deg 0 - shift 0 +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j ≠ 0 ∧ parent j = 0), shift j =
        ∑ i : Fin (n + 1), deg i) :=
  Core.graph_degree_transfer_finite n parent hroot hdec deg

/-- Section 5 (open-surface dual-graph exhaustion degree clearing for Theorem 1.2(1)):
On an infinite locally finite directed exhaustion (`level v < level (next v)` with finite
preimages), every integer face-degree assignment is cleared identically to zero by edge
transfers that are finite at each vertex. -/
theorem graph_degree_clearing_open
    {V : Type*} [DecidableEq V]
    (level : V → ℕ) (next : V → V)
    (hinc : ∀ v : V, level v < level (next v))
    (pre : V → Finset V) (hpre : ∀ v u : V, u ∈ pre v ↔ next u = v)
    (deg : V → ℤ) :
    ∃ shift : V → ℤ,
      ∀ v : V, deg v - shift v + ∑ u ∈ pre v, shift u = 0 :=
  Core.graph_degree_clearing_open level next hinc pre hpre deg

/-- Section 4.1 (Proposition 4.2 properness stability and one-point compactification extension):
(a) A continuous map within uniform distance `< 1` of a proper map into `ℝ^m` is proper.
(b) A continuous injective map `f : M → ℝ⁴` avoiding `0` and tending to `0` along `cocompact M`
extends continuously and injectively to a topological embedding `OnePoint M → ℝ⁴`.
(c) In particular, `|f - (b ∘ h, aX)| < (b ∘ h) / 2` with `h` proper, `b > 0` tending to `0`,
and `aX → 0` along `cocompact M` yields `ExtendsToOnePointEmbedding f`. -/
theorem short_start_proper_and_onepoint :
    (∀ {M : Type*} [TopologicalSpace M] {m : ℕ} (f₀ f : M → Vec m),
      IsProperMap f₀ → Continuous f → UniformClose f f₀ 1 → IsProperMap f) ∧
    (∀ {M : Type*} [TopologicalSpace M] (f : M → Vec 4),
      Continuous f → Function.Injective f → (∀ p : M, f p ≠ 0) →
      Filter.Tendsto f (Filter.cocompact M) (nhds 0) →
      ExtendsToOnePointEmbedding f) ∧
    (∀ {M : Type*} [TopologicalSpace M]
      (h : M → ℝ) (b : ℝ → ℝ) (aX : M → Vec 3) (f : M → Vec 4),
      IsProperMap h → (∀ p : M, 1 ≤ h p) →
      (∀ t : ℝ, 0 < b t) → Filter.Tendsto b Filter.atTop (nhds 0) →
      Filter.Tendsto aX (Filter.cocompact M) (nhds 0) →
      Continuous f → Function.Injective f →
      (∀ p : M, vecDist (f p) (Fin.cons (b (h p)) (aX p)) < b (h p) / 2) →
      ExtendsToOnePointEmbedding f) :=
  Core.short_start_proper_and_onepoint

/-- Section 5 (Theorem 1.1 multi-component disjoint open balls embedding):
Gluing topological embeddings of open partition pieces `C i` into pairwise disjoint open balls
in `ℝ⁵` yields a global topological embedding into `ℝ⁵`. -/
theorem disjoint_open_balls_embedding
    {M ι : Type*} [TopologicalSpace M]
    (C : ι → Set M) (hopen : ∀ i : ι, IsOpen (C i))
    (hpart : ∀ p : M, ∃! i : ι, p ∈ C i)
    (F : M → Vec 5) (c : ι → Vec 5) (r : ι → ℝ)
    (hEmb : ∀ i : ι, Topology.IsEmbedding (fun x : C i => F x.1))
    (hBall : ∀ (i : ι) (x : C i), vecDist (F x.1) (c i) < r i)
    (hDisj : ∀ i j : ι, i ≠ j → ∀ y : Vec 5,
      vecDist y (c i) < r i → ¬ vecDist y (c j) < r j) :
    Topology.IsEmbedding F :=
  Core.disjoint_open_balls_embedding C hopen hpart F c r hEmb hBall hDisj

/-- Non-vacuity witness: the `SurfaceTheory` and `PaperInputs` interface structures possess a
consistent model (cannot derive `False`), establishing joint consistency of the interface
hypotheses. -/
theorem surface_theory_nonvacuous :
    ∃ T : SurfaceTheory, Nonempty (PaperInputs T) :=
  Core.surface_theory_nonvacuous

end SurfaceEmbed5D
