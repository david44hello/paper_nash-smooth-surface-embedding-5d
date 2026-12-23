-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.MeanCurvature
public import SurfaceEmbedding.Proofs.ResidualCurvature

@[expose] public section

/-!
# The curvature under a change of coordinates of the plane

For `G' = Jᵀ (G ∘ ψ) J` with the Jacobian matrix `J` of `ψ`, the lowered Christoffel symbols of `G'` are
`Jᵀ (L(J, J) + G D²ψ)`. The curvature times the determinant is written with the lowered symbols. The third
derivatives of `ψ` cancel, and the rest is multilinear algebra.
-/

namespace SurfaceEmbedding.ChartTransfer

open Set Topology Filter Matrix
open scoped ContDiff

section Algebra

/-- The multilinear identity behind the invariance of the curvature. Here `J`, `H`, `T` stand for the
derivatives of `ψ`, `g` for the metric, `L` for the lowered symbols, `D` for their derivatives and `M` for the
products `⟨g⁻¹ L, L⟩`. -/
theorem curvature_algebra (J g : Fin 2 → Fin 2 → ℝ) (H L : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (T D M : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (hg : g 1 0 = g 0 1) (hH : ∀ a, H a 1 0 = H a 0 1)
    (hT : ∀ a, T a 1 0 1 = T a 0 1 1) (hL : ∀ c, L c 1 0 = L c 0 1)
    (h00 : D 1 0 0 0 = D 0 0 1 0) (h11 : D 1 1 0 1 = D 0 1 1 1)
    (h10 : D 0 1 1 0 - D 1 1 0 0 = D 1 0 0 1 - D 0 0 1 1)
    (hM₁ : ∀ a b, M 1 0 a b = M 0 1 a b) (hM₂ : ∀ a b, M a b 1 0 = M a b 0 1)
    (hM₃ : ∀ a b c d, M a b c d = M c d a b) :
    (∑ c, (H c 0 0 * (∑ a, ∑ b, J a 1 * J b 1 * L c a b + ∑ a, g c a * H a 1 1) +
        J c 0 * (∑ a, ∑ b, ((H a 0 1 * J b 1 + J a 1 * H b 0 1) * L c a b +
            J a 1 * J b 1 * ∑ d, D d c a b * J d 0) +
          ∑ a, ((∑ d, (L c d a + L a d c) * J d 0) * H a 1 1 + g c a * T a 0 1 1)))) -
      (∑ c, (H c 1 0 * (∑ a, ∑ b, J a 0 * J b 1 * L c a b + ∑ a, g c a * H a 0 1) +
        J c 0 * (∑ a, ∑ b, ((H a 1 0 * J b 1 + J a 0 * H b 1 1) * L c a b +
            J a 0 * J b 1 * ∑ d, D d c a b * J d 1) +
          ∑ a, ((∑ d, (L c d a + L a d c) * J d 1) * H a 0 1 + g c a * T a 1 0 1)))) -
      (∑ c, H c 1 1 * (∑ a, g c a * H a 0 0) + ∑ c, H c 1 1 * (∑ a, ∑ b, J a 0 * J b 0 * L c a b) +
        ∑ c, (∑ a, ∑ b, J a 1 * J b 1 * L c a b) * H c 0 0 +
        ∑ a, ∑ b, ∑ c, ∑ d, J a 1 * J b 1 * J c 0 * J d 0 * M a b c d) +
      (∑ c, H c 0 1 * (∑ a, g c a * H a 0 1) + ∑ c, H c 0 1 * (∑ a, ∑ b, J a 0 * J b 1 * L c a b) +
        ∑ c, (∑ a, ∑ b, J a 0 * J b 1 * L c a b) * H c 0 1 +
        ∑ a, ∑ b, ∑ c, ∑ d, J a 0 * J b 1 * J c 0 * J d 1 * M a b c d) =
    (J 0 0 * J 1 1 - J 0 1 * J 1 0) ^ 2 * (D 0 0 1 1 - D 1 0 0 1 - M 1 1 0 0 + M 0 1 0 1) := by
  have h10' : D 0 1 1 0 = D 1 1 0 0 + D 1 0 0 1 - D 0 0 1 1 := by linarith
  simp only [Fin.sum_univ_two, hg, hH, hT, hL, h00, h11, h10', hM₁, hM₂, hM₃ 1 1 0 0, hM₃ 1 1 0 1,
    hM₃ 0 1 0 0]
  ring

variable {G J : Matrix (Fin 2) (Fin 2) ℝ}

/-- The form `G⁻¹` on the pulled back vectors. -/
theorem quad_pull (hJ : J.det ≠ 0) (v v' : Fin 2 → ℝ) :
    ((Jᵀ * G * J)⁻¹ *ᵥ (Jᵀ *ᵥ v)) ⬝ᵥ (Jᵀ *ᵥ v') = (G⁻¹ *ᵥ v) ⬝ᵥ v' := by
  rw [Residual.dotProduct_transpose_mulVec, mulVec_mulVec, mulVec_mulVec, inv_conj hJ]

/-- The form `G⁻¹` on sums `G h + l`. -/
theorem quad_add (hG : G.PosDef) (h h' l l' : Fin 2 → ℝ) :
    (G⁻¹ *ᵥ (l + G *ᵥ h)) ⬝ᵥ (l' + G *ᵥ h') =
      h ⬝ᵥ (G *ᵥ h') + h ⬝ᵥ l' + l ⬝ᵥ h' + (G⁻¹ *ᵥ l) ⬝ᵥ l' := by
  have h1 : ∀ v, G⁻¹ *ᵥ (G *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Residual.isUnit_det_of_posDef hG), one_mulVec]
  have h2 : (G⁻¹ *ᵥ l) ⬝ᵥ (G *ᵥ h') = l ⬝ᵥ h' := by
    rw [Residual.dotProduct_mulVec_swap hG.inv, h1, dotProduct_comm]
  rw [mulVec_add, h1, add_dotProduct, dotProduct_add, dotProduct_add, h2]
  ring

/-- A form on the vectors `L(J, J)`. -/
theorem quad_sum (P J : Matrix (Fin 2) (Fin 2) ℝ) (L : Fin 2 → Fin 2 → Fin 2 → ℝ) (i j k l : Fin 2) :
    (P *ᵥ fun c => ∑ a, ∑ b, J a i * J b j * L c a b) ⬝ᵥ
        (fun c => ∑ a, ∑ b, J a k * J b l * L c a b) =
      ∑ a, ∑ b, ∑ c, ∑ d, J a i * J b j * J c k * J d l *
        ((P *ᵥ fun m => L m a b) ⬝ᵥ fun m => L m c d) := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  ring

end Algebra

section Calculus

variable {W W' : Set (E 2)} {ψ : E 2 → E 2} {y : E 2} {G G' : E 2 → Matrix (Fin 2) (Fin 2) ℝ}

/-- The chain rule for partial derivatives. -/
theorem pd_comp {f : E 2 → ℝ} (hf : DifferentiableAt ℝ f (ψ y)) (hψ : DifferentiableAt ℝ ψ y)
    (i : Fin 2) :
    pd i (fun z => f (ψ z)) y = ∑ a, pd a f (ψ y) * pd i (fun z => ψ z a) y := by
  have h1 : fderiv ℝ (fun z => f (ψ z)) y = (fderiv ℝ f (ψ y)).comp (fderiv ℝ ψ y) :=
    fderiv_comp y hf hψ
  have h2 : ∀ a, pd i (fun z => ψ z a) y = fderiv ℝ ψ y (e i) a := fun a =>
    (Residual.pdv_apply hψ i a).symm
  simp only [h2, Fin.sum_univ_two]
  rw [pd, h1, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [eq_e_add_e (fderiv ℝ ψ y (e i)), map_add, map_smul, map_smul]
  simp only [pd, smul_eq_mul, mul_comm]

/-- The first derivatives `∂ᵢψₐ`. -/
noncomputable def jet₁ (ψ : E 2 → E 2) (a i : Fin 2) : E 2 → ℝ := pd i fun z => ψ z a

/-- The second derivatives `∂ᵢ∂ⱼψₐ`. -/
noncomputable def jet₂ (ψ : E 2 → E 2) (a i j : Fin 2) : E 2 → ℝ := pd i (jet₁ ψ a j)

/-- The third derivatives `∂ₘ∂ᵢ∂ⱼψₐ`. -/
noncomputable def jet₃ (ψ : E 2 → E 2) (a m i j : Fin 2) : E 2 → ℝ := pd m (jet₂ ψ a i j)

theorem contDiffOn_comp_apply (hψ : ContDiffOn ℝ ∞ ψ W') (a : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => ψ z a) W' :=
  (EuclideanSpace.proj a : E 2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hψ

theorem contDiffOn_jet₁ (hW' : IsOpen W') (hψ : ContDiffOn ℝ ∞ ψ W') (a i : Fin 2) :
    ContDiffOn ℝ ∞ (jet₁ ψ a i) W' :=
  Residual.contDiffOn_pd hW' (contDiffOn_comp_apply hψ a) i

theorem contDiffOn_jet₂ (hW' : IsOpen W') (hψ : ContDiffOn ℝ ∞ ψ W') (a i j : Fin 2) :
    ContDiffOn ℝ ∞ (jet₂ ψ a i j) W' :=
  Residual.contDiffOn_pd hW' (contDiffOn_jet₁ hW' hψ a j) i

theorem jet₂_symm (hW' : IsOpen W') (hψ : ContDiffOn ℝ ∞ ψ W') (hy : y ∈ W') (a i j : Fin 2) :
    jet₂ ψ a i j y = jet₂ ψ a j i y :=
  Residual.pd_comm hW' (contDiffOn_comp_apply hψ a) hy i j

theorem jet₃_symm (hW' : IsOpen W') (hψ : ContDiffOn ℝ ∞ ψ W') (hy : y ∈ W') (a : Fin 2) :
    jet₃ ψ a 1 0 1 y = jet₃ ψ a 0 1 1 y :=
  Residual.pd_comm hW' (contDiffOn_jet₁ hW' hψ a 1) hy 1 0

/-- The lowered symbols of the new metric, before the multiplication with `Jᵀ`. -/
noncomputable def pre (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (ψ : E 2 → E 2) (c i j : Fin 2) (z : E 2) :
    ℝ :=
  ∑ a, ∑ b, jet₁ ψ a i z * jet₁ ψ b j z * Residual.lowered G c a b (ψ z) +
    ∑ a, G (ψ z) c a * jet₂ ψ a i j z

variable (hW : IsOpen W) (hW' : IsOpen W') (hψ : ContDiffOn ℝ ∞ ψ W') (hmaps : MapsTo ψ W' W)
  (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) W) (hs : ∀ x ∈ W, ∀ i j, G x i j = G x j i)

include hW hs in
/-- The derivatives of the matrix, in terms of the lowered symbols. -/
theorem pd_eq_lowered {x : E 2} (hx : x ∈ W) (d c a : Fin 2) :
    pd d (fun z => G z c a) x = Residual.lowered G c d a x + Residual.lowered G a d c x := by
  have h1 : ∀ m i j, pd m (fun z => G z i j) x = pd m (fun z => G z j i) x := fun m i j =>
    Residual.pd_congr hW hx (fun z hz => hs z hz i j) m
  rw [Residual.lowered, Residual.lowered, h1 d a c, h1 c d a, h1 a d c]
  ring

include hW hs in
theorem lowered_symm {x : E 2} (hx : x ∈ W) (c a b : Fin 2) :
    Residual.lowered G c a b x = Residual.lowered G c b a x := by
  have h1 : pd c (fun z => G z a b) x = pd c (fun z => G z b a) x :=
    Residual.pd_congr hW hx (fun z hz => hs z hz a b) c
  rw [Residual.lowered, Residual.lowered, h1]
  ring

include hW hG in
/-- The derivatives of the lowered symbols in terms of the second derivatives of the matrix. -/
theorem pd_lowered_eq {x : E 2} (hx : x ∈ W) (d c a b : Fin 2) :
    pd d (Residual.lowered G c a b) x = (1 / 2) * (pd d (pd a fun z => G z b c) x +
      pd d (pd b fun z => G z a c) x - pd d (pd c fun z => G z a b) x) := by
  have hd : ∀ m i j, DifferentiableAt ℝ (pd m fun z => G z i j) x := fun m i j =>
    Residual.differentiableAt_of hW (Residual.contDiffOn_pd hW (hG i j) m) hx
  have h1 := Residual.pd_mul (x := x) (φ := fun _ => (1 / 2 : ℝ))
    (ψ := fun z => pd a (fun z => G z b c) z + pd b (fun z => G z a c) z - pd c (fun z => G z a b) z)
    (differentiableAt_const _) (((hd a b c).fun_add (hd b a c)).fun_sub (hd c a b)) d
  have h2 : pd d (fun _ : E 2 => (1 / 2 : ℝ)) x = 0 := by simp [pd]
  refine h1.trans ?_
  rw [h2, zero_mul, zero_add, Residual.pd_sub ((hd a b c).fun_add (hd b a c)) (hd c a b),
    Residual.pd_add (hd a b c) (hd b a c)]

include hW hG hs in
/-- The differences `∂₀L_{c1b} - ∂₁L_{c0b}` are antisymmetric in `b` and `c`. -/
theorem pd_lowered_antisymm {x : E 2} (hx : x ∈ W) (b c : Fin 2) :
    pd 0 (Residual.lowered G c 1 b) x - pd 1 (Residual.lowered G c 0 b) x =
      pd 1 (Residual.lowered G b 0 c) x - pd 0 (Residual.lowered G b 1 c) x := by
  have h1 : ∀ m n i j, pd m (pd n fun z => G z i j) x = pd m (pd n fun z => G z j i) x :=
    fun m n i j => Residual.pd_congr hW hx (fun z hz =>
      Residual.pd_congr hW hz (fun w hw => hs w hw i j) n) m
  simp only [pd_lowered_eq hW hG hx]
  rw [Residual.pd_comm hW (hG b c) hx 1 0, Residual.pd_comm hW (hG c b) hx 1 0]
  ring

section Composite

include hψ hW' in
theorem differentiableAt_ψ (hy : y ∈ W') : DifferentiableAt ℝ ψ y :=
  (hψ.contDiffAt (hW'.mem_nhds hy)).differentiableAt (by simp)

include hW hW' hψ hmaps in
theorem differentiableAt_comp {f : E 2 → ℝ} (hf : ContDiffOn ℝ ∞ f W) (hy : y ∈ W') :
    DifferentiableAt ℝ (fun z => f (ψ z)) y :=
  (Residual.differentiableAt_of hW hf (hmaps hy)).comp y (differentiableAt_ψ hW' hψ hy)

include hW hW' hψ hmaps hG in
/-- The derivatives of the new matrix. -/
theorem pd_pull (h : ∀ z ∈ W', ∀ i j, G' z i j =
      ∑ a, ∑ b, jet₁ ψ a i z * jet₁ ψ b j z * G (ψ z) a b) (hy : y ∈ W') (m i j : Fin 2) :
    pd m (fun z => G' z i j) y = ∑ a, ∑ b,
      ((jet₂ ψ a m i y * jet₁ ψ b j y + jet₁ ψ a i y * jet₂ ψ b m j y) * G (ψ y) a b +
        jet₁ ψ a i y * jet₁ ψ b j y * ∑ d, pd d (fun x => G x a b) (ψ y) * jet₁ ψ d m y) := by
  have hJ : ∀ a i, DifferentiableAt ℝ (jet₁ ψ a i) y := fun a i =>
    Residual.differentiableAt_of hW' (contDiffOn_jet₁ hW' hψ a i) hy
  have hg : ∀ a b, DifferentiableAt ℝ (fun z => G (ψ z) a b) y := fun a b =>
    differentiableAt_comp hW hW' hψ hmaps (hG a b) hy
  have h1 : ∀ a b, DifferentiableAt ℝ (fun z => jet₁ ψ a i z * jet₁ ψ b j z * G (ψ z) a b) y :=
    fun a b => ((hJ a i).fun_mul (hJ b j)).fun_mul (hg a b)
  refine (Residual.pd_congr hW' hy (fun z hz => h z hz i j) m).trans ?_
  refine (Residual.pd_sum (fun a _ => DifferentiableAt.fun_sum fun b _ => h1 a b) m).trans
    (Finset.sum_congr rfl fun a _ => ?_)
  refine (Residual.pd_sum (fun b _ => h1 a b) m).trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [Residual.pd_mul ((hJ a i).fun_mul (hJ b j)) (hg a b), Residual.pd_mul (hJ a i) (hJ b j),
    pd_comp (Residual.differentiableAt_of hW (hG a b) (hmaps hy)) (differentiableAt_ψ hW' hψ hy)]
  rfl

include hW hW' hψ hmaps hG hs in
/-- The lowered symbols of the new matrix. -/
theorem lowered_pull (h : ∀ z ∈ W', ∀ i j, G' z i j =
      ∑ a, ∑ b, jet₁ ψ a i z * jet₁ ψ b j z * G (ψ z) a b) (hy : y ∈ W') (k i j : Fin 2) :
    Residual.lowered G' k i j y = ∑ c, jet₁ ψ c k y * pre G ψ c i j y := by
  have s1 := fun a => jet₂_symm hW' hψ hy a j i
  have s2 := fun a => jet₂_symm hW' hψ hy a k i
  have s3 := fun a => jet₂_symm hW' hψ hy a k j
  have s4 := hs (ψ y) (hmaps hy) 1 0
  have s5 : ∀ d, pd d (fun z => G z 1 0) (ψ y) = pd d (fun z => G z 0 1) (ψ y) := fun d =>
    Residual.pd_congr hW (hmaps hy) (fun z hz => hs z hz 1 0) d
  rw [Residual.lowered, pd_pull hW hW' hψ hmaps hG h hy, pd_pull hW hW' hψ hmaps hG h hy,
    pd_pull hW hW' hψ hmaps hG h hy]
  simp only [pre, Residual.lowered, Fin.sum_univ_two, s1, s2, s3, s4, s5]
  ring

include hW hW' hψ hmaps hG in
theorem differentiableAt_pre (hy : y ∈ W') (c i j : Fin 2) : DifferentiableAt ℝ (pre G ψ c i j) y := by
  have hJ : ∀ a i, DifferentiableAt ℝ (jet₁ ψ a i) y := fun a i =>
    Residual.differentiableAt_of hW' (contDiffOn_jet₁ hW' hψ a i) hy
  refine DifferentiableAt.fun_add (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum
    fun b _ => ((hJ a i).fun_mul (hJ b j)).fun_mul ?_) (DifferentiableAt.fun_sum fun a _ => ?_)
  · exact differentiableAt_comp hW hW' hψ hmaps (Residual.contDiffOn_lowered hW hG c a b) hy
  · exact (differentiableAt_comp hW hW' hψ hmaps (hG c a) hy).fun_mul
      (Residual.differentiableAt_of hW' (contDiffOn_jet₂ hW' hψ a i j) hy)

include hW hW' hψ hmaps hG hs in
theorem pd_pre (hy : y ∈ W') (m c i j : Fin 2) :
    pd m (pre G ψ c i j) y = ∑ a, ∑ b,
        ((jet₂ ψ a m i y * jet₁ ψ b j y + jet₁ ψ a i y * jet₂ ψ b m j y) *
            Residual.lowered G c a b (ψ y) +
          jet₁ ψ a i y * jet₁ ψ b j y *
            ∑ d, pd d (Residual.lowered G c a b) (ψ y) * jet₁ ψ d m y) +
      ∑ a, ((∑ d, (Residual.lowered G c d a (ψ y) + Residual.lowered G a d c (ψ y)) *
          jet₁ ψ d m y) * jet₂ ψ a i j y + G (ψ y) c a * jet₃ ψ a m i j y) := by
  have hJ : ∀ a i, DifferentiableAt ℝ (jet₁ ψ a i) y := fun a i =>
    Residual.differentiableAt_of hW' (contDiffOn_jet₁ hW' hψ a i) hy
  have hH : ∀ a, DifferentiableAt ℝ (jet₂ ψ a i j) y := fun a =>
    Residual.differentiableAt_of hW' (contDiffOn_jet₂ hW' hψ a i j) hy
  have hg : ∀ a, DifferentiableAt ℝ (fun z => G (ψ z) c a) y := fun a =>
    differentiableAt_comp hW hW' hψ hmaps (hG c a) hy
  have hl : ∀ a b, DifferentiableAt ℝ (fun z => Residual.lowered G c a b (ψ z)) y := fun a b =>
    differentiableAt_comp hW hW' hψ hmaps (Residual.contDiffOn_lowered hW hG c a b) hy
  have hd := differentiableAt_ψ hW' hψ hy
  have h1 : ∀ a b, DifferentiableAt ℝ
      (fun z => jet₁ ψ a i z * jet₁ ψ b j z * Residual.lowered G c a b (ψ z)) y :=
    fun a b => ((hJ a i).fun_mul (hJ b j)).fun_mul (hl a b)
  have h2 : ∀ a, DifferentiableAt ℝ (fun z => G (ψ z) c a * jet₂ ψ a i j z) y := fun a =>
    (hg a).fun_mul (hH a)
  refine (Residual.pd_add (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
    h1 a b) (DifferentiableAt.fun_sum fun a _ => h2 a) m).trans (congrArg₂ _ ?_ ?_)
  · refine (Residual.pd_sum (fun a _ => DifferentiableAt.fun_sum fun b _ => h1 a b) m).trans
      (Finset.sum_congr rfl fun a _ => ?_)
    refine (Residual.pd_sum (fun b _ => h1 a b) m).trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [Residual.pd_mul ((hJ a i).fun_mul (hJ b j)) (hl a b), Residual.pd_mul (hJ a i) (hJ b j),
      pd_comp (Residual.differentiableAt_of hW (Residual.contDiffOn_lowered hW hG c a b) (hmaps hy)) hd]
    rfl
  · refine (Residual.pd_sum (fun a _ => h2 a) m).trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [Residual.pd_mul (hg a) (hH a),
      pd_comp (Residual.differentiableAt_of hW (hG c a) (hmaps hy)) hd]
    simp only [pd_eq_lowered hW hs (hmaps hy)]
    rfl

include hW hW' hψ hmaps hG hs in
theorem pd_lowered_pull (h : ∀ z ∈ W', ∀ i j, G' z i j =
      ∑ a, ∑ b, jet₁ ψ a i z * jet₁ ψ b j z * G (ψ z) a b) (hy : y ∈ W') (m k i j : Fin 2) :
    pd m (Residual.lowered G' k i j) y =
      ∑ c, (jet₂ ψ c m k y * pre G ψ c i j y + jet₁ ψ c k y * pd m (pre G ψ c i j) y) :=
  (Residual.pd_congr hW' hy (fun _ hz => lowered_pull hW hW' hψ hmaps hG hs h hz k i j) m).trans
    (Residual.pd_sum_mul
      (fun c => Residual.differentiableAt_of hW' (contDiffOn_jet₁ hW' hψ c k) hy)
      (fun c => differentiableAt_pre hW hW' hψ hmaps hG hy c i j) m)

end Composite

/-- The entries of the Jacobian matrix. -/
theorem jac_apply_eq (hψ : DifferentiableAt ℝ ψ y) (a i : Fin 2) : jac ψ y a i = jet₁ ψ a i y :=
  Residual.pdv_apply hψ i a

include hW hW' hψ hmaps hG in
/-- **The Gaussian curvature does not depend on the coordinates.** -/
theorem curvLocal_change (hGp : ∀ x ∈ W, (G x).PosDef) (hGp' : ∀ z ∈ W', (G' z).PosDef)
    (h : ∀ z ∈ W', G' z = (jac ψ z)ᵀ * G (ψ z) * jac ψ z) (hy : y ∈ W') :
    curvLocal G' y = curvLocal G (ψ y) := by
  have hsymm : ∀ {A : Matrix (Fin 2) (Fin 2) ℝ}, A.PosDef → ∀ i j, A i j = A j i :=
    fun hA i j => congrFun (congrFun (Residual.transpose_of_posDef hA) j) i
  have hs : ∀ x ∈ W, ∀ i j, G x i j = G x j i := fun x hx => hsymm (hGp x hx)
  have hx := hmaps hy
  have hJe : ∀ z ∈ W', ∀ a i, jac ψ z a i = jet₁ ψ a i z := fun z hz =>
    jac_apply_eq (differentiableAt_ψ hW' hψ hz)
  have h' : ∀ z ∈ W', ∀ i j, G' z i j =
      ∑ a, ∑ b, jet₁ ψ a i z * jet₁ ψ b j z * G (ψ z) a b := by
    intro z hz i j
    rw [h z hz]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, hJe z hz]
    ring
  have hG' : ∀ i j, ContDiffOn ℝ ∞ (fun z => G' z i j) W' := fun i j =>
    ContDiffOn.congr (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      ((contDiffOn_jet₁ hW' hψ a i).mul (contDiffOn_jet₁ hW' hψ b j)).mul
        ((hG a b).comp hψ hmaps)) fun z hz => h' z hz i j
  have hdet : (G' y).det = (jac ψ y).det ^ 2 * (G (ψ y)).det := by
    rw [h y hy, det_mul, det_mul, det_transpose]
    ring
  have hd' := (hGp' y hy).det_pos.ne'
  have hJ : (jac ψ y).det ≠ 0 := by
    intro h0
    rw [hdet, h0] at hd'
    simp at hd'
  have hd := (hGp _ hx).det_pos.ne'
  -- the lowered symbols as vectors
  have hlow : ∀ i j, (fun l => Residual.lowered G' l i j y) = (jac ψ y)ᵀ *ᵥ
      ((fun c => ∑ a, ∑ b, jac ψ y a i * jac ψ y b j * Residual.lowered G c a b (ψ y)) +
        G (ψ y) *ᵥ fun a => jet₂ ψ a i j y) := by
    intro i j
    funext k
    rw [lowered_pull hW hW' hψ hmaps hG hs h' hy]
    simp only [mulVec, dotProduct, Matrix.transpose_apply, hJe y hy, pre, Pi.add_apply]
  have hquad : ∀ i j k l, ((G' y)⁻¹ *ᵥ fun m => Residual.lowered G' m i j y) ⬝ᵥ
      (fun m => Residual.lowered G' m k l y) =
      (fun a => jet₂ ψ a i j y) ⬝ᵥ (G (ψ y) *ᵥ fun a => jet₂ ψ a k l y) +
        (fun a => jet₂ ψ a i j y) ⬝ᵥ
          (fun c => ∑ a, ∑ b, jac ψ y a k * jac ψ y b l * Residual.lowered G c a b (ψ y)) +
        (fun c => ∑ a, ∑ b, jac ψ y a i * jac ψ y b j * Residual.lowered G c a b (ψ y)) ⬝ᵥ
          (fun a => jet₂ ψ a k l y) +
        ∑ a, ∑ b, ∑ c, ∑ d, jac ψ y a i * jac ψ y b j * jac ψ y c k * jac ψ y d l *
          (((G (ψ y))⁻¹ *ᵥ fun m => Residual.lowered G m a b (ψ y)) ⬝ᵥ
            fun m => Residual.lowered G m c d (ψ y)) := by
    intro i j k l
    rw [hlow, hlow, h y hy, quad_pull hJ, quad_add (hGp _ hx), quad_sum]
  have hP := (hGp _ hx).inv
  have key := curvature_algebra (fun a i => jet₁ ψ a i y) (fun a b => G (ψ y) a b)
    (fun a i j => jet₂ ψ a i j y) (fun c a b => Residual.lowered G c a b (ψ y))
    (fun a m i j => jet₃ ψ a m i j y) (fun d c a b => pd d (Residual.lowered G c a b) (ψ y))
    (fun a b c d => ((G (ψ y))⁻¹ *ᵥ fun m => Residual.lowered G m a b (ψ y)) ⬝ᵥ
      fun m => Residual.lowered G m c d (ψ y))
    (hs _ hx 1 0) (fun a => jet₂_symm hW' hψ hy a 1 0) (fun a => jet₃_symm hW' hψ hy a)
    (fun c => lowered_symm hW hs hx c 1 0)
    (by linarith [pd_lowered_antisymm hW hG hs hx 0 0])
    (by linarith [pd_lowered_antisymm hW hG hs hx 1 1])
    (pd_lowered_antisymm hW hG hs hx 0 1)
    (fun a b => by simp only [lowered_symm hW hs hx _ 1 0])
    (fun a b => by simp only [lowered_symm hW hs hx _ 1 0])
    (fun a b c d => Residual.dotProduct_mulVec_swap hP _ _)
  have h1 := Residual.curvLocal_mul_det hW' hG' (fun z hz => (hGp' z hz).det_pos.ne')
    (fun z hz => hsymm (hGp' z hz)) hy
  have h2 := Residual.curvLocal_mul_det hW hG (fun z hz => (hGp z hz).det_pos.ne') hs hx
  have h3 : curvLocal G' y * (G' y).det =
      (jac ψ y).det ^ 2 * (curvLocal G (ψ y) * (G (ψ y)).det) := by
    rw [h1, h2, hquad, hquad, pd_lowered_pull hW hW' hψ hmaps hG hs h' hy,
      pd_lowered_pull hW hW' hψ hmaps hG hs h' hy]
    simp only [pd_pre hW hW' hψ hmaps hG hs hy, Matrix.det_fin_two (jac ψ y), hJe y hy]
    exact key
  refine mul_right_cancel₀ hd' (h3.trans ?_)
  rw [hdet]
  ring

end Calculus

end SurfaceEmbedding.ChartTransfer
