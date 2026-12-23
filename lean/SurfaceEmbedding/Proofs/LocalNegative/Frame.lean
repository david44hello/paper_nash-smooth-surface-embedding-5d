-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LocalNegative.Compat
public import SurfaceEmbedding.Proofs.LocalNegative.Frobenius

@[expose] public section

/-!
# The moving frame of a surface in `ℝ³`

The unknowns are the position `f` and the frame `(y₀, y₁, y₂) = (∂₀f, ∂₁f, ν)`. The system is `∂ᵢf = yᵢ`,
`∂ᵢyₖ = ∑ₗ (Cᵢ)ₖₗ yₗ`. The Gram matrix of the frame satisfies the same linear equation as `diag(b, 1)`.
-/

namespace SurfaceEmbedding.LocalNegative

open Set Topology
open scoped ContDiff

/-- The position and the frame. -/
abbrev Fr := E 3 × (Fin 3 → E 3)

section Form

/-- The map that puts the vector `l` of the frame into the place `k`. -/
noncomputable def unitF (k l : Fin 3) : Fr →L[ℝ] Fr :=
  (ContinuousLinearMap.inr ℝ (E 3) (Fin 3 → E 3)).comp
    ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 => E 3) k).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => E 3) l).comp
        (ContinuousLinearMap.snd ℝ (E 3) (Fin 3 → E 3))))

/-- The map that puts the vector `i` of the frame into the place of the position. -/
noncomputable def posF (i : Fin 2) : Fr →L[ℝ] Fr :=
  (ContinuousLinearMap.inl ℝ (E 3) (Fin 3 → E 3)).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => E 3) i.castSucc).comp
      (ContinuousLinearMap.snd ℝ (E 3) (Fin 3 → E 3)))

/-- The coordinate `i` of the plane as a linear form. -/
noncomputable def crd (i : Fin 2) : E 2 →L[ℝ] ℝ := EuclideanSpace.proj i

lemma crd_apply (i : Fin 2) (u : E 2) : crd i u = u i := rfl

/-- The coefficient form of the frame system. -/
noncomputable def form (C : Fin 2 → ℝ → E 2 → Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ × E 2) :
    E 2 →L[ℝ] Fr →L[ℝ] Fr :=
  ∑ i, (crd i).smulRight (posF i) +
    ∑ i, ∑ k, ∑ l, C i z.1 z.2 k l • (crd i).smulRight (unitF k l)

variable {C : Fin 2 → ℝ → E 2 → Matrix (Fin 3) (Fin 3) ℝ} {S : Set ℝ} {W : Set (E 2)}

lemma sum_unitF_apply (a : Fin 2 → Fin 3 → Fin 3 → ℝ) (u : E 2) (y : Fr) :
    (∑ i, ∑ k, ∑ l, a i k l • (crd i).smulRight (unitF k l)) u y =
      (0, fun k => ∑ i, ∑ l, (a i k l * u i) • y.2 l) := by
  simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, crd_apply, smul_smul]
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum, unitF]
  · funext k
    simp only [Prod.snd_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single k]
    · simp [unitF]
    · intro k' _ hk
      simp [unitF, Pi.single_eq_of_ne (Ne.symm hk)]
    · simp

lemma form_apply (z : ℝ × E 2) (u : E 2) (y : Fr) :
    form C z u y = (∑ i, u i • y.2 i.castSucc,
      fun k => ∑ i, ∑ l, (C i z.1 z.2 k l * u i) • y.2 l) := by
  have h1 : (∑ i, (crd i).smulRight (posF i)) u y = (∑ i, u i • y.2 i.castSucc, 0) := by
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, crd_apply]
    refine Prod.ext ?_ ?_
    · simp [posF]
    · simp [posF]
  have h2 := sum_unitF_apply (fun i k l => C i z.1 z.2 k l) u y
  rw [form, add_apply, add_apply, h1]
  refine (congrArg _ h2).trans ?_
  simp

lemma contDiffOn_sum_smul {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T₀ : X)
    (T : Fin 2 → Fin 3 → Fin 3 → X) (hC : ∀ i k l, Joint S W fun δ x => C i δ x k l) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E 2 => T₀ + ∑ i, ∑ k, ∑ l, C i z.1 z.2 k l • T i k l) (S ×ˢ W) :=
  contDiffOn_const.add (ContDiffOn.sum fun i _ => ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
    ContDiffOn.smul (hC i k l) contDiffOn_const)

lemma hasFDerivAt_sum_smul {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T₀ : X)
    (T : Fin 2 → Fin 3 → Fin 3 → X) {c : Fin 2 → Fin 3 → Fin 3 → E 2 → ℝ}
    {c' : Fin 2 → Fin 3 → Fin 3 → E 2 →L[ℝ] ℝ} {x : E 2}
    (h : ∀ i k l, HasFDerivAt (c i k l) (c' i k l) x) :
    HasFDerivAt (fun x => T₀ + ∑ i, ∑ k, ∑ l, c i k l x • T i k l)
      (∑ i, ∑ k, ∑ l, (c' i k l).smulRight (T i k l)) x :=
  (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ =>
    (h i k l).smul_const (T i k l)).const_add T₀

lemma contDiffOn_form (hC : ∀ i k l, Joint S W fun δ x => C i δ x k l) :
    ContDiffOn ℝ ∞ (form C) (S ×ˢ W) :=
  contDiffOn_sum_smul _ _ hC

lemma fderiv_eq_pd {φ : E 2 → ℝ} (x u : E 2) :
    fderiv ℝ φ x u = u 0 * pd 0 φ x + u 1 * pd 1 φ x := by
  conv_lhs => rw [eq_e_add_e u]
  simp [pd]

lemma eq_of_hasFDerivAt {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E 2 → X}
    {a b : E 2 →L[ℝ] X} {x : E 2} (h : HasFDerivAt f a x) (k : HasFDerivAt f b x) : a = b := h.unique k

lemma parD_form (hS : IsOpen S) (hW : IsOpen W) (hC : ∀ i k l, Joint S W fun δ x => C i δ x k l)
    {δ : ℝ} {x : E 2} (hδ : δ ∈ S) (hx : x ∈ W) (u v : E 2) (y : Fr) :
    parD (form C) (δ, x) u v y =
      (0, fun k => ∑ i, ∑ l, ((u 0 * pd 0 (fun x => C i δ x k l) x +
        u 1 * pd 1 (fun x => C i δ x k l) x) * v i) • y.2 l) := by
  have h1 := hasFDerivAt_parD (hS.prod hW) ((contDiffOn_form hC).of_le (by simp)) (t := δ) (q := x)
    ⟨hδ, hx⟩
  have h2 : ∀ i k l, HasFDerivAt (fun x => C i δ x k l) (fderiv ℝ (fun x => C i δ x k l) x) x :=
    fun i k l => (Residual.differentiableAt_of hW ((hC i k l).slice hδ) hx).hasFDerivAt
  have h3 := hasFDerivAt_sum_smul (∑ i, (crd i).smulRight (posF i))
    (fun i k l => (crd i).smulRight (unitF k l)) h2
  rw [eq_of_hasFDerivAt h1 h3, ← sum_unitF_apply]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, fderiv_eq_pd]

/-- The compatibility condition of the frame system. -/
lemma flat_form (hS : IsOpen S) (hW : IsOpen W) (hC : ∀ i k l, Joint S W fun δ x => C i δ x k l)
    {δ : ℝ} {x : E 2} (hδ : δ ∈ S) (hx : x ∈ W) (hcurv : curvM (fun i => C i δ) x = 0)
    (hsym : ∀ l, C 0 δ x 1 l = C 1 δ x 0 l) : Flat (form C) (δ, x) := by
  intro u v y
  have hR : ∀ k l, pd 0 (fun x => C 1 δ x k l) x = pd 1 (fun x => C 0 δ x k l) x -
      ∑ p, C 1 δ x k p * C 0 δ x p l + ∑ p, C 0 δ x k p * C 1 δ x p l := by
    intro k l
    have h := congrFun (congrFun hcurv k) l
    simp only [curvM, pdM, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.zero_apply] at h
    linarith
  rw [parD_form hS hW hC hδ hx, parD_form hS hW hC hδ hx]
  simp only [form_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Fin.sum_univ_two, Fin.sum_univ_three]
    change _ + (v 0 • ((_ : E 3) + _) + v 1 • ((_ : E 3) + _)) =
      _ + (u 0 • ((_ : E 3) + _) + u 1 • ((_ : E 3) + _))
    simp only [Fin.castSucc_zero, Fin.castSucc_one, hsym]
    module
  · funext k
    simp only [Prod.snd_add, Pi.add_apply, Fin.sum_univ_two, hR]
    simp only [Fin.sum_univ_three]
    module

end Form

section FrameEquations

variable {A : Fin 2 → E 2 → Matrix (Fin 3) (Fin 3) ℝ} {F : E 2 → Fr} {x : E 2} {r : ℝ}

/-- The frame system at a point. -/
def FrameAt (A : Fin 2 → E 2 → Matrix (Fin 3) (Fin 3) ℝ) (F : E 2 → Fr) (x : E 2) : Prop :=
  HasFDerivAt F ((form (fun i _ => A i) (0, x)).flip (F x)) x

lemma FrameAt.pos (h : FrameAt A F x) :
    HasFDerivAt (fun x => (F x).1) (∑ i : Fin 2, (crd i).smulRight ((F x).2 i.castSucc)) x := by
  have h1 := (ContinuousLinearMap.fst ℝ (E 3) (Fin 3 → E 3)).hasFDerivAt.comp x h
  refine h1.congr_fderiv ?_
  ext1 u
  change (form (fun i _ => A i) (0, x) u (F x)).1 = _
  rw [form_apply]
  simp [crd_apply]

lemma FrameAt.vec (h : FrameAt A F x) (k : Fin 3) :
    HasFDerivAt (fun x => (F x).2 k)
      (∑ i : Fin 2, (crd i).smulRight (∑ l, A i x k l • (F x).2 l)) x := by
  have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => E 3) k).comp
    (ContinuousLinearMap.snd ℝ (E 3) (Fin 3 → E 3))).hasFDerivAt.comp x h
  refine h1.congr_fderiv ?_
  ext1 u
  change (form (fun i _ => A i) (0, x) u (F x)).2 k = _
  rw [form_apply]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, crd_apply, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

/-- The difference of the Gram matrix of the frame and a matrix function. -/
noncomputable def gramDiff (F : E 2 → Fr) (B : E 2 → Matrix (Fin 3) (Fin 3) ℝ) (x : E 2) :
    Fin 3 → Fin 3 → ℝ := fun k l => inner ℝ ((F x).2 k) ((F x).2 l) - B x k l

/-- The derivative of the difference. -/
noncomputable def gramDer (A : Fin 2 → E 2 → Matrix (Fin 3) (Fin 3) ℝ) (Z : Fin 3 → Fin 3 → ℝ)
    (x : E 2) : E 2 →L[ℝ] Fin 3 → Fin 3 → ℝ :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.pi fun l =>
    ∑ i, (∑ p, (A i x k p * Z p l + A i x l p * Z k p)) • crd i

lemma gramDer_apply (Z : Fin 3 → Fin 3 → ℝ) (u : E 2) (k l : Fin 3) :
    gramDer A Z x u k l = ∑ i, (∑ p, (A i x k p * Z p l + A i x l p * Z k p)) * u i := by
  simp [gramDer, crd_apply]

lemma norm_gramDer_le {K : ℝ} (hK : ∀ i k l, |A i x k l| ≤ K) (Z : Fin 3 → Fin 3 → ℝ) :
    ‖gramDer A Z x‖ ≤ 12 * K * ‖Z‖ := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 0 0)
  have hZ : ∀ k l, |Z k l| ≤ ‖Z‖ := fun k l => (norm_le_pi_norm (Z k) l).trans (norm_le_pi_norm Z k)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  rw [gramDer_apply, Real.norm_eq_abs]
  have hu : ∀ i, |u i| ≤ ‖u‖ := fun i => PiLp.norm_apply_le u i
  have h1 : ∀ i, |(∑ p, (A i x k p * Z p l + A i x l p * Z k p)) * u i| ≤ 6 * K * ‖Z‖ * ‖u‖ := by
    intro i
    rw [abs_mul]
    refine mul_le_mul ?_ (hu i) (abs_nonneg _) (by positivity)
    calc |∑ p, (A i x k p * Z p l + A i x l p * Z k p)|
        ≤ ∑ p, |A i x k p * Z p l + A i x l p * Z k p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Fin 3, (K * ‖Z‖ + K * ‖Z‖) := by
          refine Finset.sum_le_sum fun p _ => (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have a1 := hK i k p
          have a2 := hK i l p
          have a3 := hZ p l
          have a4 := hZ k p
          gcongr
      _ = 6 * K * ‖Z‖ := by simp; ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by push_cast; ring)

lemma hasFDerivAt_gramDiff {B : E 2 → Matrix (Fin 3) (Fin 3) ℝ} (h : FrameAt A F x)
    (hBd : ∀ k l, DifferentiableAt ℝ (fun y => B y k l) x)
    (hB : ∀ i, pdM i B x = A i x * B x + B x * (A i x).transpose) :
    HasFDerivAt (gramDiff F B) (gramDer A (gramDiff F B x) x) x := by
  refine hasFDerivAt_pi.2 fun k => hasFDerivAt_pi.2 fun l => ?_
  have h1 := ((h.vec k).inner ℝ (h.vec l)).sub (hBd k l).hasFDerivAt
  refine h1.congr_fderiv ?_
  ext1 u
  have h2 : ∀ i, pd i (fun y => B y k l) x = ∑ p, (A i x k p * B x p l + B x k p * A i x l p) := by
    intro i
    have h3 := congrFun (congrFun (hB i) k) l
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib] at h3
    exact h3
  have h4 : (∑ i, (∑ p, (A i x k p * gramDiff F B x p l + A i x l p * gramDiff F B x k p)) • crd i) u =
      ∑ i, (∑ p, (A i x k p * gramDiff F B x p l + A i x l p * gramDiff F B x k p)) * u i := by
    simp [crd_apply]
  refine Eq.trans ?_ h4.symm
  rw [sub_apply, fderiv_eq_pd, h2, h2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    add_apply, ContinuousLinearMap.smulRight_apply, crd_apply, Fin.sum_univ_two, Fin.sum_univ_three,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, gramDiff]
  ring

/-- The Gram matrix of the frame. -/
lemma gram_eq {B : E 2 → Matrix (Fin 3) (Fin 3) ℝ} {K : ℝ}
    (h : ∀ x ∈ Metric.ball (0 : E 2) r, FrameAt A F x)
    (hBd : ∀ x ∈ Metric.ball (0 : E 2) r, ∀ k l, DifferentiableAt ℝ (fun y => B y k l) x)
    (hB : ∀ x ∈ Metric.ball (0 : E 2) r, ∀ i, pdM i B x = A i x * B x + B x * (A i x).transpose)
    (hK : ∀ x ∈ Metric.ball (0 : E 2) r, ∀ i k l, |A i x k l| ≤ K)
    (h0 : ∀ k l, inner ℝ ((F 0).2 k) ((F 0).2 l) = B 0 k l) {x : E 2}
    (hx : x ∈ Metric.ball (0 : E 2) r) (k l : Fin 3) :
    inner ℝ ((F x).2 k) ((F x).2 l) = B x k l := by
  have h1 := eq_zero_of_norm_fderiv_le (Z := gramDiff F B)
    (Z' := fun x => gramDer A (gramDiff F B x) x) (r := r) (C := 12 * K)
    (by funext k l; exact sub_eq_zero.2 (h0 k l))
    (fun x hx => hasFDerivAt_gramDiff (h x hx) (hBd x hx) (hB x hx))
    (fun x hx => norm_gramDer_le (hK x hx) _) x hx
  exact sub_eq_zero.1 (congrFun (congrFun h1 k) l)

end FrameEquations

end SurfaceEmbedding.LocalNegative
