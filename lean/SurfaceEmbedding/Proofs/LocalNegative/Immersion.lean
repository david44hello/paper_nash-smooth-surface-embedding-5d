-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LocalNegative.Frame

@[expose] public section

/-!
# The map into `ℝ⁴` built from a surface in `ℝ³` and the height `c x₀ x₁`
-/

namespace SurfaceEmbedding.LocalNegative

open Set Topology
open scoped ContDiff

section Height

/-- The height function `c x₀ x₁`. -/
def wf (c : ℝ) (x : E 2) : ℝ := c * (x 0 * x 1)

lemma contDiff_wf (c : ℝ) : ContDiff ℝ ∞ (wf c) := by
  unfold wf
  fun_prop

lemma hasFDerivAt_wf (c : ℝ) (x : E 2) :
    HasFDerivAt (wf c) (c • (x 0 • crd 1 + x 1 • crd 0)) x :=
  ((crd 0).hasFDerivAt.mul (crd 1).hasFDerivAt).const_mul c

lemma pd_wf (c : ℝ) (x : E 2) : pd 0 (wf c) x = c * x 1 ∧ pd 1 (wf c) x = c * x 0 := by
  rw [pd, pd, (hasFDerivAt_wf c x).fderiv]
  constructor <;> simp [crd_apply, e]

lemma pd_wf_zero (c : ℝ) (i : Fin 2) : pd i (wf c) 0 = 0 := by
  fin_cases i
  · exact (pd_wf c 0).1.trans (by simp)
  · exact (pd_wf c 0).2.trans (by simp)

lemma pd_const_mul_crd (c : ℝ) (i j : Fin 2) (x : E 2) :
    pd i (fun y : E 2 => c * y j) x = c * e i j := by
  have h : HasFDerivAt (fun y : E 2 => c * y j) (c • crd j) x := (crd j).hasFDerivAt.const_mul c
  rw [pd, h.fderiv]
  simp [crd_apply]

lemma pd_pd_wf (c : ℝ) (x : E 2) : pd 0 (pd 0 (wf c)) x = 0 ∧ pd 0 (pd 1 (wf c)) x = c ∧
    pd 1 (pd 0 (wf c)) x = c ∧ pd 1 (pd 1 (wf c)) x = 0 := by
  have h0 : pd 0 (wf c) = fun y => c * y 1 := funext fun y => (pd_wf c y).1
  have h1 : pd 1 (wf c) = fun y => c * y 0 := funext fun y => (pd_wf c y).2
  rw [h0, h1, pd_const_mul_crd, pd_const_mul_crd, pd_const_mul_crd, pd_const_mul_crd]
  simp [e]

end Height

/-- The vector of `ℝ⁴` with the first three coordinates `v` and the last coordinate `t`. -/
noncomputable def iota : E 3 × ℝ →L[ℝ] E 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 ![p.1 0, p.1 1, p.1 2, p.2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun a p => by ext i; fin_cases i <;> simp }

lemma iota_apply (p : E 3 × ℝ) : iota p = WithLp.toLp 2 ![p.1 0, p.1 1, p.1 2, p.2] := rfl

lemma inner_iota (p q : E 3 × ℝ) :
    inner ℝ (iota p) (iota q) = inner ℝ p.1 q.1 + p.2 * q.2 := by
  simp only [iota_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  simp
  ring

lemma iota_fst_inj {p q : E 3 × ℝ} (h : iota p = iota q) : p.1 = q.1 := by
  ext i
  have h0 := congrArg (fun v : E 4 => v 0) h
  have h1 := congrArg (fun v : E 4 => v 1) h
  have h2 := congrArg (fun v : E 4 => v 2) h
  fin_cases i
  · simpa [iota_apply] using h0
  · simpa [iota_apply] using h1
  · simpa [iota_apply] using h2

/-- The initial position and frame. -/
noncomputable def fr₀ : Fr := (0, fun k => EuclideanSpace.single k 1)

lemma norm_fr₀_le : ‖fr₀‖ ≤ 1 := by
  refine norm_prod_le_iff.2 ⟨by simp [fr₀], (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_⟩
  simp [fr₀]

lemma inner_fr₀ (k l : Fin 3) : inner ℝ (fr₀.2 k) (fr₀.2 l) = if k = l then (1 : ℝ) else 0 := by
  fin_cases k <;> fin_cases l <;> simp [fr₀, EuclideanSpace.inner_single_left]

/-- The map into `ℝ⁴`. -/
noncomputable def surf (F : E 2 → Fr) (c : ℝ) (x : E 2) : E 4 := iota ((F x).1, wf c x)

lemma surf_congr {F F' : E 2 → Fr} {c : ℝ} {x : E 2} (h : F x = F' x) : surf F c x = surf F' c x := by
  simp only [surf, h]

section Surf

variable {A : Fin 2 → E 2 → Matrix (Fin 3) (Fin 3) ℝ} {F : E 2 → Fr} {x : E 2} {r c : ℝ}

lemma pdv_surf (h : FrameAt A F x) (j : Fin 2) :
    pdv j (surf F c) x = iota ((F x).2 j.castSucc, pd j (wf c) x) := by
  have h1 := h.pos.prodMk ((contDiff_wf c).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (surf F c) _ x := HasFDerivAt.comp (g := ⇑iota) x iota.hasFDerivAt h1
  rw [pdv, h2.fderiv, ContinuousLinearMap.comp_apply]
  refine congrArg _ (Prod.ext ?_ rfl)
  change (∑ i : Fin 2, (crd i).smulRight ((F x).2 i.castSucc)) (e j) = (F x).2 j.castSucc
  rw [Fin.sum_univ_two, add_apply]
  fin_cases j <;> simp [crd_apply, e]

lemma inducedMat_surf (h : FrameAt A F x) (i j : Fin 2) : inducedMat (surf F c) x i j =
    inner ℝ ((F x).2 i.castSucc) ((F x).2 j.castSucc) + pd i (wf c) x * pd j (wf c) x := by
  rw [inducedMat_apply, pdv_surf h, pdv_surf h, inner_iota]

lemma pdv_pdv_surf (hr : 0 < r) (h : ∀ x ∈ Metric.ball (0 : E 2) r, FrameAt A F x) (i j : Fin 2) :
    pdv i (pdv j (surf F c)) 0 =
      iota (∑ l, A i 0 j.castSucc l • (F 0).2 l, pd i (pd j (wf c)) 0) := by
  have h0 := Metric.mem_ball_self (x := (0 : E 2)) hr
  have h1 : pdv j (surf F c) =ᶠ[𝓝 0] fun x => iota ((F x).2 j.castSucc, pd j (wf c) x) := by
    filter_upwards [Metric.ball_mem_nhds (0 : E 2) hr] with x hx using pdv_surf (h x hx) j
  have h2 : DifferentiableAt ℝ (pd j (wf c)) 0 :=
    Residual.differentiableAt_of isOpen_univ
      (Residual.contDiffOn_pd isOpen_univ (contDiff_wf c).contDiffOn j) (mem_univ 0)
  have h3 : HasFDerivAt (fun x => iota ((F x).2 j.castSucc, pd j (wf c) x)) _ 0 :=
    HasFDerivAt.comp (g := ⇑iota) 0 iota.hasFDerivAt (((h 0 h0).vec j.castSucc).prodMk h2.hasFDerivAt)
  rw [pdv_congr h1, pdv, h3.fderiv, ContinuousLinearMap.comp_apply]
  refine congrArg _ (Prod.ext ?_ rfl)
  change (∑ i : Fin 2, (crd i).smulRight (∑ l, A i 0 j.castSucc l • (F 0).2 l)) (e i) = _
  rw [Fin.sum_univ_two, add_apply]
  fin_cases i <;> simp [crd_apply, e]

/-- The projection to the first three coordinates is injective when the frame is close to the initial frame. -/
lemma injOn_surf (h : ∀ x ∈ Metric.ball (0 : E 2) r, FrameAt A F x)
    (hF : ∀ x ∈ Metric.ball (0 : E 2) r, ‖F x - fr₀‖ ≤ 1 / 4) :
    InjOn (surf F c) (Metric.ball 0 r) := by
  let T : E 2 →L[ℝ] E 3 := ∑ i : Fin 2, (crd i).smulRight (fr₀.2 i.castSucc)
  have hT : ∀ u : E 2, ‖T u‖ = ‖u‖ := by
    intro u
    have h1 : T u = WithLp.toLp 2 ![u 0, u 1, 0] := by
      change (∑ i : Fin 2, (crd i).smulRight (fr₀.2 i.castSucc)) u = _
      rw [Fin.sum_univ_two, add_apply]
      ext i
      fin_cases i <;> simp [crd_apply, fr₀]
    rw [h1, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hbound : ∀ x ∈ Metric.ball (0 : E 2) r,
      ‖(∑ i : Fin 2, (crd i).smulRight ((F x).2 i.castSucc)) - T‖ ≤ 1 / 2 := by
    intro x hx
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
    have h1 : ((∑ i : Fin 2, (crd i).smulRight ((F x).2 i.castSucc)) - T) u =
        u 0 • ((F x - fr₀).2 0) + u 1 • ((F x - fr₀).2 1) := by
      change (∑ i : Fin 2, (crd i).smulRight ((F x).2 i.castSucc)) u -
        (∑ i : Fin 2, (crd i).smulRight (fr₀.2 i.castSucc)) u = _
      rw [Fin.sum_univ_two, Fin.sum_univ_two, add_apply, add_apply]
      simp [crd_apply]
      module
    have h2 : ∀ k, ‖(F x - fr₀).2 k‖ ≤ 1 / 4 := fun k =>
      ((norm_le_pi_norm _ k).trans (norm_snd_le _)).trans (hF x hx)
    have h3 : ∀ i, ‖u i‖ ≤ ‖u‖ := fun i => PiLp.norm_apply_le u i
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h4 : ‖u 0‖ * ‖(F x - fr₀).2 0‖ ≤ ‖u‖ * (1 / 4) :=
      mul_le_mul (h3 0) (h2 0) (norm_nonneg _) (norm_nonneg _)
    have h5 : ‖u 1‖ * ‖(F x - fr₀).2 1‖ ≤ ‖u‖ * (1 / 4) :=
      mul_le_mul (h3 1) (h2 1) (norm_nonneg _) (norm_nonneg _)
    linarith
  intro x hx y hy hxy
  have h1 : (F x).1 = (F y).1 := iota_fst_inj hxy
  have h2 := (convex_ball (0 : E 2) r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun x => (F x).1) (φ := T) (C := 1 / 2)
    (fun x hx => (h x hx).pos.hasFDerivWithinAt) hbound hx hy
  rw [h1, sub_self, zero_sub, norm_neg, hT] at h2
  have h3 : ‖y - x‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 h3)).symm

/-- The jet at the centre. -/
lemma centerJet_surf {κ s : ℝ} (hr : 0 < r) (h : ∀ x ∈ Metric.ball (0 : E 2) r, FrameAt A F x)
    (hF : F 0 = fr₀) (hs : ContDiffAt ℝ ∞ (surf F (s * κ)) 0)
    (hA : ∀ i j l : Fin 2, A i 0 j.castSucc l.castSucc = 0) (h00 : A 0 0 0 2 = κ) (h01 : A 0 0 1 2 = 0)
    (h10 : A 1 0 0 2 = 0) (h11 : A 1 0 1 2 = -κ) : Paper.CenterJet κ s (surf F (s * κ)) := by
  have hz := h 0 (Metric.mem_ball_self hr)
  have hw := pd_pd_wf (s * κ) 0
  have a000 : A 0 0 0 0 = 0 := hA 0 0 0
  have a001 : A 0 0 0 1 = 0 := hA 0 0 1
  have a010 : A 0 0 1 0 = 0 := hA 0 1 0
  have a011 : A 0 0 1 1 = 0 := hA 0 1 1
  have a100 : A 1 0 0 0 = 0 := hA 1 0 0
  have a101 : A 1 0 0 1 = 0 := hA 1 0 1
  have a110 : A 1 0 1 0 = 0 := hA 1 1 0
  have a111 : A 1 0 1 1 = 0 := hA 1 1 1
  refine ⟨?_, fun v => ?_, fun v => ?_⟩
  · rw [surf, hF]
    ext i
    fin_cases i <;> simp [iota_apply, fr₀, wf]
  · rw [fderiv_eq_pdv, pdv_surf hz, pdv_surf hz, hF, pd_wf_zero, pd_wf_zero]
    ext i
    fin_cases i <;> simp [iota_apply, fr₀]
  · have h1 : ∀ i j, fderiv ℝ (fderiv ℝ (surf F (s * κ))) 0 (e i) (e j) =
        iota (∑ l, A i 0 j.castSucc l • (F 0).2 l, pd i (pd j (wf (s * κ))) 0) := fun i j => by
      rw [← pdv_pdv hs, pdv_pdv_surf hr h]
    set D := fderiv ℝ (fderiv ℝ (surf F (s * κ))) 0 with hD
    have h2 : ∀ a b : ℝ, D (a • e 0 + b • e 1) (a • e 0 + b • e 1) =
        (a * a) • D (e 0) (e 0) + (a * b) • D (e 0) (e 1) + (b * a) • D (e 1) (e 0) +
          (b * b) • D (e 1) (e 1) := by
      intro a b
      simp only [map_add, map_smul, add_apply, smul_apply]
      module
    have h3 := h2 (v 0) (v 1)
    rw [← eq_e_add_e v] at h3
    rw [h3, h1, h1, h1, h1, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, hF]
    simp only [Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, a000, a001, a010, a011, a100,
      a101, a110, a111, h00, h01, h10, h11]
    ext i
    fin_cases i <;> simp [iota_apply, fr₀] <;> ring

end Surf

end SurfaceEmbedding.LocalNegative
