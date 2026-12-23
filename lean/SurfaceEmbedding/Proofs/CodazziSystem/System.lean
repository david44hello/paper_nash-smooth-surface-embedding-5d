-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CodazziSystem.Barrier

@[expose] public section

/-!
# The diagonal system and its a priori bounds

The system is `∂ₜu₀ = u₁ ∂₀u₀ + p₀(c, u)`, `∂ₜu₁ = u₀ ∂₀u₁ + p₁(c, u)` on the two-dimensional torus. The function `p`
is fixed and the coefficients `c(t, x)` vary. The variable `x₁` is a parameter: no derivative in this direction
occurs.
-/

namespace SurfaceEmbedding.CodazziSystem

open Set Topology Filter
open scoped ContDiff

/-- The other index. -/
def sw (i : Fin 2) : Fin 2 := 1 - i

@[simp] theorem sw_zero : sw 0 = 1 := rfl
@[simp] theorem sw_one : sw 1 = 0 := rfl

/-- The linear map `v ↦ (u₁ v₀, u₀ v₁)`, which depends linearly on `u`. -/
noncomputable def diagL : E 2 →L[ℝ] E 2 →L[ℝ] E 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => LinearMap.toContinuousLinearMap
        { toFun := fun v => WithLp.toLp 2 ![u 1 * v 0, u 0 * v 1]
          map_add' := fun v w => by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun a v => by ext i; fin_cases i <;> simp <;> ring }
      map_add' := fun u v => by ext w i; fin_cases i <;> simp [add_mul]
      map_smul' := fun a v => by ext w i; fin_cases i <;> simp <;> ring }

theorem diagL_apply (u v : E 2) (i : Fin 2) : diagL u v i = u (sw i) * v i := by
  fin_cases i <;> rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The coefficients of the system. -/
structure Coef (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  c : ℝ → E 2 → F
  smooth : ContDiff ℝ ∞ fun q : ℝ × E 2 => c q.1 q.2
  periodic : ∀ t, UnitPeriodic (c t)

/-- The system with the coefficients `C`. -/
noncomputable def sys (p : F × E 2 → E 2) (hp : ContDiff ℝ ∞ p) (C : Coef F) : HyperbolicSystem 2 2 where
  A j _ _ u := if j = 0 then diagL u else 0
  g t x u := p (C.c t x, u)
  smooth_A j := by
    by_cases h : j = 0
    · simp only [h, ite_true]
      exact diagL.contDiff.comp (contDiff_snd.comp contDiff_snd)
    · simp only [h, ite_false]
      exact contDiff_const
  smooth_g := hp.comp ((C.smooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
    (contDiff_snd.comp contDiff_snd))
  periodic_A _ _ _ _ _ := rfl
  periodic_g t v x i := by
    dsimp only
    rw [C.periodic t x i]
  symm j t x v y z := by
    by_cases h : j = 0
    · simp only [h, ite_true]
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [diagL_apply, RCLike.inner_apply, conj_trivial]
      ring
    · simp [h]

/-- Derivatives of functions that are periodic in space are periodic in space. -/
theorem unitPeriodic_fderiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : ℝ × E 2 → X}
    {J : Set ℝ} (hJ : IsOpen J) (hper : ∀ t ∈ J, UnitPeriodic fun x => g (t, x)) {t : ℝ} (ht : t ∈ J)
    (v : ℝ × E 2) : UnitPeriodic fun x => fderiv ℝ g (t, x) v := by
  intro x k
  have h1 : (fun q : ℝ × E 2 => g (q + (0, EuclideanSpace.single k 1))) =ᶠ[𝓝 (t, x)] g := by
    filter_upwards [(hJ.prod isOpen_univ).mem_nhds
      (show (t, x) ∈ J ×ˢ (univ : Set (E 2)) from ⟨ht, mem_univ _⟩)] with q hq
    have h : q + (0, EuclideanSpace.single k 1) = (q.1, q.2 + EuclideanSpace.single k 1) :=
      Prod.ext (add_zero _) rfl
    rw [h]
    exact hper q.1 hq.1 q.2 k
  have h2 := h1.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at h2
  dsimp only
  rw [← h2]
  simp

section Solution

variable {p : F × E 2 → E 2} {hp : ContDiff ℝ ∞ p} {C : Coef F} {J : Set ℝ} {u : ℝ → E 2 → E 2}

/-- The component `uᵢ` as a function of time and space. -/
def cmp (u : ℝ → E 2 → E 2) (i : Fin 2) (q : ℝ × E 2) : ℝ := u q.1 q.2 i

/-- Space derivatives of the components. -/
noncomputable def dcmp (u : ℝ → E 2 → E 2) (j i : Fin 2) (q : ℝ × E 2) : ℝ :=
  fderiv ℝ (cmp u i) q (0, e j)

variable (hJ : IsOpen J) (hu : ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => u q.1 q.2) (J ×ˢ univ))
include hJ hu

theorem contDiffAt_uncurry {q : ℝ × E 2} (hq : q.1 ∈ J) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E 2 => u q.1 q.2) q :=
  hu.contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hq, mem_univ _⟩)

theorem contDiffAt_cmp {q : ℝ × E 2} (hq : q.1 ∈ J) (i : Fin 2) : ContDiffAt ℝ ∞ (cmp u i) q :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp q (contDiffAt_uncurry hJ hu hq)

theorem contDiffAt_dcmp {q : ℝ × E 2} (hq : q.1 ∈ J) (j i : Fin 2) : ContDiffAt ℝ ∞ (dcmp u j i) q :=
  ((contDiffAt_cmp hJ hu hq i).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem fderiv_cmp {q : ℝ × E 2} (hq : q.1 ∈ J) (i : Fin 2) (v : ℝ × E 2) :
    fderiv ℝ (cmp u i) q v = fderiv ℝ (fun q : ℝ × E 2 => u q.1 q.2) q v i := by
  have h := (contDiffAt_uncurry hJ hu hq).differentiableAt (by simp)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q h.hasFDerivAt
  have h2 : fderiv ℝ (cmp u i) q = _ := h1.fderiv
  rw [h2]
  rfl

/-- The space derivative of `u t` in terms of the joint derivative. -/
theorem fderiv_slice {t : ℝ} (ht : t ∈ J) (x v : E 2) :
    fderiv ℝ (u t) x v = fderiv ℝ (fun q : ℝ × E 2 => u q.1 q.2) (t, x) (0, v) := by
  have h := (contDiffAt_uncurry hJ hu (q := (t, x)) ht).differentiableAt (by simp)
  have h1 := h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  have h2 : fderiv ℝ (u t) x = _ := h1.fderiv
  rw [h2]
  simp

theorem fderiv_slice_apply {t : ℝ} (ht : t ∈ J) (x : E 2) (j i : Fin 2) :
    fderiv ℝ (u t) x (e j) i = dcmp u j i (t, x) := by
  rw [fderiv_slice hJ hu ht, dcmp, fderiv_cmp hJ hu ht]

theorem deriv_slice {t : ℝ} (ht : t ∈ J) (x : E 2) :
    deriv (fun s => u s x) t = fderiv ℝ (fun q : ℝ × E 2 => u q.1 q.2) (t, x) (1, 0) := by
  have h := (contDiffAt_uncurry hJ hu (q := (t, x)) ht).differentiableAt (by simp)
  have h1 : HasDerivAt (fun t : ℝ => (t, x)) ((1 : ℝ), (0 : E 2)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (h.hasFDerivAt.comp_hasDerivAt t h1).deriv

omit hJ hu in
theorem unitPeriodic_dcmp {t : ℝ} (hJ : IsOpen J) (hper : ∀ t ∈ J, UnitPeriodic (u t)) (ht : t ∈ J)
    (j i : Fin 2) : UnitPeriodic fun x => dcmp u j i (t, x) :=
  unitPeriodic_fderiv hJ (g := cmp u i) (fun t ht x k => by simp only [cmp]; rw [hper t ht x k]) ht _

omit hJ hu in
theorem unitPeriodic_cmp {t : ℝ} (hper : ∀ t ∈ J, UnitPeriodic (u t)) (ht : t ∈ J)
    (i : Fin 2) : UnitPeriodic fun x => cmp u i (t, x) := by
  intro x k
  simp only [cmp]
  rw [hper t ht x k]

end Solution

section Equation

variable {p : F × E 2 → E 2} {hp : ContDiff ℝ ∞ p} {C : Coef F} {J : Set ℝ} {u : ℝ → E 2 → E 2}
variable (hJ : IsOpen J) (hu : (sys p hp C).IsSolution J u)
include hJ hu

/-- The equation for the components. -/
theorem time_cmp {q : ℝ × E 2} (hq : q.1 ∈ J) (i : Fin 2) :
    fderiv ℝ (cmp u i) q (1, 0) = cmp u (sw i) q * dcmp u 0 i q + p (C.c q.1 q.2, u q.1 q.2) i := by
  obtain ⟨t, x⟩ := q
  have h1 := hu.equation t hq x
  rw [deriv_slice hJ hu.smooth hq] at h1
  rw [fderiv_cmp hJ hu.smooth hq, h1, Fin.sum_univ_two]
  have h2 : (sys p hp C).A 0 t x (u t x) = diagL (u t x) := rfl
  have h3 : (sys p hp C).A 1 t x (u t x) = 0 := rfl
  rw [h2, h3, ← fderiv_slice_apply hJ hu.smooth hq]
  simp only [zero_apply, add_zero, PiLp.add_apply, diagL_apply]
  rfl

/-- The differentiated equation. -/
theorem time_dcmp {q : ℝ × E 2} (hq : q.1 ∈ J) (j i : Fin 2) :
    fderiv ℝ (dcmp u j i) q (1, 0) = cmp u (sw i) q * fderiv ℝ (dcmp u j i) q (0, e 0) +
      dcmp u j (sw i) q * dcmp u 0 i q +
      fderiv ℝ p (C.c q.1 q.2, u q.1 q.2) (fderiv ℝ (fun q : ℝ × E 2 => C.c q.1 q.2) q (0, e j),
        fderiv ℝ (fun q : ℝ × E 2 => u q.1 q.2) q (0, e j)) i := by
  have ha := contDiffAt_cmp hJ hu.smooth hq i
  have hda : DifferentiableAt ℝ (fderiv ℝ (cmp u i)) q :=
    (ha.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hsymm : IsSymmSndFDerivAt ℝ (cmp u i) q := ha.isSymmSndFDerivAt (by simp)
  have happ (v w : ℝ × E 2) : fderiv ℝ (fun q => fderiv ℝ (cmp u i) q v) q w =
      fderiv ℝ (fderiv ℝ (cmp u i)) q w v := by
    rw [fderiv_clm_apply hda (differentiableAt_const _)]
    simp
  have hswap (v w : ℝ × E 2) : fderiv ℝ (fun q => fderiv ℝ (cmp u i) q v) q w =
      fderiv ℝ (fun q => fderiv ℝ (cmp u i) q w) q v := by
    rw [happ, happ]
    exact hsymm w v
  have heq : (fun q => fderiv ℝ (cmp u i) q (1, 0)) =ᶠ[𝓝 q]
      fun q => cmp u (sw i) q * dcmp u 0 i q + p (C.c q.1 q.2, u q.1 q.2) i := by
    filter_upwards [(hJ.prod isOpen_univ).mem_nhds (show q ∈ J ×ˢ (univ : Set (E 2)) from ⟨hq, mem_univ _⟩)]
      with q' hq'
    exact time_cmp hJ hu hq'.1 i
  have h1 : fderiv ℝ (dcmp u j i) q (1, 0) = fderiv ℝ (fun q => fderiv ℝ (cmp u i) q (1, 0)) q (0, e j) :=
    hswap (0, e j) (1, 0)
  have h2 : fderiv ℝ (dcmp u j i) q (0, e 0) = fderiv ℝ (dcmp u 0 i) q (0, e j) :=
    hswap (0, e j) (0, e 0)
  have hd1 := ((contDiffAt_cmp hJ hu.smooth hq (sw i)).differentiableAt (by simp)).hasFDerivAt
  have hd2 := ((contDiffAt_dcmp hJ hu.smooth hq 0 i).differentiableAt (by simp)).hasFDerivAt
  have hd3 := ((contDiffAt_uncurry hJ hu.smooth hq).differentiableAt (by simp)).hasFDerivAt
  have hd4 := ((C.smooth.differentiable (by simp)) q).hasFDerivAt
  have hd5 : HasFDerivAt p _ (C.c q.1 q.2, u q.1 q.2) := ((hp.differentiable (by simp)) _).hasFDerivAt
  have hd6 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q (hd5.comp q (hd4.prodMk hd3))
  have hd7 := (hd1.mul hd2).add hd6
  rw [h1, heq.fderiv_eq, h2]
  have h3 : fderiv ℝ (fun q => cmp u (sw i) q * dcmp u 0 i q + p (C.c q.1 q.2, u q.1 q.2) i) q = _ :=
    hd7.fderiv
  rw [h3]
  have h4 : fderiv ℝ (cmp u (sw i)) q (0, e j) = dcmp u j (sw i) q := rfl
  have h5 (v : E 2) : EuclideanSpace.proj (𝕜 := ℝ) i v = v i := rfl
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, h4, h5]
  ring

end Equation

end SurfaceEmbedding.CodazziSystem
