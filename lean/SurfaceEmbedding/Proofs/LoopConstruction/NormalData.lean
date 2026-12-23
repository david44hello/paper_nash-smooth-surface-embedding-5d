-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Loops
public import SurfaceEmbedding.Proofs.GaussFormula
public import SurfaceEmbedding.Proofs.LoopConstruction.Plane

@[expose] public section

/-!
# The normal data of a velocity loop

Let `X` be the leading `x`-derivative, `Y = G_y` and `C = G_yy`. The products of `X` with `X`, `Y` and `C` do
not depend on the loop. So the length of the projection of `C` to `span(X, Y)ᗮ` is a function of the
position, and the product of `X_y` with this projection is a function of the position and the value of
`X`. No derivative of the loop enters.
-/

namespace SurfaceEmbedding.LoopConstruction

open Set Topology Filter Manifold
open scoped ContDiff Manifold

section Local

/-- The product of the leading derivative with itself. -/
noncomputable def g00 (G : E 2 → E 4) (α : E 2 → ℝ) (x : E 2) : ℝ :=
  inner ℝ (pdv 0 G x) (pdv 0 G x) + α x ^ 2

noncomputable def g01 (G : E 2 → E 4) (x : E 2) : ℝ := inner ℝ (pdv 0 G x) (pdv 1 G x)

noncomputable def g11 (G : E 2 → E 4) (x : E 2) : ℝ := inner ℝ (pdv 1 G x) (pdv 1 G x)

noncomputable def l0 (G : E 2 → E 4) (x : E 2) : ℝ := inner ℝ (pdv 0 G x) (pdv 1 (pdv 1 G) x)

noncomputable def l1 (G : E 2 → E 4) (x : E 2) : ℝ := inner ℝ (pdv 1 G x) (pdv 1 (pdv 1 G) x)

/-- The determinant of the new metric. -/
noncomputable def detp (G : E 2 → E 4) (α : E 2 → ℝ) (x : E 2) : ℝ :=
  g00 G α x * g11 G x - g01 G x * g01 G x

/-- The coefficients of the tangential part of `G_yy`. -/
noncomputable def cX (G : E 2 → E 4) (α : E 2 → ℝ) (x : E 2) : ℝ :=
  (g11 G x * l0 G x - g01 G x * l1 G x) * (detp G α x)⁻¹

noncomputable def cY (G : E 2 → E 4) (α : E 2 → ℝ) (x : E 2) : ℝ :=
  (g00 G α x * l1 G x - g01 G x * l0 G x) * (detp G α x)⁻¹

/-- The squared length of the normal part of `G_yy`. -/
noncomputable def sqS (G : E 2 → E 4) (α : E 2 → ℝ) (x : E 2) : ℝ :=
  inner ℝ (pdv 1 (pdv 1 G) x) (pdv 1 (pdv 1 G) x) - cX G α x * l0 G x - cY G α x * l1 G x

/-- The part of the mixed product that does not depend on the loop. -/
noncomputable def mixd (G : E 2 → E 4) (α : E 2 → ℝ) (x : E 2) : ℝ :=
  pd 1 (l0 G) x - cX G α x * (pd 1 (g00 G α) x / 2) - cY G α x * (pd 1 (g01 G) x - l0 G x)

/-- The products of a leading derivative with the slow data. -/
structure IsLead (G : E 2 → E 4) (α : E 2 → ℝ) (x : E 2) (X : E 4) : Prop where
  self : inner ℝ X X = g00 G α x
  snd : inner ℝ X (pdv 1 G x) = g01 G x
  third : inner ℝ X (pdv 1 (pdv 1 G) x) = l0 G x

variable {G : E 2 → E 4} {α : E 2 → ℝ} {x : E 2} {X : E 4}

theorem IsLead.gram2_eq (h : IsLead G α x X) : gram2 X (pdv 1 G x) = detp G α x := by
  rw [gram2, h.self, h.snd]
  rfl

theorem IsLead.perp2_eq (h : IsLead G α x X) :
    perp2 X (pdv 1 G x) (pdv 1 (pdv 1 G) x) =
      pdv 1 (pdv 1 G) x - cX G α x • X - cY G α x • pdv 1 G x := by
  rw [perp2, h.gram2_eq, h.self, h.snd, h.third]
  rfl

theorem IsLead.perp2_self (h : IsLead G α x X) (hd : detp G α x ≠ 0) :
    inner ℝ (perp2 X (pdv 1 G x) (pdv 1 (pdv 1 G) x)) (perp2 X (pdv 1 G x) (pdv 1 (pdv 1 G) x)) =
      sqS G α x := by
  have h1 : detp G α x * (detp G α x)⁻¹ = 1 := mul_inv_cancel₀ hd
  have e1 : g00 G α x * cX G α x + g01 G x * cY G α x = l0 G x := by
    simp only [cX, cY]
    have h2 : detp G α x = g00 G α x * g11 G x - g01 G x * g01 G x := rfl
    linear_combination l0 G x * h1 - l0 G x * (detp G α x)⁻¹ * h2
  have e2 : g01 G x * cX G α x + g11 G x * cY G α x = l1 G x := by
    simp only [cX, cY]
    have h2 : detp G α x = g00 G α x * g11 G x - g01 G x * g01 G x := rfl
    linear_combination l1 G x * h1 - l1 G x * (detp G α x)⁻¹ * h2
  have h2 := h.self
  have h3 := h.snd
  have h4 := h.third
  have h5 : inner ℝ (pdv 1 G x) (pdv 1 G x) = g11 G x := rfl
  have h6 : inner ℝ (pdv 1 G x) (pdv 1 (pdv 1 G) x) = l1 G x := rfl
  rw [h.perp2_eq, sqS]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm X (pdv 1 G x), real_inner_comm X (pdv 1 (pdv 1 G) x),
    real_inner_comm (pdv 1 G x) (pdv 1 (pdv 1 G) x), h2, h3, h4, h5, h6]
  linear_combination cX G α x * e1 + cY G α x * e2

/-- The product of `X_y` with the normal part of `G_yy`. -/
theorem inner_pdv_lead (hG : ContDiffAt ℝ ∞ G x) {X : E 2 → E 4} (hX : DifferentiableAt ℝ X x)
    (h : ∀ᶠ y in 𝓝 x, IsLead G α y (X y)) :
    inner ℝ (pdv 1 X x) (perp2 (X x) (pdv 1 G x) (pdv 1 (pdv 1 G) x)) =
      mixd G α x - inner ℝ (X x) (pdv 1 (pdv 1 (pdv 1 G)) x) := by
  have h0 := h.self_of_nhds
  have h1 := differentiableAt_pdv hG 1
  have h2 := differentiableAt_pdv (contDiffAt_pdv hG 1) 1
  have e1 : pd 1 (g00 G α) x = 2 * inner ℝ (pdv 1 X x) (X x) := by
    rw [← pd_congr (h.mono fun y hy => hy.self) 1, pd_inner hX hX, real_inner_comm (X x)]
    ring
  have e2 : pd 1 (g01 G) x = l0 G x + inner ℝ (pdv 1 X x) (pdv 1 G x) := by
    rw [← pd_congr (h.mono fun y hy => hy.snd) 1, pd_inner hX h1, h0.third]
  have e3 : pd 1 (l0 G) x = inner ℝ (X x) (pdv 1 (pdv 1 (pdv 1 G)) x) +
      inner ℝ (pdv 1 X x) (pdv 1 (pdv 1 G) x) := by
    rw [← pd_congr (h.mono fun y hy => hy.third) 1, pd_inner hX h2]
  rw [h0.perp2_eq, mixd, e1, e2, e3]
  simp only [inner_sub_right, real_inner_smul_right]
  ring

section Smooth

variable (hG : ContDiffAt ℝ ∞ G x) (hα : ContDiffAt ℝ ∞ α x)
include hG

theorem contDiffAt_g01 : ContDiffAt ℝ ∞ (g01 G) x :=
  (contDiffAt_pdv hG 0).inner ℝ (contDiffAt_pdv hG 1)

theorem contDiffAt_g11 : ContDiffAt ℝ ∞ (g11 G) x :=
  (contDiffAt_pdv hG 1).inner ℝ (contDiffAt_pdv hG 1)

theorem contDiffAt_l0 : ContDiffAt ℝ ∞ (l0 G) x :=
  (contDiffAt_pdv hG 0).inner ℝ (contDiffAt_pdv (contDiffAt_pdv hG 1) 1)

theorem contDiffAt_l1 : ContDiffAt ℝ ∞ (l1 G) x :=
  (contDiffAt_pdv hG 1).inner ℝ (contDiffAt_pdv (contDiffAt_pdv hG 1) 1)

include hα

theorem contDiffAt_g00 : ContDiffAt ℝ ∞ (g00 G α) x :=
  ((contDiffAt_pdv hG 0).inner ℝ (contDiffAt_pdv hG 0)).add (hα.pow 2)

theorem contDiffAt_detp : ContDiffAt ℝ ∞ (detp G α) x :=
  ((contDiffAt_g00 hG hα).mul (contDiffAt_g11 hG)).sub ((contDiffAt_g01 hG).mul (contDiffAt_g01 hG))

theorem contDiffAt_cX (hd : detp G α x ≠ 0) : ContDiffAt ℝ ∞ (cX G α) x :=
  (((contDiffAt_g11 hG).mul (contDiffAt_l0 hG)).sub ((contDiffAt_g01 hG).mul (contDiffAt_l1 hG))).mul
    ((contDiffAt_detp hG hα).inv hd)

theorem contDiffAt_cY (hd : detp G α x ≠ 0) : ContDiffAt ℝ ∞ (cY G α) x :=
  (((contDiffAt_g00 hG hα).mul (contDiffAt_l1 hG)).sub
    ((contDiffAt_g01 hG).mul (contDiffAt_l0 hG))).mul ((contDiffAt_detp hG hα).inv hd)

theorem contDiffAt_sqS (hd : detp G α x ≠ 0) : ContDiffAt ℝ ∞ (sqS G α) x :=
  (((contDiffAt_pdv (contDiffAt_pdv hG 1) 1).inner ℝ (contDiffAt_pdv (contDiffAt_pdv hG 1) 1)).sub
    ((contDiffAt_cX hG hα hd).mul (contDiffAt_l0 hG))).sub
      ((contDiffAt_cY hG hα hd).mul (contDiffAt_l1 hG))

omit hG hα in
theorem contDiffAt_pd {f : E 2 → ℝ} (hf : ContDiffAt ℝ ∞ f x) (i : Fin 2) :
    ContDiffAt ℝ ∞ (pd i f) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem contDiffAt_mixd (hd : detp G α x ≠ 0) : ContDiffAt ℝ ∞ (mixd G α) x :=
  ((contDiffAt_pd (contDiffAt_l0 hG) 1).sub ((contDiffAt_cX hG hα hd).mul
    ((contDiffAt_pd (contDiffAt_g00 hG hα) 1).div_const 2))).sub
      ((contDiffAt_cY hG hα hd).mul ((contDiffAt_pd (contDiffAt_g01 hG) 1).sub (contDiffAt_l0 hG)))

end Smooth

theorem detp_pos (h : 0 < gram2 (pdv 0 G x) (pdv 1 G x)) : 0 < detp G α x := by
  have h1 : 0 ≤ inner ℝ (pdv 1 G x) (pdv 1 G x) := real_inner_self_nonneg
  have h2 : detp G α x = gram2 (pdv 0 G x) (pdv 1 G x) +
      α x ^ 2 * inner ℝ (pdv 1 G x) (pdv 1 G x) := by
    simp only [detp, g00, g01, g11, gram2]
    ring
  rw [h2]
  have h3 : 0 ≤ α x ^ 2 * inner ℝ (pdv 1 G x) (pdv 1 G x) := mul_nonneg (sq_nonneg _) h1
  linarith

/-- The derivative `G_x` itself is a leading derivative where the amplitude is zero. -/
theorem isLead_pdv (hα : α x = 0) : IsLead G α x (pdv 0 G x) :=
  ⟨by simp [g00, hα], rfl, rfl⟩

/-- The derivative `G_x` with its part `v` in the plane replaced by `V`. -/
theorem isLead_of_plane {v V : E 4} (hvY : inner ℝ (pdv 1 G x) v = 0)
    (hvC : inner ℝ (pdv 1 (pdv 1 G) x) v = 0) (hVY : inner ℝ (pdv 1 G x) V = 0)
    (hVC : inner ℝ (pdv 1 (pdv 1 G) x) V = 0) (hv : inner ℝ (pdv 0 G x - v) v = 0)
    (hV : inner ℝ (pdv 0 G x - v) V = 0) (hn : inner ℝ V V = inner ℝ v v + α x ^ 2) :
    IsLead G α x (pdv 0 G x - v + V) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [g00, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_comm (pdv 0 G x) v, real_inner_comm (pdv 0 G x) V, real_inner_comm v V] at *
    linarith
  · simp only [g01, inner_add_left, inner_sub_left, real_inner_comm (pdv 1 G x) v,
      real_inner_comm (pdv 1 G x) V] at *
    linarith
  · simp only [l0, inner_add_left, inner_sub_left, real_inner_comm (pdv 1 (pdv 1 G) x) v,
      real_inner_comm (pdv 1 (pdv 1 G) x) V] at *
    linarith

/-- The normal part of `G_yy` does not vanish. -/
theorem sqS_pos {v V : E 4} (hd : detp G α x ≠ 0) (hX : IsLead G α x (pdv 0 G x - v + V))
    (hVY : inner ℝ (pdv 1 G x) V = 0) (hVC : inner ℝ (pdv 1 (pdv 1 G) x) V = 0)
    (hV : inner ℝ (pdv 0 G x - v) V = 0) (hV0 : V ≠ 0)
    (hg : gram2 (pdv 1 G x) (pdv 1 (pdv 1 G) x) ≠ 0) : 0 < sqS G α x := by
  rw [← hX.perp2_self hd]
  refine real_inner_self_pos.2 fun h0 => ?_
  rw [hX.perp2_eq] at h0
  have h1 := congrArg (fun w => inner ℝ w V) h0
  simp only [inner_sub_left, real_inner_smul_left, inner_add_left, inner_zero_left, hVY, hVC] at h1
  rw [inner_sub_left] at hV
  have h2 : cX G α x * inner ℝ V V = 0 := by linear_combination (-1) * h1 - cX G α x * hV
  have h3 : cX G α x = 0 := (mul_eq_zero.1 h2).resolve_right (real_inner_self_pos.2 hV0).ne'
  rw [h3, zero_smul, sub_zero, sub_eq_zero] at h0
  refine hg ?_
  rw [gram2, h0]
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

end Local

section Loop

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The amplitude read in the coordinates of a disk. -/
noncomputable def amp (d : CoordDisk M) (a : M → ℝ) (x : E 2) : ℝ := a (d.coord.symm x)

/-- The jet of a map with its position. -/
noncomputable def posJet (G : E 2 → E 4) (x : E 2) : PosJet := (x, jet G x)

variable {F : M → E 4} {d : CoordDisk M} {a : M → ℝ} (L : VelocityLoop F d a) {x : E 2}

/-- The orthogonality relations of a loop. -/
theorem loop_relations (hx : posJet (d.read F) x ∈ L.N) (θ : ℝ) :
    let G := d.read F
    let v := loopMean (posJet G x)
    let V := L.along x θ
    inner ℝ (pdv 1 G x) v = 0 ∧ inner ℝ (pdv 1 (pdv 1 G) x) v = 0 ∧ inner ℝ (pdv 1 G x) V = 0 ∧
      inner ℝ (pdv 1 (pdv 1 G) x) V = 0 ∧ inner ℝ (pdv 0 G x - v) v = 0 ∧
      inner ℝ (pdv 0 G x - v) V = 0 ∧ inner ℝ V V = inner ℝ v v + amp d a x ^ 2 ∧
      gram2 (pdv 1 G x) (pdv 1 (pdv 1 G) x) ≠ 0 ∧ V ≠ 0 := by
  intro G v V
  have hv : v ∈ loopPlane (posJet G x) := Submodule.starProjection_apply_mem _ _
  have hV : V ∈ loopPlane (posJet G x) := L.mem_plane _ hx θ
  have h1 := mem_span_pair_orthogonal.1 hv
  have h2 := mem_span_pair_orthogonal.1 hV
  have h3 : ∀ w ∈ loopPlane (posJet G x), inner ℝ (pdv 0 G x - v) w = 0 := fun w hw =>
    Submodule.inner_left_of_mem_orthogonal hw (Submodule.sub_starProjection_mem_orthogonal _)
  have h4 : ‖V‖ ^ 2 = ‖v‖ ^ 2 + amp d a x ^ 2 := L.norm_sq _ hx θ
  have h5 : 0 < ‖v‖ ^ 2 + amp d a x ^ 2 := L.radius_pos _ hx
  refine ⟨h1.1, h1.2, h2.1, h2.2, h3 v hv, h3 V hV, ?_, (gram2_pos (L.independent _ hx)).ne', ?_⟩
  · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h4]
  · intro h0
    rw [← h4, h0] at h5
    simp at h5

theorem isLead_lead (hx : posJet (d.read F) x ∈ L.N) (θ : ℝ) :
    IsLead (d.read F) (amp d a) x (L.lead x θ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -⟩ := loop_relations L hx θ
  exact isLead_of_plane h1 h2 h3 h4 h5 h6 h7

theorem sqS_pos_of_loop (hx : posJet (d.read F) x ∈ L.N) (hd : detp (d.read F) (amp d a) x ≠ 0) :
    0 < sqS (d.read F) (amp d a) x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := loop_relations L hx 0
  exact sqS_pos hd (isLead_lead L hx 0) h3 h4 h6 h9 h8

theorem pureVec_eq (hx : posJet (d.read F) x ∈ L.N) (hd : detp (d.read F) (amp d a) x ≠ 0) (θ : ℝ) :
    L.pureVec x θ = perp2 (L.lead x θ) (pdv 1 (d.read F) x) (pdv 1 (pdv 1 (d.read F)) x) :=
  starProjection_eq_perp2 (by rw [(isLead_lead L hx θ).gram2_eq]; exact hd) _

/-- The length `S₀` is a function of the position. -/
theorem norm_pureVec (hx : posJet (d.read F) x ∈ L.N) (hd : detp (d.read F) (amp d a) x ≠ 0) (θ : ℝ) :
    ‖L.pureVec x θ‖ = √(sqS (d.read F) (amp d a) x) := by
  rw [pureVec_eq L hx hd, norm_eq_sqrt_real_inner, (isLead_lead L hx θ).perp2_self hd]

theorem contDiffAt_posJet {G : E 2 → E 4} (hG : ContDiffAt ℝ ∞ G x) : ContDiffAt ℝ ∞ (posJet G) x := by
  refine contDiffAt_id.prodMk (contDiffAt_pi.2 fun i => ?_)
  have h1 := contDiffAt_pdv hG
  have h2 := fun i j => contDiffAt_pdv (h1 j) i
  fin_cases i
  · exact h1 0
  · exact h1 1
  · exact h2 0 0
  · exact h2 0 1
  · exact h2 1 1

theorem contDiffAt_perp2_jet {j : PosJet} (hj : gram2 (j.2 1) (j.2 4) ≠ 0) {w : PosJet → E 4}
    (hw : ContDiffAt ℝ ∞ w j) : ContDiffAt ℝ ∞ (fun j : PosJet => perp2 (j.2 1) (j.2 4) (w j)) j :=
  contDiffAt_perp2 (by fun_prop) (by fun_prop) hw hj

theorem loopMean_eq {j : PosJet} (hj : gram2 (j.2 1) (j.2 4) ≠ 0) :
    loopMean j = perp2 (j.2 1) (j.2 4) (j.2 0) := starProjection_eq_perp2 hj _

theorem contDiffAt_loopMean {j : PosJet} (hj : gram2 (j.2 1) (j.2 4) ≠ 0) :
    ContDiffAt ℝ ∞ loopMean j := by
  have h1 : ContDiffAt ℝ ∞ (fun j : PosJet => gram2 (j.2 1) (j.2 4)) j :=
    contDiffAt_gram2 (by fun_prop) (by fun_prop)
  refine (contDiffAt_perp2_jet hj (w := fun j => j.2 0) (by fun_prop)).congr_of_eventuallyEq ?_
  filter_upwards [h1.continuousAt.eventually_ne hj] with k hk using loopMean_eq hk

/-- The leading derivative at a fixed phase is smooth in the position. -/
theorem contDiffAt_lead (hG : ContDiffAt ℝ ∞ (d.read F) x) (hx : posJet (d.read F) x ∈ L.N) (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun y => L.lead y θ) x := by
  have h1 := contDiffAt_posJet hG
  have h2 : ContDiffAt ℝ ∞ (fun y => loopMean (posJet (d.read F) y)) x :=
    (contDiffAt_loopMean (gram2_pos (L.independent _ hx)).ne').comp x h1
  have h3 : ContDiffAt ℝ ∞ (fun y => L.along y θ) x :=
    ContDiffAt.comp (g := fun q : PosJet × ℝ => L.V q.1 q.2) (f := fun y => (posJet (d.read F) y, θ)) x
      (L.smooth.contDiffAt ((L.isOpen_N.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩))
      (h1.prodMk contDiffAt_const)
  exact ((contDiffAt_pdv hG 0).sub h2).add h3

/-- The number `D₀` is a function of the position and the value of the leading derivative. -/
theorem mixedPure_eq (hG : ContDiffAt ℝ ∞ (d.read F) x) (hx : posJet (d.read F) x ∈ L.N)
    (hd : detp (d.read F) (amp d a) x ≠ 0) (θ : ℝ) :
    L.mixedPure x θ = (√(sqS (d.read F) (amp d a) x))⁻¹ * (mixd (d.read F) (amp d a) x -
      inner ℝ (L.lead x θ) (pdv 1 (pdv 1 (pdv 1 (d.read F))) x)) := by
  have h1 : ∀ᶠ y in 𝓝 x, IsLead (d.read F) (amp d a) y (L.lead y θ) := by
    filter_upwards [(contDiffAt_posJet hG).continuousAt.eventually (L.isOpen_N.mem_nhds hx)] with y hy
    exact isLead_lead L hy θ
  have h2 := inner_pdv_lead hG ((contDiffAt_lead L hG hx θ).differentiableAt (by simp)) h1
  rw [VelocityLoop.mixedPure, real_inner_smul_right, norm_pureVec L hx hd, pureVec_eq L hx hd, ← h2]
  rfl

end Loop

end SurfaceEmbedding.LoopConstruction
