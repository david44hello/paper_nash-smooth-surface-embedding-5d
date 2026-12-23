-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Core
public import SurfaceEmbedding.Proofs.CrossingControl.Frames

@[expose] public section

/-!
# The tests for the second form near a centre

At a point where the derivative is injective, the second form of a map on the plane is a continuous function
of the first and second derivative. All tests are homogeneous in the three vectors, so it is enough to look at
unit vectors. At the centre they hold for vectors in the angular direction. The unit vectors form a compact
set, so the tests hold for all derivatives close to those at the centre and for all small angles.
-/

namespace SurfaceEmbedding.AngularTests

open Set Topology Filter Manifold Asymptotics CrossingControl Paper
open scoped ContDiff Manifold

/-- The first and the second derivative of a map from the plane to `ℝ⁴` at a point. -/
abbrev Jet2 := (E 2 →L[ℝ] E 4) × (E 2 →L[ℝ] E 2 →L[ℝ] E 4)

/-- The derivatives of a map at a point. -/
noncomputable def jetAt (f : E 2 → E 4) (x : E 2) : Jet2 := (fderiv ℝ f x, fderiv ℝ (fderiv ℝ f) x)

/-- The Gram determinant of the derivative. -/
noncomputable def gd (z : Jet2) : ℝ := gramDet (z.1 (e 0)) (z.1 (e 1))

/-- The normal part of the second derivative. -/
noncomputable def nform (z : Jet2) (v w : E 2) : E 4 := nproj (z.1 (e 0)) (z.1 (e 1)) (z.2 v w)

section Pointwise

theorem injective_of_gd {A : E 2 →L[ℝ] E 4} (h : gramDet (A (e 0)) (A (e 1)) ≠ 0) :
    Function.Injective A := by
  refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
  have h1 : v 0 • A (e 0) + v 1 • A (e 1) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, ← eq_e_add_e, hv]
  have h2 := congrArg (fun w => inner ℝ (A (e 0)) w) h1
  have h3 := congrArg (fun w => inner ℝ (A (e 1)) w) h1
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
    real_inner_comm (A (e 0)) (A (e 1))] at h2 h3
  have h4 : v 0 * gramDet (A (e 0)) (A (e 1)) = 0 := by
    rw [gramDet]
    linear_combination inner ℝ (A (e 1)) (A (e 1)) * h2 - inner ℝ (A (e 0)) (A (e 1)) * h3
  have h5 : v 1 * gramDet (A (e 0)) (A (e 1)) = 0 := by
    rw [gramDet]
    linear_combination inner ℝ (A (e 0)) (A (e 0)) * h3 - inner ℝ (A (e 0)) (A (e 1)) * h2
  ext i
  fin_cases i
  · exact (mul_eq_zero.1 h4).resolve_right h
  · exact (mul_eq_zero.1 h5).resolve_right h

/-- The normal space of a map on the plane. -/
theorem normalSpace_plane (f : E 2 → E 4) (x : E 2) :
    normalSpace f x = (Submodule.span ℝ {pdv 0 f x, pdv 1 f x})ᗮ := by
  have h : ∀ v : E 2, dmap f x v = fderiv ℝ f x v := fun v => by
    rw [dmap, mfderiv_eq_fderiv]
    rfl
  rw [← range_fderiv_eq_span, normalSpace]
  congr 1
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, (h v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, h v⟩

/-- The second form of a map on the plane, where the derivative is injective. -/
theorem secondForm_plane {f : E 2 → E 4} {x : E 2} (h : gd (jetAt f x) ≠ 0) (v w : E 2) :
    secondForm f x v w = nform (jetAt f x) v w := by
  have h1 : secondForm f x v w =
      (normalSpace f x).starProjection (fderiv ℝ (fderiv ℝ f) x v w) := rfl
  rw [h1]
  simp only [normalSpace_plane]
  exact starProjection_eq_nproj h _

theorem nform_smul (z : Jet2) (a b : ℝ) (v w : E 2) :
    nform z (a • v) (b • w) = (a * b) • nform z v w := by
  simp only [nform, map_smul, smul_apply, smul_smul, nproj_smul, mul_comm b a]

theorem crossVal_smul {A A' Z : E 4} (hA : A ≠ 0) {a b : ℝ} (ha : a ≠ 0) :
    crossVal ((a * a) • A) ((b * b) • A') ((a * b) • Z) = (a * b) ^ 2 * crossVal A A' Z := by
  have hn : ‖A‖ ≠ 0 := norm_ne_zero_iff.2 hA
  rw [crossVal_eq hA, crossVal_eq (smul_ne_zero (mul_ne_zero ha ha) hA)]
  simp only [real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

theorem rot_smul (t : ℝ) (x : E 2) : rot (t • x) = t • rot x := by
  ext i
  fin_cases i <;> simp [rot]

theorem inner_rot_self (x : E 2) : inner ℝ (rot x) x = 0 := by
  simp [rot, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem norm_sq_two (x : E 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

theorem rot_ne_zero {x : E 2} (hx : x ≠ 0) : rot x ≠ 0 := fun h0 => hx <| by
  have h1 := congrArg (fun v : E 2 => v 0) h0
  have h2 := congrArg (fun v : E 2 => v 1) h0
  simp only [rot, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply,
    neg_eq_zero] at h1 h2
  ext i
  fin_cases i
  · exact h2
  · exact h1

/-- A unit vector orthogonal to a unit vector `x` is `± rot x`. -/
theorem eq_smul_rot {x v : E 2} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (h : inner ℝ v x = 0) :
    ∃ c : ℝ, c * c = 1 ∧ v = c • rot x := by
  have h1 := norm_sq_two x
  have h2 := norm_sq_two v
  rw [hx] at h1
  rw [hv] at h2
  have h3 : v 0 * x 0 + v 1 * x 1 = 0 := by
    rw [← h]
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have h4 : v 0 = (v 1 * x 0 - v 0 * x 1) * -x 1 := by
    linear_combination v 0 * h1 + x 0 * h3
  have h5 : v 1 = (v 1 * x 0 - v 0 * x 1) * x 0 := by
    linear_combination v 1 * h1 + x 1 * h3
  refine ⟨v 1 * x 0 - v 0 * x 1, ?_, ?_⟩
  · linear_combination -h2 - v 1 * h5 - v 0 * h4
  · ext i
    fin_cases i
    · simpa [rot] using h4
    · simpa [rot] using h5

end Pointwise

section Centre

/-- The derivatives at the centre of a map with the prescribed quadratic form. -/
structure IsCentre (κ s : ℝ) (z : Jet2) : Prop where
  first : ∀ v : E 2, z.1 v = WithLp.toLp 2 ![v 0, v 1, 0, 0]
  second : ∀ v : E 2, z.2 v v =
    WithLp.toLp 2 ![0, 0, κ * (v 0 ^ 2 - v 1 ^ 2), 2 * κ * s * (v 0 * v 1)]

theorem isCentre_jetAt {κ s : ℝ} {I : E 2 → E 4} (h : CenterJet κ s I) : IsCentre κ s (jetAt I 0) :=
  ⟨h.deriv, h.second⟩

variable {κ s : ℝ} {z : Jet2}

theorem IsCentre.gd_ne_zero (h : IsCentre κ s z) : gd z ≠ 0 := by
  simp [gd, gramDet, h.first, e, PiLp.inner_apply, Fin.sum_univ_four]

theorem IsCentre.nform_self (h : IsCentre κ s z) (v : E 2) : nform z v v =
    WithLp.toLp 2 ![0, 0, κ * (v 0 ^ 2 - v 1 ^ 2), 2 * κ * s * (v 0 * v 1)] := by
  rw [nform, h.second]
  refine nproj_eq_self ?_ ?_ <;>
    simp [h.first, PiLp.inner_apply, Fin.sum_univ_four]

theorem IsCentre.nform_rot (h : IsCentre κ s z) (x : E 2) : nform z (rot x) (rot x) =
    WithLp.toLp 2 ![0, 0, κ * (x 1 ^ 2 - x 0 ^ 2), -(2 * κ * s * (x 0 * x 1))] := by
  rw [h.nform_self]
  congr 1
  ext i
  fin_cases i <;> simp [rot]
  exact Or.inl (mul_comm _ _)

theorem IsCentre.nform_ne_zero (h : IsCentre κ s z) (hκ : 0 < κ) (hs : s = 1 ∨ s = -1) {v : E 2}
    (hv : v ≠ 0) : nform z v v ≠ 0 := by
  intro h0
  rw [h.nform_self] at h0
  have h1 := congrArg (fun w : E 4 => w 2) h0
  have h2 := congrArg (fun w : E 4 => w 3) h0
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  simp [hκ.ne', hs0] at h1 h2
  refine hv ?_
  ext i
  rcases h2 with h2 | h2 <;> fin_cases i <;> simp_all

end Centre

section Near

theorem continuousAt_gd (z : Jet2) : ContinuousAt gd z := by
  have h0 : ContinuousAt (fun y : Jet2 => y.1 (e 0)) z := by fun_prop
  have h1 : ContinuousAt (fun y : Jet2 => y.1 (e 1)) z := by fun_prop
  exact tendsto_gramDet h0 h1

theorem tendsto_nform {α : Type*} {l : Filter α} {z : Jet2} (hz : gd z ≠ 0) {f : α → Jet2}
    {g k : α → E 2} {v w : E 2} (hf : Tendsto f l (𝓝 z)) (hg : Tendsto g l (𝓝 v))
    (hk : Tendsto k l (𝓝 w)) : Tendsto (fun a => nform (f a) (g a) (k a)) l (𝓝 (nform z v w)) := by
  have h0 : ∀ i, Continuous fun y : Jet2 => y.1 (e i) := fun i => by fun_prop
  have h1 : Continuous fun q : Jet2 × E 2 × E 2 => q.1.2 q.2.1 q.2.2 := by fun_prop
  exact tendsto_nproj hz (((h0 0).tendsto z).comp hf) (((h0 1).tendsto z).comp hf)
    ((h1.tendsto (z, v, w)).comp (hf.prodMk_nhds (hg.prodMk_nhds hk)))

theorem tendsto_crossVal {α : Type*} {l : Filter α} {A A' Z : E 4} (hA : A ≠ 0) {f g k : α → E 4}
    (hf : Tendsto f l (𝓝 A)) (hg : Tendsto g l (𝓝 A')) (hk : Tendsto k l (𝓝 Z)) :
    Tendsto (fun a => crossVal (f a) (g a) (k a)) l (𝓝 (crossVal A A' Z)) := by
  have h1 : Tendsto (fun a => ‖f a‖⁻¹ • f a) l (𝓝 (‖A‖⁻¹ • A)) :=
    (hf.norm.inv₀ (norm_ne_zero_iff.2 hA)).smul hf
  exact (hf.inner hg).sub ((hk.sub ((hk.inner h1).smul h1)).norm.pow 2)

theorem continuous_rot : Continuous rot := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

/-- The two tests for the vectors `v` and `w` at `x`. -/
def Tests (z : Jet2) (x v w : E 2) : Prop :=
  0 < inner ℝ (nform z v v) (nform z (rot x) (rot x)) ∧
    0 < crossVal (nform z v v) (nform z w w) (nform z v w)

/-- The tests hold for all unit vectors whose angle with the angular direction is at most `θ`. -/
def Good (θ : ℝ) (z : Jet2) : Prop :=
  gd z ≠ 0 ∧ nform z (e 0) (e 0) ≠ 0 ∧ ∀ x v w : E 2, ‖x‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 →
    |inner ℝ v x| ≤ θ → |inner ℝ w x| ≤ θ → Tests z x v w

/-- The tests at the centre, for the angular direction. -/
theorem IsCentre.tests {κ s : ℝ} {z : Jet2} (h : IsCentre κ s z) (hκ : 0 < κ) (hs : s = 1 ∨ s = -1)
    {x v w : E 2} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvx : inner ℝ v x = 0)
    (hwx : inner ℝ w x = 0) : Tests z x v w := by
  obtain ⟨a, ha, rfl⟩ := eq_smul_rot hx hv hvx
  obtain ⟨b, hb, rfl⟩ := eq_smul_rot hx hw hwx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  have hA := h.nform_ne_zero hκ hs (rot_ne_zero hx0)
  have hn : 0 < ‖nform z (rot x) (rot x)‖ := norm_pos_iff.2 hA
  simp only [Tests, nform_smul, ha, hb, one_smul]
  refine ⟨real_inner_self_pos.2 hA, ?_⟩
  have hab : (a * b) ^ 2 = 1 := by linear_combination b * b * ha + hb
  rw [crossVal_eq hA, real_inner_self_eq_norm_sq, real_inner_smul_left, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, sq_abs, hab, real_inner_self_eq_norm_sq]
  field_simp
  linarith [pow_pos hn 2]

theorem eventually_lt_abs_inner {x v : E 2} (h : inner ℝ v x ≠ 0) (z : Jet2) (w : E 2) :
    (∀ᶠ q : (ℝ × Jet2) × E 2 × E 2 × E 2 in 𝓝 ((0, z), x, v, w), q.1.1 < |inner ℝ q.2.2.1 q.2.1|) ∧
      ∀ᶠ q : (ℝ × Jet2) × E 2 × E 2 × E 2 in 𝓝 ((0, z), x, w, v),
        q.1.1 < |inner ℝ q.2.2.2 q.2.1| := by
  constructor
  · refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    exact abs_pos.2 h
  · refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    exact abs_pos.2 h

/-- The tests hold near the centre, in all variables. -/
theorem IsCentre.eventually_tests {κ s : ℝ} {z : Jet2} (h : IsCentre κ s z) (hκ : 0 < κ)
    (hs : s = 1 ∨ s = -1) {x v w : E 2} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∀ᶠ q : (ℝ × Jet2) × E 2 × E 2 × E 2 in 𝓝 ((0, z), x, v, w),
      |inner ℝ q.2.2.1 q.2.1| ≤ q.1.1 → |inner ℝ q.2.2.2 q.2.1| ≤ q.1.1 →
        Tests q.1.2 q.2.1 q.2.2.1 q.2.2.2 := by
  by_cases hvx : inner ℝ v x = 0
  swap
  · filter_upwards [(eventually_lt_abs_inner hvx z w).1] with q hq h1
    exact absurd h1 hq.not_ge
  by_cases hwx : inner ℝ w x = 0
  swap
  · filter_upwards [(eventually_lt_abs_inner hwx z v).2] with q hq _ h1
    exact absurd h1 hq.not_ge
  obtain ⟨h1, h2⟩ := h.tests hκ hs hx hv hw hvx hwx
  set l := 𝓝 (((0 : ℝ), z), x, v, w)
  have tz : Tendsto (fun q : (ℝ × Jet2) × E 2 × E 2 × E 2 => q.1.2) l (𝓝 z) :=
    Continuous.tendsto (f := fun q : (ℝ × Jet2) × E 2 × E 2 × E 2 => q.1.2) (by fun_prop) _
  have tx : Tendsto (fun q : (ℝ × Jet2) × E 2 × E 2 × E 2 => rot q.2.1) l (𝓝 (rot x)) :=
    Continuous.tendsto (f := fun q : (ℝ × Jet2) × E 2 × E 2 × E 2 => rot q.2.1)
      (continuous_rot.comp (by fun_prop)) _
  have tv : Tendsto (fun q : (ℝ × Jet2) × E 2 × E 2 × E 2 => q.2.2.1) l (𝓝 v) :=
    Continuous.tendsto (f := fun q : (ℝ × Jet2) × E 2 × E 2 × E 2 => q.2.2.1) (by fun_prop) _
  have tw : Tendsto (fun q : (ℝ × Jet2) × E 2 × E 2 × E 2 => q.2.2.2) l (𝓝 w) :=
    Continuous.tendsto (f := fun q : (ℝ × Jet2) × E 2 × E 2 × E 2 => q.2.2.2) (by fun_prop) _
  have hd := h.gd_ne_zero
  have tvv := tendsto_nform hd tz tv tv
  have hA : nform z v v ≠ 0 := fun h0 => by
    rw [h0, inner_zero_left] at h1
    exact h1.false
  filter_upwards [(tvv.inner (tendsto_nform hd tz tx tx)).eventually (lt_mem_nhds h1),
    (tendsto_crossVal hA tvv (tendsto_nform hd tz tw tw) (tendsto_nform hd tz tv tw)).eventually
      (lt_mem_nhds h2)] with q hq1 hq2 _ _
  exact ⟨hq1, hq2⟩

/-- There is an angle such that the tests hold for all derivatives close to those at the centre. -/
theorem IsCentre.exists_good {κ s : ℝ} {z : Jet2} (h : IsCentre κ s z) (hκ : 0 < κ)
    (hs : s = 1 ∨ s = -1) : ∃ θ > 0, ∀ᶠ y in 𝓝 z, Good θ y := by
  have hK : IsCompact (Metric.sphere (0 : E 2) 1 ×ˢ Metric.sphere (0 : E 2) 1 ×ˢ
      Metric.sphere (0 : E 2) 1) :=
    (isCompact_sphere _ _).prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := ((0 : ℝ), z))
    (P := fun (p : ℝ × Jet2) (q : E 2 × E 2 × E 2) => |inner ℝ q.2.1 q.1| ≤ p.1 →
      |inner ℝ q.2.2 q.1| ≤ p.1 → Tests p.2 q.1 q.2.1 q.2.2) (by
    rintro ⟨x, v, w⟩ ⟨hx, hv, hw⟩
    exact h.eventually_tests hκ hs (mem_sphere_zero_iff_norm.1 hx) (mem_sphere_zero_iff_norm.1 hv)
      (mem_sphere_zero_iff_norm.1 hw))
  rw [nhds_prod_eq] at h1
  obtain ⟨θ, hθ, hpos⟩ := ((h1.curry.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have he : nform z (e 0) (e 0) ≠ 0 := h.nform_ne_zero hκ hs fun h0 => by
    have := congrArg (fun v : E 2 => v 0) h0
    simp [e] at this
  refine ⟨θ, hpos, ?_⟩
  filter_upwards [hθ, (continuousAt_gd z).eventually_ne h.gd_ne_zero,
    (tendsto_nform h.gd_ne_zero tendsto_id tendsto_const_nhds tendsto_const_nhds).eventually_ne he]
    with y hy hy1 hy2
  exact ⟨hy1, hy2, fun x v w hx hv hw => hy (x, v, w) ⟨mem_sphere_zero_iff_norm.2 hx,
    mem_sphere_zero_iff_norm.2 hv, mem_sphere_zero_iff_norm.2 hw⟩⟩

/-- The values on the angular direction change little, uniformly on the unit circle. -/
theorem eventually_nform_rot {z : Jet2} (hz : gd z ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y in 𝓝 z, ∀ x : E 2, ‖x‖ = 1 → ‖nform y (rot x) (rot x) - nform z (rot x) (rot x)‖ < c := by
  have h1 := (isCompact_sphere (0 : E 2) 1).eventually_forall_of_forall_eventually (x₀ := z)
    (P := fun y x => ‖nform y (rot x) (rot x) - nform z (rot x) (rot x)‖ < c) (by
    intro x _
    have tx : Tendsto (fun q : Jet2 × E 2 => rot q.2) (𝓝 (z, x)) (𝓝 (rot x)) :=
      (continuous_rot.comp continuous_snd).tendsto (z, x)
    have h2 := ((tendsto_nform hz (continuous_fst.tendsto (z, x)) tx tx).sub
      (tendsto_nform hz tendsto_const_nhds tx tx)).norm
    rw [sub_self, norm_zero] at h2
    exact h2.eventually (gt_mem_nhds hc))
  filter_upwards [h1] with y hy x hx using hy x (mem_sphere_zero_iff_norm.2 hx)

end Near

section Homogeneous

theorem norm_unit {x : E 2} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx

theorem eq_norm_smul {x : E 2} (hx : x ≠ 0) : x = ‖x‖ • ‖x‖⁻¹ • x := by
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

theorem abs_inner_unit_le {θ : ℝ} {x v : E 2} (hx : x ≠ 0) (hv : v ≠ 0) (h : NearAngular θ x v) :
    |inner ℝ (‖v‖⁻¹ • v) (‖x‖⁻¹ • x)| ≤ θ := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hv'),
    abs_of_pos (inv_pos.2 hx')]
  calc ‖v‖⁻¹ * (‖x‖⁻¹ * |inner ℝ v x|) ≤ ‖v‖⁻¹ * (‖x‖⁻¹ * (θ * ‖v‖ * ‖x‖)) := by
        gcongr
        exact h
    _ = θ := by field_simp

/-- The tests hold for all vectors close to the angular direction. -/
theorem Good.tests {θ : ℝ} {z : Jet2} (h : Good θ z) {x v w : E 2} (hx : x ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (hvx : NearAngular θ x v) (hwx : NearAngular θ x w) : Tests z x v w := by
  obtain ⟨h1, h2⟩ := h.2.2 _ _ _ (norm_unit hx) (norm_unit hv) (norm_unit hw)
    (abs_inner_unit_le hx hv hvx) (abs_inner_unit_le hx hw hwx)
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [Tests, eq_norm_smul hx, eq_norm_smul hv, eq_norm_smul hw]
  generalize ‖x‖⁻¹ • x = x' at h1 h2 ⊢
  generalize ‖v‖⁻¹ • v = v' at h1 h2 ⊢
  generalize ‖w‖⁻¹ • w = w' at h1 h2 ⊢
  have hA : nform z v' v' ≠ 0 := fun h0 => by
    rw [h0, inner_zero_left] at h1
    exact h1.false
  simp only [rot_smul, nform_smul]
  rw [crossVal_smul hA hv'.ne', real_inner_smul_left, real_inner_smul_right]
  exact ⟨by positivity, by positivity⟩

theorem nearAngular_rot {θ : ℝ} (hθ : 0 ≤ θ) (x : E 2) : NearAngular θ x (rot x) := by
  rw [NearAngular, inner_rot_self, abs_zero]
  positivity

end Homogeneous

section Family

/-- The derivatives of a smooth family are continuous in the parameter and the point. -/
theorem continuousAt_jetAt {J : ℝ → E 2 → E 4} {q : ℝ × E 2}
    (h : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ (fun z : ℝ × E 2 => J z.1 z.2) p) :
    ContinuousAt (fun p : ℝ × E 2 => jetAt (J p.1) p.2) q := by
  have hproj : ∀ p : ℝ × E 2, ContDiffAt ℝ ∞ (fun y : (ℝ × E 2) × E 2 => (y.1.1, y.2)) (p, p.2) :=
    fun p => (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt
  have h1 : ∀ p, ContDiffAt ℝ ∞ (fun z : ℝ × E 2 => J z.1 z.2) p →
      ContDiffAt ℝ ∞ (fun z : ℝ × E 2 => fderiv ℝ (J z.1) z.2) p := fun p hp =>
    ContDiffAt.fderiv (f := fun (z : ℝ × E 2) (y : E 2) => J z.1 y) (g := Prod.snd) (n := ∞)
      (ContDiffAt.comp (p, p.2) (g := fun z : ℝ × E 2 => J z.1 z.2) hp (hproj p)) contDiffAt_snd
      (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × E 2 => fderiv ℝ (fderiv ℝ (J z.1)) z.2) q :=
    ContDiffAt.fderiv (f := fun (z : ℝ × E 2) (y : E 2) => fderiv ℝ (J z.1) y) (g := Prod.snd) (n := ∞)
      (ContDiffAt.comp (q, q.2) (g := fun z : ℝ × E 2 => fderiv ℝ (J z.1) z.2)
        (h1 q h.self_of_nhds) (hproj q)) contDiffAt_snd (by simp)
  exact (h1 q h.self_of_nhds).continuousAt.prodMk h2.continuousAt

theorem continuousAt_jetAt_of_contDiffOn {δ₀ r : ℝ} {J : ℝ → E 2 → E 4}
    (h : ContDiffOn ℝ ∞ (fun z : ℝ × E 2 => J z.1 z.2) (Ioo (-δ₀) δ₀ ×ˢ Metric.ball 0 r)) {δ : ℝ}
    (hδ : δ ∈ Ioo (-δ₀) δ₀) {x : E 2} (hx : x ∈ Metric.ball (0 : E 2) r) :
    ContinuousAt (fun p : ℝ × E 2 => jetAt (J p.1) p.2) (δ, x) := by
  have ho : IsOpen (Ioo (-δ₀) δ₀ ×ˢ Metric.ball (0 : E 2) r) := isOpen_Ioo.prod Metric.isOpen_ball
  refine continuousAt_jetAt ?_
  filter_upwards [ho.mem_nhds (mk_mem_prod hδ hx)] with p hp
  exact h.contDiffAt (ho.mem_nhds hp)

theorem continuousAt_jetAt_slice {δ₀ r : ℝ} {J : ℝ → E 2 → E 4}
    (h : ContDiffOn ℝ ∞ (fun z : ℝ × E 2 => J z.1 z.2) (Ioo (-δ₀) δ₀ ×ˢ Metric.ball 0 r)) {δ : ℝ}
    (hδ : δ ∈ Ioo (-δ₀) δ₀) {x : E 2} (hx : x ∈ Metric.ball (0 : E 2) r) :
    ContinuousAt (jetAt (J δ)) x :=
  ContinuousAt.comp (g := fun p : ℝ × E 2 => jetAt (J p.1) p.2) (f := fun y => (δ, y))
    (continuousAt_jetAt_of_contDiffOn h hδ hx) (by fun_prop)

theorem jetAt_congr {f g : E 2 → E 4} {x : E 2} (h : f =ᶠ[𝓝 x] g) : jetAt f x = jetAt g x :=
  Prod.ext h.fderiv_eq h.fderiv.fderiv_eq

theorem continuousAt_jetAt_single {r : ℝ} {I : E 2 → E 4} (h : ContDiffOn ℝ ∞ I (Metric.ball 0 r))
    {x : E 2} (hx : x ∈ Metric.ball (0 : E 2) r) : ContinuousAt (jetAt I) x := by
  have h1 := h.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  exact (contDiffAt_fderiv h1).continuousAt.prodMk
    ((contDiffAt_fderiv h1).fderiv_right (m := ∞) (by simp)).continuousAt

/-- The leading part of the second form on the angular direction. -/
theorem isLittleO_secondForm {κ s : ℝ} {f : E 2 → E 4} (hf : ContinuousAt (jetAt f) 0)
    (h : CenterJet κ s f) :
    (fun x : E 2 => secondForm f x (rot x) (rot x) -
      WithLp.toLp 2 ![0, 0, κ * (x 1 ^ 2 - x 0 ^ 2), -(2 * κ * s * (x 0 * x 1))]) =o[𝓝 0]
        fun x => ‖x‖ ^ 2 := by
  have hz := isCentre_jetAt h
  refine isLittleO_iff.2 fun c hc => ?_
  filter_upwards [hf.eventually ((continuousAt_gd _).eventually_ne hz.gd_ne_zero),
    hf.eventually (eventually_nform_rot hz.gd_ne_zero hc)] with x hx1 hx2
  rw [secondForm_plane hx1, ← hz.nform_rot, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x‖)]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h1 := (hx2 _ (norm_unit hx)).le
  have h2 : ∀ z : Jet2, nform z (rot x) (rot x) =
      (‖x‖ * ‖x‖) • nform z (rot (‖x‖⁻¹ • x)) (rot (‖x‖⁻¹ • x)) := fun z => by
    rw [← nform_smul, ← rot_smul, ← eq_norm_smul hx]
  rw [h2, h2 (jetAt f 0), ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    mul_comm c, sq]
  gcongr

/-- The tests at one point, from the tests for the derivatives. -/
theorem Good.secondForm {θ : ℝ} (hθ : 0 < θ) {f : E 2 → E 4} {x : E 2} (h : Good θ (jetAt f x)) :
    (Function.Injective (fderiv ℝ f x) ∧ ∃ v w : E 2, secondForm f x v w ≠ 0) ∧
      (x ≠ 0 → secondForm f x (rot x) (rot x) ≠ 0 ∧
        ∀ v w : E 2, v ≠ 0 → w ≠ 0 → NearAngular θ x v → NearAngular θ x w →
          0 < inner ℝ (secondForm f x v v) (secondForm f x (rot x) (rot x)) ∧
            0 < crossTest f x v w) := by
  simp only [crossTest_eq, secondForm_plane h.1]
  refine ⟨⟨injective_of_gd h.1, e 0, e 0, h.2.1⟩, fun hx => ⟨fun h0 => ?_, fun v w hv hw hvx hwx =>
    h.tests hx hv hw hvx hwx⟩⟩
  have hr := nearAngular_rot hθ.le x
  have h1 := (h.tests hx (rot_ne_zero hx) (rot_ne_zero hx) hr hr).1
  rw [h0, inner_zero_left] at h1
  exact h1.false

end Family

end SurfaceEmbedding.AngularTests

namespace SurfaceEmbedding

open Set Topology Filter Manifold Asymptotics AngularTests Paper
open scoped ContDiff Manifold

/-- The tests for the second fundamental form near the centre. -/
theorem angularTests : Paper.AngularTests := by
  intro r κ s I hr hκ hs hI hc
  have h0 : (0 : E 2) ∈ Metric.ball (0 : E 2) r := Metric.mem_ball_self hr
  obtain ⟨θ, hθ, hgood⟩ := (isCentre_jetAt hc).exists_good hκ hs
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((continuousAt_jetAt_single hI h0).eventually hgood.eventually_nhds)
  refine ⟨min (ε / 2) (r / 2), by positivity, (min_le_right _ _).trans_lt (half_lt_self hr), θ, hθ, ?_⟩
  set a := min (ε / 2) (r / 2) with ha
  have haε : a < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have har : a < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  intro δ₀ J hδ₀ hJ hJ0 hJc
  have h00 : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ := ⟨neg_lt_zero.2 hδ₀, hδ₀⟩
  have h1 := (isCompact_closedBall (0 : E 2) a).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun δ x => Good θ (jetAt (J δ) x)) (by
    intro x hx
    have hxr : x ∈ Metric.ball (0 : E 2) r := Metric.closedBall_subset_ball har hx
    have h2 := hball x (Metric.closedBall_subset_ball haε hx)
    have h3 : jetAt (J 0) x = jetAt I x :=
      jetAt_congr (eventually_of_mem (Metric.isOpen_ball.mem_nhds hxr) hJ0)
    rw [← h3] at h2
    exact (continuousAt_jetAt_of_contDiffOn hJ h00 hxr).eventually h2)
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min η δ₀, lt_min hη hδ₀, min_le_right _ _, fun δ hδ => ?_⟩
  have hδη : dist δ 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]
    exact hδ.2.trans_le (min_le_left _ _)
  have hδ' : δ ∈ Ioo (-δ₀) δ₀ := ⟨(neg_lt_zero.2 hδ₀).trans hδ.1, hδ.2.trans_le (min_le_right _ _)⟩
  have h4 : ∀ x ∈ Metric.ball (0 : E 2) a, Good θ (jetAt (J δ) x) := fun x hx =>
    hηball hδη x (Metric.ball_subset_closedBall hx)
  exact ⟨fun x hx => ((h4 x hx).secondForm hθ).1, fun x hx => ((h4 x hx).secondForm hθ).2,
    isLittleO_secondForm (continuousAt_jetAt_slice hJ hδ' h0) (hJc δ hδ')⟩

end SurfaceEmbedding
