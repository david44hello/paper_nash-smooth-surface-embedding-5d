-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Disks

@[expose] public section

/-!
# Planes in `ℝ⁴`: projections and orthonormal frames that depend smoothly on the data
-/

namespace SurfaceEmbedding.LoopConstruction

open Set Topology Filter Module
open scoped ContDiff

/-- The Gram determinant of two vectors. -/
noncomputable def gram2 (a b : E 4) : ℝ := inner ℝ a a * inner ℝ b b - inner ℝ a b * inner ℝ a b

/-- The projection of `w` to the orthogonal complement of two independent vectors. -/
noncomputable def perp2 (a b w : E 4) : E 4 :=
  w - ((inner ℝ b b * inner ℝ a w - inner ℝ a b * inner ℝ b w) * (gram2 a b)⁻¹) • a -
    ((inner ℝ a a * inner ℝ b w - inner ℝ a b * inner ℝ a w) * (gram2 a b)⁻¹) • b

section Gram

variable {a b w : E 4}

theorem linearIndependent_of_gram2 (h : gram2 a b ≠ 0) : LinearIndependent ℝ ![a, b] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 : s * inner ℝ a a + t * inner ℝ a b = 0 := by
    have h2 := congrArg (inner ℝ a) hst
    simpa [inner_add_right, inner_smul_right] using h2
  have h2 : s * inner ℝ a b + t * inner ℝ b b = 0 := by
    have h2 := congrArg (inner ℝ b) hst
    simpa [inner_add_right, inner_smul_right, real_inner_comm a b] using h2
  constructor
  · refine (mul_eq_zero.1 (?_ : s * gram2 a b = 0)).resolve_right h
    rw [gram2]
    linear_combination inner ℝ b b * h1 - inner ℝ a b * h2
  · refine (mul_eq_zero.1 (?_ : t * gram2 a b = 0)).resolve_right h
    rw [gram2]
    linear_combination inner ℝ a a * h2 - inner ℝ a b * h1

theorem gram2_pos (h : LinearIndependent ℝ ![a, b]) : 0 < gram2 a b := by
  rw [LinearIndependent.pair_iff] at h
  have hb : 0 < inner ℝ b b := by
    refine real_inner_self_pos.2 fun h0 => ?_
    simpa using h 0 1 (by simp [h0])
  let u : E 4 := (inner ℝ b b : ℝ) • a - (inner ℝ a b : ℝ) • b
  have h1 : inner ℝ u u = inner ℝ b b * gram2 a b := by
    simp only [u, gram2, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a b]
    ring
  have hu : u ≠ 0 := fun h0 => hb.ne' (h (inner ℝ b b) (-inner ℝ a b) (by
    rw [neg_smul, ← sub_eq_add_neg]
    exact h0)).1
  have h2 : 0 < inner ℝ u u := real_inner_self_pos.2 hu
  rw [h1] at h2
  exact pos_of_mul_pos_right h2 hb.le

theorem inner_perp2_left (h : gram2 a b ≠ 0) : inner ℝ a (perp2 a b w) = 0 := by
  have h1 : gram2 a b * (gram2 a b)⁻¹ = 1 := mul_inv_cancel₀ h
  simp only [perp2, inner_sub_right, real_inner_smul_right]
  rw [gram2] at h1 ⊢
  linear_combination (-inner ℝ a w) * h1

theorem inner_perp2_right (h : gram2 a b ≠ 0) : inner ℝ b (perp2 a b w) = 0 := by
  have h1 : gram2 a b * (gram2 a b)⁻¹ = 1 := mul_inv_cancel₀ h
  simp only [perp2, inner_sub_right, real_inner_smul_right, real_inner_comm a b]
  rw [gram2] at h1 ⊢
  linear_combination (-inner ℝ b w) * h1

theorem mem_span_pair_orthogonal : w ∈ (Submodule.span ℝ {a, b})ᗮ ↔ inner ℝ a w = 0 ∧ inner ℝ b w = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    exact ⟨h _ (Submodule.subset_span (by simp)), h _ (Submodule.subset_span (by simp))⟩
  · rintro ⟨h1, h2⟩ v hv
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hv
    rw [inner_add_left, inner_smul_left, inner_smul_left, h1, h2]
    simp

theorem starProjection_eq_perp2 (h : gram2 a b ≠ 0) (w : E 4) :
    (Submodule.span ℝ {a, b})ᗮ.starProjection w = perp2 a b w := by
  refine Submodule.eq_starProjection_of_mem_orthogonal' (u := w) (z := w - perp2 a b w)
    (mem_span_pair_orthogonal.2 ⟨inner_perp2_left h, inner_perp2_right h⟩) ?_ (by abel)
  rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_pair]
  exact ⟨_, _, by rw [perp2]; abel⟩

theorem sub_perp2_mem (a b w : E 4) : w - perp2 a b w ∈ Submodule.span ℝ {a, b} := by
  rw [Submodule.mem_span_pair]
  exact ⟨_, _, by rw [perp2]; abel⟩

end Gram

section Cross

/-- The minors of three vectors. -/
noncomputable def minor (a b c : E 4) (i j k : Fin 4) : ℝ :=
  a i * (b j * c k - b k * c j) - a j * (b i * c k - b k * c i) + a k * (b i * c j - b j * c i)

/-- The cross product of three vectors of `ℝ⁴`. -/
noncomputable def cross3 (a b c : E 4) : E 4 :=
  WithLp.toLp 2 ![minor a b c 1 2 3, -minor a b c 0 2 3, minor a b c 0 1 3, -minor a b c 0 1 2]

variable {a b c : E 4}

theorem inner_four (v w : E 4) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial]
  ring

theorem inner_cross3 (v : E 4) : inner ℝ v (cross3 a b c) = v 0 * minor a b c 1 2 3 -
    v 1 * minor a b c 0 2 3 + v 2 * minor a b c 0 1 3 - v 3 * minor a b c 0 1 2 := by
  rw [inner_four]
  simp only [cross3, Matrix.cons_val]
  ring

theorem inner_cross3_first : inner ℝ a (cross3 a b c) = 0 := by
  rw [inner_cross3]; simp only [minor]; ring

theorem inner_cross3_second : inner ℝ b (cross3 a b c) = 0 := by
  rw [inner_cross3]; simp only [minor]; ring

theorem inner_cross3_third : inner ℝ c (cross3 a b c) = 0 := by
  rw [inner_cross3]; simp only [minor]; ring

/-- The norm of the cross product, if the third vector is orthogonal to the others. -/
theorem inner_cross3_self (hac : inner ℝ a c = 0) (hbc : inner ℝ b c = 0) :
    inner ℝ (cross3 a b c) (cross3 a b c) = gram2 a b * inner ℝ c c := by
  have h1 : inner ℝ (cross3 a b c) (cross3 a b c) = gram2 a b * inner ℝ c c -
      inner ℝ a a * inner ℝ b c ^ 2 - inner ℝ b b * inner ℝ a c ^ 2 +
        2 * inner ℝ a b * inner ℝ a c * inner ℝ b c := by
    simp only [gram2, inner_four, cross3, Matrix.cons_val, minor]
    ring
  rw [h1, hac, hbc]
  ring

end Cross

section Frame

/-- The first vector of the frame: the direction of the projection of `m`. -/
noncomputable def fr₁ (a b m : E 4) : E 4 := (√(inner ℝ (perp2 a b m) (perp2 a b m)))⁻¹ • perp2 a b m

/-- The second vector of the frame. -/
noncomputable def fr₂ (a b m : E 4) : E 4 := (√(gram2 a b))⁻¹ • cross3 a b (fr₁ a b m)

/-- The vector with coordinates `z` in a frame. -/
noncomputable def emb (e₁ e₂ : E 4) (z : ℂ) : E 4 := z.re • e₁ + z.im • e₂

/-- The coordinates of a vector in a frame. -/
noncomputable def coor (e₁ e₂ v : E 4) : ℂ := ⟨inner ℝ e₁ v, inner ℝ e₂ v⟩

variable {a b m : E 4}

theorem inner_smul_inv_sqrt {v : E 4} {r : ℝ} (hr : 0 < r) (h : inner ℝ v v = r) :
    inner ℝ ((√r)⁻¹ • v) ((√r)⁻¹ • v) = 1 := by
  have h1 := Real.mul_self_sqrt hr.le
  have h2 : √r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  rw [real_inner_smul_left, real_inner_smul_right, h]
  field_simp
  rw [sq, h1]

theorem fr₁_self (hm : perp2 a b m ≠ 0) : inner ℝ (fr₁ a b m) (fr₁ a b m) = 1 :=
  inner_smul_inv_sqrt (real_inner_self_pos.2 hm) rfl

theorem inner_fr₁ (h : gram2 a b ≠ 0) : inner ℝ a (fr₁ a b m) = 0 ∧ inner ℝ b (fr₁ a b m) = 0 := by
  rw [fr₁, real_inner_smul_right, real_inner_smul_right, inner_perp2_left h, inner_perp2_right h]
  simp

theorem fr₂_self (h : 0 < gram2 a b) (hm : perp2 a b m ≠ 0) :
    inner ℝ (fr₂ a b m) (fr₂ a b m) = 1 := by
  obtain ⟨h1, h2⟩ := inner_fr₁ (m := m) h.ne'
  refine inner_smul_inv_sqrt h ?_
  rw [inner_cross3_self h1 h2, fr₁_self hm, mul_one]

theorem inner_fr₂ : inner ℝ a (fr₂ a b m) = 0 ∧ inner ℝ b (fr₂ a b m) = 0 ∧
    inner ℝ (fr₁ a b m) (fr₂ a b m) = 0 := by
  simp only [fr₂, real_inner_smul_right, inner_cross3_first, inner_cross3_second, inner_cross3_third,
    mul_zero, and_self]

theorem inner_emb {e₁ e₂ : E 4} (h1 : inner ℝ e₁ e₁ = (1 : ℝ)) (h2 : inner ℝ e₂ e₂ = (1 : ℝ))
    (h12 : inner ℝ e₁ e₂ = (0 : ℝ)) (z w : ℂ) :
    inner ℝ (emb e₁ e₂ z) (emb e₁ e₂ w) = z.re * w.re + z.im * w.im := by
  have h21 : inner ℝ e₂ e₁ = (0 : ℝ) := by rw [real_inner_comm, h12]
  simp only [emb, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h2,
    h12, h21]
  ring

theorem norm_emb {e₁ e₂ : E 4} (h1 : inner ℝ e₁ e₁ = (1 : ℝ)) (h2 : inner ℝ e₂ e₂ = (1 : ℝ))
    (h12 : inner ℝ e₁ e₂ = (0 : ℝ)) (z : ℂ) : ‖emb e₁ e₂ z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_emb h1 h2 h12,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

/-- The two vectors of the frame span the plane. -/
theorem emb_coor (h : 0 < gram2 a b) (hm : perp2 a b m ≠ 0) {v : E 4}
    (hv : v ∈ (Submodule.span ℝ {a, b})ᗮ) :
    emb (fr₁ a b m) (fr₂ a b m) (coor (fr₁ a b m) (fr₂ a b m) v) = v := by
  set P := (Submodule.span ℝ {a, b})ᗮ with hP
  have hli := linearIndependent_of_gram2 h.ne'
  have hrange : range ![a, b] = {a, b} := by
    ext v
    simp [eq_comm, or_comm]
  have hfin : finrank ℝ (Submodule.span ℝ {a, b}) = 2 := by
    have h1 := finrank_span_eq_card hli
    rw [hrange] at h1
    simpa using h1
  have hfinP : finrank ℝ P = 2 := by
    have h1 := (Submodule.span ℝ {a, b}).finrank_add_finrank_orthogonal
    rw [hfin, finrank_euclideanSpace_fin, ← hP] at h1
    omega
  have h1 := inner_fr₁ (m := m) h.ne'
  have h2 := inner_fr₂ (a := a) (b := b) (m := m)
  let f : Fin 2 → P := ![⟨fr₁ a b m, mem_span_pair_orthogonal.2 h1⟩,
    ⟨fr₂ a b m, mem_span_pair_orthogonal.2 ⟨h2.1, h2.2.1⟩⟩]
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · exact fr₁_self hm
    · exact h2.2.2
    · exact (real_inner_comm _ _).trans h2.2.2
    · exact fr₂_self h hm
  let B : OrthonormalBasis (Fin 2) ℝ P := OrthonormalBasis.mk hf (by
    have h3 := hf.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hfinP])
    exact h3.ge)
  have h3 := congrArg (Subtype.val) (B.sum_repr' ⟨v, hv⟩)
  simp only [Fin.sum_univ_two, B, OrthonormalBasis.coe_mk] at h3
  exact h3

end Frame

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b m w : X → E 4} {x : X}

theorem contDiffAt_gram2 (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun y => gram2 (a y) (b y)) x :=
  ((ha.inner ℝ ha).mul (hb.inner ℝ hb)).sub ((ha.inner ℝ hb).mul (ha.inner ℝ hb))

theorem contDiffAt_perp2 (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (hw : ContDiffAt ℝ ∞ w x) (h : gram2 (a x) (b x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => perp2 (a y) (b y) (w y)) x := by
  have h1 := (contDiffAt_gram2 ha hb).inv h
  exact (hw.sub (((((hb.inner ℝ hb).mul (ha.inner ℝ hw)).sub ((ha.inner ℝ hb).mul (hb.inner ℝ hw))).mul
    h1).smul ha)).sub ((((((ha.inner ℝ ha).mul (hb.inner ℝ hw)).sub
      ((ha.inner ℝ hb).mul (ha.inner ℝ hw))).mul h1)).smul hb)

theorem contDiffAt_apply (ha : ContDiffAt ℝ ∞ a x) (i : Fin 4) : ContDiffAt ℝ ∞ (fun y => a y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x ha

theorem contDiffAt_minor {c : X → E 4} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (hc : ContDiffAt ℝ ∞ c x) (i j k : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => minor (a y) (b y) (c y) i j k) x := by
  have h1 := contDiffAt_apply ha
  have h2 := contDiffAt_apply hb
  have h3 := contDiffAt_apply hc
  unfold minor
  exact ((((h1 i).mul (((h2 j).mul (h3 k)).sub ((h2 k).mul (h3 j)))).sub
    ((h1 j).mul (((h2 i).mul (h3 k)).sub ((h2 k).mul (h3 i))))).add
      ((h1 k).mul (((h2 i).mul (h3 j)).sub ((h2 j).mul (h3 i)))))

theorem contDiffAt_cross3 {c : X → E 4} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (hc : ContDiffAt ℝ ∞ c x) : ContDiffAt ℝ ∞ (fun y => cross3 (a y) (b y) (c y)) x := by
  have h1 := contDiffAt_minor ha hb hc
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact h1 1 2 3
  · exact (h1 0 2 3).neg
  · exact h1 0 1 3
  · exact (h1 0 1 2).neg

theorem contDiffAt_fr₁ (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) (hm : ContDiffAt ℝ ∞ m x)
    (h : gram2 (a x) (b x) ≠ 0) (h' : perp2 (a x) (b x) (m x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => fr₁ (a y) (b y) (m y)) x := by
  have h1 := contDiffAt_perp2 ha hb hm h
  have h2 : 0 < inner ℝ (perp2 (a x) (b x) (m x)) (perp2 (a x) (b x) (m x)) := real_inner_self_pos.2 h'
  exact (((h1.inner ℝ h1).sqrt h2.ne').inv (Real.sqrt_pos.2 h2).ne').smul h1

theorem contDiffAt_fr₂ (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) (hm : ContDiffAt ℝ ∞ m x)
    (h : 0 < gram2 (a x) (b x)) (h' : perp2 (a x) (b x) (m x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => fr₂ (a y) (b y) (m y)) x :=
  (((contDiffAt_gram2 ha hb).sqrt h.ne').inv (Real.sqrt_pos.2 h).ne').smul
    (contDiffAt_cross3 ha hb (contDiffAt_fr₁ ha hb hm h.ne' h'))

theorem contDiffAt_emb {e₁ e₂ : X → E 4} {z : X → ℂ} (h1 : ContDiffAt ℝ ∞ e₁ x)
    (h2 : ContDiffAt ℝ ∞ e₂ x) (hz : ContDiffAt ℝ ∞ z x) :
    ContDiffAt ℝ ∞ (fun y => emb (e₁ y) (e₂ y) (z y)) x :=
  ((Complex.reCLM.contDiff.contDiffAt.comp x hz).smul h1).add
    ((Complex.imCLM.contDiff.contDiffAt.comp x hz).smul h2)

theorem contDiffAt_coor {e₁ e₂ v : X → E 4} (h1 : ContDiffAt ℝ ∞ e₁ x)
    (h2 : ContDiffAt ℝ ∞ e₂ x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => coor (e₁ y) (e₂ y) (v y)) x := by
  have h3 : (fun y => coor (e₁ y) (e₂ y) (v y)) = fun y =>
      ((inner ℝ (e₁ y) (v y) : ℝ) : ℂ) + ((inner ℝ (e₂ y) (v y) : ℝ) : ℂ) * Complex.I := by
    funext y
    apply Complex.ext <;> simp [coor]
  rw [h3]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x (h1.inner ℝ hv)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (h2.inner ℝ hv)).mul contDiffAt_const)

end Smooth

end SurfaceEmbedding.LoopConstruction
