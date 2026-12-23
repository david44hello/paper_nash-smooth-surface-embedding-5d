-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.EulerNumber
public import SurfaceEmbedding.Proofs.CrossingControl.Frames
public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Charts

@[expose] public section

/-!
# Invariance of the normal Euler number under a smooth family of immersions

Let `f` and `g` be two immersions whose tangent planes are close at every point. The projection of a
normal field of `f` to the normal planes of `g` has the same zeros. At a zero the two index determinants
have a positive product: up to a Gram determinant it is the determinant of the products `⟨∂ᵢg, ∂ⱼf⟩`. So
both fields have the same indices. By compactness of the surface this applies to the maps `H t` and `H t₀`
for all `t` near `t₀`, and the interval is connected.
-/

namespace SurfaceEmbedding.EulerInvariant

open Set Topology Manifold Filter
open scoped Manifold ContDiff
open SurfaceEmbedding.CrossingControl

section Algebra

/-- The determinant of the products of the vectors `X, Y` with the vectors `X', Y'`. -/
noncomputable def mixedDet (X Y X' Y' : E 4) : ℝ :=
  inner ℝ X X' * inner ℝ Y Y' - inner ℝ X Y' * inner ℝ Y X'

variable {X Y X' Y' U V : E 4}

theorem mixedDet_symm (X Y X' Y' : E 4) : mixedDet X' Y' X Y = mixedDet X Y X' Y' := by
  simp only [mixedDet, real_inner_comm X X', real_inner_comm Y Y', real_inner_comm X Y',
    real_inner_comm Y X']
  ring

theorem mixedDet_self (X Y : E 4) : mixedDet X Y X Y = gramDet X Y := by
  simp only [mixedDet, gramDet, real_inner_comm X Y]

/-- The same change of basis on both sides multiplies the mixed determinant by a square. -/
theorem mixedDet_change (X Y X' Y' : E 4) (a b c d : ℝ) :
    mixedDet (a • X + b • Y) (c • X + d • Y) (a • X' + b • Y') (c • X' + d • Y') =
      (a * d - b * c) ^ 2 * mixedDet X Y X' Y' := by
  simp only [mixedDet, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The determinant of four vectors of `ℝ⁴`. -/
noncomputable def frameDet (X Y U V : E 4) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin 4 => (![X, Y, U, V] i) j)

theorem frameDet_add (X Y U V : E 4) (a b c d : ℝ) :
    frameDet X Y (U - (a • X + b • Y)) (V - (c • X + d • Y)) = frameDet X Y U V := by
  simp [frameDet, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem inner_eq_sum (X Y : E 4) : inner ℝ X Y = X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2 + X 3 * Y 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, mul_comm]

/-- The product of two determinants with the same normal part. -/
theorem frameDet_mul (h1 : inner ℝ X' U = 0) (h2 : inner ℝ X' V = 0) (h3 : inner ℝ Y' U = 0)
    (h4 : inner ℝ Y' V = 0) :
    frameDet X Y U V * frameDet X' Y' U V = mixedDet X Y X' Y' * gramDet U V := by
  have h : (Matrix.of fun i j : Fin 4 => (![X, Y, U, V] i) j) *
      (Matrix.of fun i j : Fin 4 => (![X', Y', U, V] i) j).transpose =
      !![inner ℝ X X', inner ℝ X Y', inner ℝ X U, inner ℝ X V;
        inner ℝ Y X', inner ℝ Y Y', inner ℝ Y U, inner ℝ Y V;
        inner ℝ U X', inner ℝ U Y', inner ℝ U U, inner ℝ U V;
        inner ℝ V X', inner ℝ V Y', inner ℝ V U, inner ℝ V V] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, inner_eq_sum, -inner_self_eq_norm_sq_to_K]
  rw [frameDet, frameDet, ← Matrix.det_transpose (Matrix.of fun i j : Fin 4 => (![X', Y', U, V] i) j),
    ← Matrix.det_mul, h, real_inner_comm X' U, real_inner_comm X' V, real_inner_comm Y' U,
    real_inner_comm Y' V, h1, h2, h3, h4, real_inner_comm U V]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, mixedDet, gramDet]
  ring

theorem gramDet_nonneg (U V : E 4) : 0 ≤ gramDet U V := by
  have h := real_inner_mul_inner_self_le U V
  rw [gramDet]
  linarith

/-- With a positive mixed determinant both determinants have the same sign. -/
theorem sign_frameDet_eq (h1 : inner ℝ X' U = 0) (h2 : inner ℝ X' V = 0) (h3 : inner ℝ Y' U = 0)
    (h4 : inner ℝ Y' V = 0) (hm : 0 < mixedDet X Y X' Y') (h0 : frameDet X' Y' U V ≠ 0) :
    SignType.sign (frameDet X Y U V) = SignType.sign (frameDet X' Y' U V) := by
  have h5 : 0 < gramDet U V := by
    refine lt_of_le_of_ne (gramDet_nonneg U V) fun h => h0 ?_
    have h6 := frameDet_mul (X := X') (Y := Y') h1 h2 h3 h4
    rw [← h, mul_zero] at h6
    exact mul_self_eq_zero.1 h6
  have h7 : 0 < frameDet X Y U V * frameDet X' Y' U V := by
    rw [frameDet_mul h1 h2 h3 h4]
    exact mul_pos hm h5
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h7 with ⟨h8, h9⟩ | ⟨h8, h9⟩
  · rw [sign_pos h8, sign_pos h9]
  · rw [sign_neg h8, sign_neg h9]

/-- A vector normal to `X', Y'` without a part normal to `X, Y` vanishes. -/
theorem eq_zero_of_nproj {w : E 4} (h1 : inner ℝ X' w = 0) (h2 : inner ℝ Y' w = 0)
    (hm : mixedDet X Y X' Y' ≠ 0) (h : nproj X Y w = 0) : w = 0 := by
  rw [nproj, sub_eq_zero] at h
  set a := (inner ℝ Y Y * inner ℝ X w - inner ℝ X Y * inner ℝ Y w) / gramDet X Y
  set b := (inner ℝ X X * inner ℝ Y w - inner ℝ X Y * inner ℝ X w) / gramDet X Y
  rw [h, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm X X',
    real_inner_comm Y X'] at h1
  rw [h, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm X Y',
    real_inner_comm Y Y'] at h2
  have ha : a * mixedDet X Y X' Y' = 0 := by
    rw [mixedDet]
    linear_combination (inner ℝ Y Y') * h1 - (inner ℝ Y X') * h2
  have hb : b * mixedDet X Y X' Y' = 0 := by
    rw [mixedDet]
    linear_combination (inner ℝ X X') * h2 - (inner ℝ X Y') * h1
  rw [h, (mul_eq_zero.1 ha).resolve_right hm, (mul_eq_zero.1 hb).resolve_right hm]
  simp

/-- At a zero of `k` the derivative of the projected field differs from that of `k` by tangent terms. -/
theorem fderiv_nproj {f g k : E 2 → E 4} {x : E 2} (h : gramDet (f x) (g x) ≠ 0)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hk : ContDiffAt ℝ ∞ k x) (h0 : k x = 0)
    (v : E 2) : ∃ a b : ℝ, fderiv ℝ (fun y => nproj (f y) (g y) (k y)) x v =
      fderiv ℝ k x v - (a • f x + b • g x) := by
  have hd : ContDiffAt ℝ ∞ (fun y => gramDet (f y) (g y)) x :=
    ((hf.inner ℝ hf).mul (hg.inner ℝ hg)).sub ((hf.inner ℝ hg).mul (hf.inner ℝ hg))
  let a : E 2 → ℝ := fun y => (inner ℝ (g y) (g y) * inner ℝ (f y) (k y) -
    inner ℝ (f y) (g y) * inner ℝ (g y) (k y)) / gramDet (f y) (g y)
  let b : E 2 → ℝ := fun y => (inner ℝ (f y) (f y) * inner ℝ (g y) (k y) -
    inner ℝ (f y) (g y) * inner ℝ (f y) (k y)) / gramDet (f y) (g y)
  have ha : ContDiffAt ℝ ∞ a x :=
    (((hg.inner ℝ hg).mul (hf.inner ℝ hk)).sub ((hf.inner ℝ hg).mul (hg.inner ℝ hk))).div hd h
  have hb : ContDiffAt ℝ ∞ b x :=
    (((hf.inner ℝ hf).mul (hg.inner ℝ hk)).sub ((hf.inner ℝ hg).mul (hf.inner ℝ hk))).div hd h
  have ha0 : a x = 0 := by simp [a, h0]
  have hb0 : b x = 0 := by simp [b, h0]
  have h1 := (hk.differentiableAt (by simp)).hasFDerivAt.sub
    (((ha.differentiableAt (by simp)).hasFDerivAt.smul (hf.differentiableAt (by simp)).hasFDerivAt).add
      ((hb.differentiableAt (by simp)).hasFDerivAt.smul (hg.differentiableAt (by simp)).hasFDerivAt))
  refine ⟨fderiv ℝ a x v, fderiv ℝ b x v, ?_⟩
  have h2 : HasFDerivAt (fun y => nproj (f y) (g y) (k y)) _ x := h1
  rw [h2.fderiv, ha0, hb0]
  simp

end Algebra

section Fields

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {f g s : M → E 4} {p : M}

/-- The mixed determinant of the tangent planes of two maps at a point. -/
noncomputable def tanDet (f g : M → E 4) (p : M) : ℝ :=
  mixedDet (dmap f p (e 0)) (dmap f p (e 1)) (dmap g p (e 0)) (dmap g p (e 1))

omit [IsManifold (𝓡 2) ∞ M] in
theorem tanDet_symm (f g : M → E 4) (p : M) : tanDet g f p = tanDet f g p := mixedDet_symm _ _ _ _

omit [IsManifold (𝓡 2) ∞ M] in
theorem zeroIndex_eq (f s : M → E 4) (p : M) : zeroIndex f s p =
    SignType.sign (frameDet (dmap f p (e 0)) (dmap f p (e 1)) (dmap s p (e 0)) (dmap s p (e 1))) := rfl

/-- At a zero the derivative of a normal field is normal. -/
theorem inner_dmap_dmap (hf : Smooth f) (hs : Smooth s)
    (hn : ∀ q, ∀ v : TangentSpace (𝓡 2) q, inner ℝ (dmap f q v) (s q) = 0) (h0 : s p = 0)
    (v w : E 2) : inner ℝ (dmap f p v) (dmap s p w) = 0 := by
  set φ := chartAt (E 2) p with hφdef
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ φ.source := mem_chart_source _ p
  have hx := φ.map_source hp
  rw [Oblique.dmap_eq_fderiv hf p v, Oblique.dmap_eq_fderiv hs p w]
  have h1 : (fun y => inner ℝ (fderiv ℝ (f ∘ φ.symm) y v) ((s ∘ φ.symm) y)) =ᶠ[𝓝 (φ p)]
      fun _ => (0 : ℝ) := by
    filter_upwards [φ.open_target.mem_nhds hx] with y hy
    rw [fderiv_read hf hφ hy]
    exact hn _ _
  have hd1 : DifferentiableAt ℝ (fun y => fderiv ℝ (f ∘ φ.symm) y v) (φ p) :=
    ((contDiffAt_fderiv (contDiffAt_read hf hφ hx)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const v)
  have hd2 : DifferentiableAt ℝ (s ∘ φ.symm) (φ p) :=
    (contDiffAt_read hs hφ hx).differentiableAt (by simp)
  have h2 := fderiv_inner_apply ℝ hd1 hd2 w
  rw [h1.fderiv_eq] at h2
  have h3 : (s ∘ φ.symm) (φ p) = 0 := by simp [φ.left_inv hp, h0]
  rw [h3, inner_zero_right, add_zero] at h2
  simpa using h2.symm

/-- The projection of the field `s` to the normal planes of `g`. -/
noncomputable def moved (g s : M → E 4) (q : M) : E 4 := (normalSpace g q).starProjection (s q)

theorem smooth_moved (hg : Imm g) (hs : Smooth s) : Smooth (moved g s) := fun p =>
  contMDiffAt_normalProj hg (hs p)

theorem moved_eq (hg : Imm g) (s : M → E 4) (p : M) :
    moved g s p = nproj (dmap g p (e 0)) (dmap g p (e 1)) (s p) := by
  rw [Oblique.dmap_eq_fderiv hg.1 p (e 0), Oblique.dmap_eq_fderiv hg.1 p (e 1)]
  exact starProjection_normalSpace hg (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source _ p) _

theorem dmap_moved (hg : Imm g) (hs : Smooth s) (h0 : s p = 0) (v : E 2) :
    ∃ a b : ℝ, dmap (moved g s) p v =
      dmap s p v - (a • dmap g p (e 0) + b • dmap g p (e 1)) := by
  set φ := chartAt (E 2) p with hφdef
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ φ.source := mem_chart_source _ p
  have hx := φ.map_source hp
  have hG := contDiffAt_read hg.1 hφ hx
  have h3 : (s ∘ φ.symm) (φ p) = 0 := by simp [φ.left_inv hp, h0]
  obtain ⟨a, b, h1⟩ := fderiv_nproj (gramDet_pdv_pos (injective_fderiv_read_imm hg hφ hx)).ne'
    (contDiffAt_pdv hG 0) (contDiffAt_pdv hG 1) (contDiffAt_read hs hφ hx) h3 v
  refine ⟨a, b, ?_⟩
  rw [Oblique.dmap_eq_fderiv (smooth_moved hg hs) p v, Oblique.dmap_eq_fderiv hs p v,
    Oblique.dmap_eq_fderiv hg.1 p (e 0), Oblique.dmap_eq_fderiv hg.1 p (e 1)]
  refine Eq.trans ?_ h1
  have h2 : moved g s ∘ φ.symm =ᶠ[𝓝 (φ p)] fun y =>
      nproj (pdv 0 (g ∘ φ.symm) y) (pdv 1 (g ∘ φ.symm) y) ((s ∘ φ.symm) y) := by
    filter_upwards [φ.open_target.mem_nhds hx] with y hy
    have h4 := starProjection_normalSpace hg hφ (φ.map_target hy) (s (φ.symm y))
    rw [φ.right_inv hy] at h4
    exact h4
  rw [h2.fderiv_eq]

/-- A normal field moves to a map with nearby tangent planes, with the same zeros and indices. -/
theorem hasNormalEuler_of_tanDet_pos {k : ℤ} (hf : Smooth f) (hg : Imm g)
    (h : ∀ p, 0 < tanDet g f p) (hk : HasNormalEuler f k) : HasNormalEuler g k := by
  obtain ⟨s, ⟨hs, hn⟩, hfin, hne, hsum⟩ := hk
  have hs' : Smooth s := contMDiffOn_univ.1 hs
  have hn' : ∀ q, ∀ v : TangentSpace (𝓡 2) q, inner ℝ (dmap f q v) (s q) = 0 := fun q v =>
    hn q (mem_univ q) v
  have hzero : ∀ p, moved g s p = 0 ↔ s p = 0 := fun p => by
    rw [moved_eq hg]
    constructor
    · exact eq_zero_of_nproj (hn' p _) (hn' p _) (h p).ne'
    · intro h0
      rw [h0]
      simp [nproj]
  have hset : {p | moved g s p = 0} = {p | s p = 0} := ext hzero
  have hidx : ∀ p, s p = 0 → zeroIndex g (moved g s) p = zeroIndex f s p := fun p h0 => by
    obtain ⟨a, b, h1⟩ := dmap_moved hg hs' h0 (e 0)
    obtain ⟨c, d, h2⟩ := dmap_moved hg hs' h0 (e 1)
    have h3 := hne p h0
    rw [zeroIndex_eq] at h3
    rw [zeroIndex_eq, zeroIndex_eq, h1, h2, frameDet_add]
    congr 1
    refine sign_frameDet_eq (inner_dmap_dmap hf hs' hn' h0 _ _) (inner_dmap_dmap hf hs' hn' h0 _ _)
      (inner_dmap_dmap hf hs' hn' h0 _ _) (inner_dmap_dmap hf hs' hn' h0 _ _) (h p) fun h4 => h3 ?_
    rw [h4]
    simp
  refine ⟨moved g s, ⟨contMDiffOn_univ.2 (smooth_moved hg hs'), fun p _ v => ?_⟩, ?_, ?_, ?_⟩
  · exact mem_normalSpace.1 (Submodule.starProjection_apply_mem _ _) v
  · rwa [hset]
  · intro p hp
    rw [hidx p ((hzero p).1 hp)]
    exact hne p ((hzero p).1 hp)
  · rw [← hsum]
    exact finsum_mem_congr hset fun p hp => hidx p hp

end Fields

section Family

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {H : ℝ → M → E 4} {φ : OpenPartialHomeomorph M (E 2)}

omit [IsManifold (𝓡 2) ∞ M] in
/-- The mixed determinant of two maps in a chart. -/
theorem tanDet_eq {f g : M → E 4} (hf : Smooth f) (hg : Smooth g)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M} (hp : p ∈ φ.source) :
    tanDet f g p = (dchart φ p (e 0) 0 * dchart φ p (e 1) 1 -
        dchart φ p (e 0) 1 * dchart φ p (e 1) 0) ^ 2 *
      mixedDet (pdv 0 (f ∘ φ.symm) (φ p)) (pdv 1 (f ∘ φ.symm) (φ p))
        (pdv 0 (g ∘ φ.symm) (φ p)) (pdv 1 (g ∘ φ.symm) (φ p)) := by
  have h : ∀ {f : M → E 4}, Smooth f → ∀ v : E 2, dmap f p v =
      dchart φ p v 0 • pdv 0 (f ∘ φ.symm) (φ p) + dchart φ p v 1 • pdv 1 (f ∘ φ.symm) (φ p) :=
    fun hf v => (dmap_eq_fderiv_read hf hφ hp v).trans (fderiv_eq_pdv _)
  rw [tanDet, h hf, h hf, h hg, h hg, mixedDet_change]

theorem tanDet_self_pos {f : M → E 4} (hf : Imm f) (p : M) : 0 < tanDet f f p := by
  rw [tanDet, mixedDet_self, Oblique.dmap_eq_fderiv hf.1 p (e 0), Oblique.dmap_eq_fderiv hf.1 p (e 1)]
  exact gramDet_pdv_pos (injective_fderiv_read_imm hf (IsManifold.chart_mem_maximalAtlas p)
    ((chartAt (E 2) p).map_source (mem_chart_source _ p)))

omit [IsManifold (𝓡 2) ∞ M] in
theorem smooth_slice (hH : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 4) ∞ (fun z : ℝ × M => H z.1 z.2))
    (t : ℝ) : Smooth (H t) :=
  ContMDiff.comp (g := fun z : ℝ × M => H z.1 z.2) (f := fun q : M => (t, q)) hH
    (contMDiff_const.prodMk contMDiff_id)

omit [IsManifold (𝓡 2) ∞ M] in
/-- The first derivatives of a smooth family in a chart are continuous in the parameter and the
point. -/
theorem continuousAt_pdv_family
    (hH : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 4) ∞ (fun z : ℝ × M => H z.1 z.2))
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (i : Fin 2) (t : ℝ) {p : M} (hp : p ∈ φ.source) :
    ContinuousAt (fun z : ℝ × M => pdv i (H z.1 ∘ φ.symm) (φ z.2)) (t, p) := by
  have hx := φ.map_source hp
  have h1 : ContDiffAt ℝ ∞ (fun y : (ℝ × E 2) × E 2 => H y.1.1 (φ.symm y.2)) ((t, φ p), φ p) := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := (𝓘(ℝ, ℝ)).prod (𝓡 2))
      (g := fun z : ℝ × M => H z.1 z.2) (f := fun y : (ℝ × E 2) × E 2 => (y.1.1, φ.symm y.2))
      ((t, φ p), φ p) (hH _) (ContMDiffAt.prodMk ?_ ?_))
    · exact (contDiff_fst.fst.contDiffAt).contMDiffAt
    · exact ContMDiffAt.comp (g := φ.symm) (f := fun y : (ℝ × E 2) × E 2 => y.2) ((t, φ p), φ p)
        (contMDiffAt_symm_of_mem_maximalAtlas hφ hx) contDiffAt_snd.contMDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × E 2 => fderiv ℝ (H z.1 ∘ φ.symm) z.2) (t, φ p) :=
    ContDiffAt.fderiv (f := fun (z : ℝ × E 2) (y : E 2) => H z.1 (φ.symm y)) (g := Prod.snd) (n := ∞)
      h1 contDiffAt_snd (by simp)
  have h3 : ContinuousAt (fun z : ℝ × M => (z.1, φ z.2)) (t, p) :=
    continuousAt_fst.prodMk ((φ.continuousAt hp).comp continuousAt_snd)
  have h4 := ContinuousAt.comp (f := fun z : ℝ × M => (z.1, φ z.2)) (x := (t, p)) h2.continuousAt h3
  exact h4.clm_apply continuousAt_const

/-- On a compact surface the tangent planes of `H t` and `H t₀` are close everywhere, for `t` near
`t₀`. -/
theorem eventually_tanDet_pos [CompactSpace M]
    (hH : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 4) ∞ (fun z : ℝ × M => H z.1 z.2)) {t₀ : ℝ}
    (h₀ : Imm (H t₀)) : ∀ᶠ t in 𝓝 t₀, ∀ p, 0 < tanDet (H t) (H t₀) p := by
  have h := (isCompact_univ (X := M)).eventually_forall_of_forall_eventually (x₀ := t₀)
    (P := fun t p => 0 < tanDet (H t) (H t₀) p) fun p _ => ?_
  · exact h.mono fun t ht p => ht p (mem_univ p)
  set φ := chartAt (E 2) p with hφdef
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ φ.source := mem_chart_source _ p
  have hc := fun i => continuousAt_pdv_family hH hφ i t₀ hp
  have hc' : ∀ i, ContinuousAt (fun z : ℝ × M => pdv i (H t₀ ∘ φ.symm) (φ z.2)) (t₀, p) := fun i =>
    ContinuousAt.comp (g := fun q : M => pdv i (H t₀ ∘ φ.symm) (φ q)) (f := Prod.snd)
      ((contDiffAt_pdv (contDiffAt_read h₀.1 hφ (φ.map_source hp)) i).continuousAt.comp
        (φ.continuousAt hp)) continuousAt_snd
  have hm : ContinuousAt (fun z : ℝ × M =>
      mixedDet (pdv 0 (H z.1 ∘ φ.symm) (φ z.2)) (pdv 1 (H z.1 ∘ φ.symm) (φ z.2))
        (pdv 0 (H t₀ ∘ φ.symm) (φ z.2)) (pdv 1 (H t₀ ∘ φ.symm) (φ z.2))) (t₀, p) :=
    (((hc 0).inner (hc' 0)).mul ((hc 1).inner (hc' 1))).sub
      (((hc 0).inner (hc' 1)).mul ((hc 1).inner (hc' 0)))
  have hpos : 0 < mixedDet (pdv 0 (H t₀ ∘ φ.symm) (φ p)) (pdv 1 (H t₀ ∘ φ.symm) (φ p))
      (pdv 0 (H t₀ ∘ φ.symm) (φ p)) (pdv 1 (H t₀ ∘ φ.symm) (φ p)) := by
    rw [mixedDet_self]
    exact gramDet_pdv_pos (injective_fderiv_read_imm h₀ hφ (φ.map_source hp))
  filter_upwards [hm.eventually (lt_mem_nhds hpos),
    continuousAt_snd.eventually (φ.open_source.mem_nhds hp)] with z hz hq
  have h1 := tanDet_self_pos h₀ z.2
  rw [tanDet_eq h₀.1 h₀.1 hφ hq] at h1
  rw [tanDet_eq (smooth_slice hH z.1) h₀.1 hφ hq]
  refine mul_pos (lt_of_le_of_ne (sq_nonneg _) fun h2 => ?_) hz
  rw [← h2, zero_mul] at h1
  exact lt_irrefl _ h1

end Family

end SurfaceEmbedding.EulerInvariant

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

/-- **Invariance of the normal Euler number** under a smooth family of immersions. -/
theorem normalEulerInvariant : NormalEulerInvariant.{u} := by
  intro M _ _ _ _ _ _ _ H k hH himm h0
  have h := isPreconnected_Icc.induction₂ (s := Icc (0 : ℝ) 1)
    (fun t t' => HasNormalEuler (H t) k ↔ HasNormalEuler (H t') k) (fun t ht => ?_)
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h1 => h1.symm)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · exact h.1 h0
  · filter_upwards [(EulerInvariant.eventually_tanDet_pos hH (himm t ht)).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with t' h1 ht'
    constructor
    · exact EulerInvariant.hasNormalEuler_of_tanDet_pos (himm t ht).1 (himm t' ht') h1
    · refine EulerInvariant.hasNormalEuler_of_tanDet_pos (himm t' ht').1 (himm t ht) fun p => ?_
      rw [EulerInvariant.tanDet_symm]
      exact h1 p

end SurfaceEmbedding
