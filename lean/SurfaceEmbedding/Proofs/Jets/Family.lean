-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Jets.Normal

@[expose] public section

/-!
# Families of changes in a chart that are small in `C¹` with a small change of the metric in `C¹`

The second derivatives of the family may stay large. Only their products with the tangent vectors
must converge.
-/

namespace SurfaceEmbedding.Jets

open Set Topology Manifold Filter
open scoped Manifold ContDiff

section General

/-- A property that holds near each point of a compact set, for a filter of parameters. -/
theorem eventually_forall_compact {τ X : Type*} [TopologicalSpace X] {l : Filter τ} {K : Set X}
    (hK : IsCompact K) {P : τ → X → Prop} (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, P z.1 z.2) :
    ∀ᶠ r in l, ∀ x ∈ K, P r x := by
  refine hK.induction_on (p := fun S => ∀ᶠ r in l, ∀ x ∈ S, P r x) (by simp)
    (fun s t hst ht => ht.mono fun r hr x hx => hr x (hst hx))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with r h1 h2 x hx
      exact hx.elim (h1 x) (h2 x))
    fun x hx => ?_
  obtain ⟨p1, h1, p2, h2, h3⟩ := eventually_prod_iff.1 (h x hx)
  exact ⟨{y | p2 y}, mem_nhdsWithin_of_mem_nhds h2, h1.mono fun r hr y hy => h3 hr hy⟩

theorem tendsto_apply {τ V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {l : Filter τ} {L : τ → V →L[ℝ] W} {L₀ : V →L[ℝ] W} {v : τ → V} {v₀ : V}
    (h : Tendsto L l (𝓝 L₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun z => L z (v z)) l (𝓝 (L₀ v₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (L₀, v₀)).comp (h.prodMk_nhds hv)

theorem tendsto_clm_comp {τ U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter τ}
    {L : τ → V →L[ℝ] W} {L₀ : V →L[ℝ] W} {A : τ → U →L[ℝ] V} {A₀ : U →L[ℝ] V}
    (h : Tendsto L l (𝓝 L₀)) (hA : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun z => (L z).comp (A z)) l (𝓝 (L₀.comp A₀)) :=
  (isBoundedBilinearMap_comp.continuous.tendsto (L₀, A₀)).comp (h.prodMk_nhds hA)

/-- The norm of a linear map on the plane is at most the sum of the norms of its columns. -/
theorem opNorm_le_columns {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E 2 →L[ℝ] W) :
    ‖L‖ ≤ ‖L (e 0)‖ + ‖L (e 1)‖ := by
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  have e0 : ‖v 0‖ ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have e1 : ‖v 1‖ ≤ ‖v‖ := PiLp.norm_apply_le v 1
  calc ‖L v‖ = ‖v 0 • L (e 0) + v 1 • L (e 1)‖ := by
        conv_lhs => rw [eq_e_add_e v, map_add, map_smul, map_smul]
    _ ≤ ‖v 0‖ * ‖L (e 0)‖ + ‖v 1‖ * ‖L (e 1)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul]
    _ ≤ ‖v‖ * ‖L (e 0)‖ + ‖v‖ * ‖L (e 1)‖ := by gcongr
    _ = _ := by ring

/-- A linear map on the plane is determined by the basis, also in the limit. -/
theorem tendsto_clm_of_basis {τ W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter τ}
    {L : τ → E 2 →L[ℝ] W} {L₀ : E 2 →L[ℝ] W}
    (h : ∀ i, Tendsto (fun z => L z (e i)) l (𝓝 (L₀ (e i)))) : Tendsto L l (𝓝 L₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 (h 0)).add
    (tendsto_iff_norm_sub_tendsto_zero.1 (h 1))
  rw [add_zero] at h1
  exact squeeze_zero (fun z => norm_nonneg _) (fun z => opNorm_le_columns (L z - L₀)) h1

theorem isBoundedUnder_add {τ : Type*} {l : Filter τ} {f g h : τ → ℝ}
    (hf : IsBoundedUnder (· ≤ ·) l f) (hg : IsBoundedUnder (· ≤ ·) l g) (hh : ∀ z, h z ≤ f z + g z) :
    IsBoundedUnder (· ≤ ·) l h := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  rw [eventually_map] at ha hb
  exact ⟨a + b, eventually_map.2 (by
    filter_upwards [ha, hb] with z h1 h2 using (hh z).trans (add_le_add h1 h2))⟩

/-- A family of bilinear maps on the plane is bounded if it is bounded on all pairs of vectors. -/
theorem isBoundedUnder_bilin {τ W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter τ}
    {B : τ → E 2 →L[ℝ] E 2 →L[ℝ] W}
    (h : ∀ v w, IsBoundedUnder (· ≤ ·) l fun z => ‖B z v w‖) :
    IsBoundedUnder (· ≤ ·) l fun z => ‖B z‖ :=
  isBoundedUnder_add
    (isBoundedUnder_add (h (e 0) (e 0)) (h (e 0) (e 1)) fun z => opNorm_le_columns (B z (e 0)))
    (isBoundedUnder_add (h (e 1) (e 0)) (h (e 1) (e 1)) fun z => opNorm_le_columns (B z (e 1)))
    fun z => opNorm_le_columns (B z)

/-- The product of a small vector and a bounded vector is small. -/
theorem tendsto_inner_zero {τ : Type*} {n : ℕ} {l : Filter τ} {f g : τ → E n}
    (hf : Tendsto f l (𝓝 0)) (hg : IsBoundedUnder (· ≤ ·) l fun z => ‖g z‖) :
    Tendsto (fun z => inner ℝ (f z) (g z)) l (𝓝 0) := by
  have h1 : Tendsto (fun z => ‖f z‖ * ‖g z‖) l (𝓝 0) := by
    refine Tendsto.zero_mul_isBoundedUnder_le (tendsto_zero_iff_norm_tendsto_zero.1 hf) ?_
    simpa [Function.comp_def] using hg
  exact squeeze_zero_norm (fun z => norm_inner_le_norm _ _) h1

end General

section Change

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

theorem contDiffAt_jac {ψ : E 2 → E 2} {y : E 2} (h : ContDiffAt ℝ ∞ ψ y) (a i : Fin 2) :
    ContDiffAt ℝ ∞ (fun z => jac ψ z a i) y :=
  (EuclideanSpace.proj (𝕜 := ℝ) a : E 2 →L[ℝ] ℝ).contDiff.contDiffAt.comp y
    ((contDiffAt_fderiv h).clm_apply contDiffAt_const)

/-- The matrix of a tensor in a second chart. -/
theorem tenMat_change_sum (T : Ten M) {φ χ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    {y : E 2} (hy : y ∈ χ.target) (hy' : χ.symm y ∈ φ.source) (i j : Fin 2) :
    tenMat T χ y i j = ∑ a, ∑ b, jac (φ ∘ χ.symm) y a i * jac (φ ∘ χ.symm) y b j *
      tenMat T φ ((φ ∘ χ.symm) y) a b := by
  rw [tenMat_change T hφ hχ hy hy']
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Function.comp_apply]
  ring

/-- The derivative of the matrix of a tensor in a second chart. -/
theorem fderiv_tenMat_change {T : Ten M} (hT : IsSmoothSym T) {φ χ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    {y : E 2} (hy : y ∈ χ.target) (hy' : χ.symm y ∈ φ.source) (i j : Fin 2) :
    fderiv ℝ (fun z => tenMat T χ z i j) y = ∑ a, ∑ b,
      ((jac (φ ∘ χ.symm) y a i * jac (φ ∘ χ.symm) y b j) •
          (fderiv ℝ (fun x => tenMat T φ x a b) ((φ ∘ χ.symm) y)).comp (fderiv ℝ (φ ∘ χ.symm) y) +
        tenMat T φ ((φ ∘ χ.symm) y) a b •
          fderiv ℝ (fun z => jac (φ ∘ χ.symm) z a i * jac (φ ∘ χ.symm) z b j) y) := by
  have hτ := contDiffAt_chart_change hφ hχ hy hy'
  have h1 : (fun z => tenMat T χ z i j) =ᶠ[𝓝 y] fun z => ∑ a, ∑ b,
      jac (φ ∘ χ.symm) z a i * jac (φ ∘ χ.symm) z b j * tenMat T φ ((φ ∘ χ.symm) z) a b := by
    filter_upwards [χ.open_target.mem_nhds hy,
      (χ.continuousAt_symm hy).eventually (φ.open_source.mem_nhds hy')] with z hz hz'
    exact tenMat_change_sum T hφ hχ hz hz' i j
  have hc : ∀ a b, DifferentiableAt ℝ
      (fun z => jac (φ ∘ χ.symm) z a i * jac (φ ∘ χ.symm) z b j) y := fun a b =>
    ((contDiffAt_jac hτ a i).mul (contDiffAt_jac hτ b j)).differentiableAt (by simp)
  have hm : ∀ a b, DifferentiableAt ℝ (fun x => tenMat T φ x a b) ((φ ∘ χ.symm) y) := fun a b =>
    ((hT.2 φ hφ a b).contDiffAt (φ.open_target.mem_nhds (φ.map_source hy'))).differentiableAt
      (by simp)
  have hd : DifferentiableAt ℝ (φ ∘ χ.symm) y := hτ.differentiableAt (by simp)
  have hg : ∀ a b, HasFDerivAt (fun z => tenMat T φ ((φ ∘ χ.symm) z) a b)
      ((fderiv ℝ (fun x => tenMat T φ x a b) ((φ ∘ χ.symm) y)).comp (fderiv ℝ (φ ∘ χ.symm) y)) y :=
    fun a b => (hm a b).hasFDerivAt.comp y hd.hasFDerivAt
  rw [h1.fderiv_eq]
  refine HasFDerivAt.fderiv ?_
  refine HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ => ?_
  exact (hc a b).hasFDerivAt.mul (hg a b)

omit [IsManifold (𝓡 2) ∞ M] in
theorem gam_congr {n : ℕ} {F F' : M → E n} {p : M} (h : F =ᶠ[𝓝 p] F') : gam F p = gam F' p := by
  have h0 : dmap F p = dmap F' p := h.mfderiv_eq
  simp only [gam, h0]
  rfl

end Change

/-- A family of changes of `F` with support in a compact set `K` of a chart. The values, the first
derivatives, and the products of the second derivatives with the tangent vectors converge to those
of `F`. The second derivatives are bounded. -/
structure Fam {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {τ : Type*} (l : Filter τ)
    (F : M → E 4) (ψ : OpenPartialHomeomorph M (E 2)) (K : Set (E 2)) (f : τ → M → E 4) :
    Prop where
  mem : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M
  compact : IsCompact K
  subset : K ⊆ ψ.target
  smooth_base : Smooth F
  smooth : ∀ r, Smooth (f r)
  off : ∀ r, ∀ p ∉ ψ.symm '' K, f r p = F p
  tendsto_zero : ∀ x₀ ∈ ψ.target, Tendsto (fun z : τ × E 2 => f z.1 (ψ.symm z.2)) (l ×ˢ 𝓝 x₀)
    (𝓝 (F (ψ.symm x₀)))
  tendsto_one : ∀ x₀ ∈ ψ.target, Tendsto (fun z : τ × E 2 => fderiv ℝ (f z.1 ∘ ψ.symm) z.2)
    (l ×ˢ 𝓝 x₀) (𝓝 (fderiv ℝ (F ∘ ψ.symm) x₀))
  bounded_two : ∀ x₀ ∈ ψ.target, ∀ v w, IsBoundedUnder (· ≤ ·) (l ×ˢ 𝓝 x₀)
    fun z : τ × E 2 => ‖fderiv ℝ (fderiv ℝ (f z.1 ∘ ψ.symm)) z.2 v w‖
  tendsto_two : ∀ x₀ ∈ ψ.target, ∀ u v w, Tendsto (fun z : τ × E 2 =>
    inner ℝ (fderiv ℝ (F ∘ ψ.symm) z.2 u) (fderiv ℝ (fderiv ℝ (f z.1 ∘ ψ.symm)) z.2 v w))
    (l ×ˢ 𝓝 x₀) (𝓝 (inner ℝ (fderiv ℝ (F ∘ ψ.symm) x₀ u) (fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) x₀ v w)))

namespace Fam

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {τ : Type*} {l : Filter τ}
  {F : M → E 4} {ψ : OpenPartialHomeomorph M (E 2)} {K : Set (E 2)} {f : τ → M → E 4}

theorem isCompact_image (h : Fam l F ψ K f) : IsCompact (ψ.symm '' K) :=
  h.compact.image_of_continuousOn (ψ.continuousOn_symm.mono h.subset)

theorem image_subset (h : Fam l F ψ K f) : ψ.symm '' K ⊆ ψ.source := by
  rintro _ ⟨x, hx, rfl⟩
  exact ψ.map_target (h.subset hx)

theorem eventuallyEq [T2Space M] (h : Fam l F ψ K f) {p : M} (hp : p ∉ ψ.symm '' K) (r : τ) :
    f r =ᶠ[𝓝 p] F := by
  filter_upwards [h.isCompact_image.isClosed.isOpen_compl.mem_nhds hp] with q hq using h.off r q hq

variable [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
theorem contDiffAt_read (h : Fam l F ψ K f) (r : τ) {x : E 2} (hx : x ∈ ψ.target) :
    ContDiffAt ℝ ∞ (f r ∘ ψ.symm) x :=
  (contDiffOn_read (h.smooth r) h.mem).contDiffAt (ψ.open_target.mem_nhds hx)

omit [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] in
theorem eventually_target (l : Filter τ) {χ : OpenPartialHomeomorph M (E 2)} {x₀ : E 2}
    (hx : x₀ ∈ χ.target) : ∀ᶠ z : τ × E 2 in l ×ˢ 𝓝 x₀, z.2 ∈ χ.target :=
  tendsto_snd.eventually (χ.open_target.mem_nhds hx)

omit [IsManifold (𝓡 2) ∞ M] in
/-- The products of the changed tangent vectors with the changed second derivatives converge. -/
theorem tendsto_two' (h : Fam l F ψ K f) {x₀ : E 2} (hx : x₀ ∈ ψ.target) (u v w : E 2) :
    Tendsto (fun z : τ × E 2 => inner ℝ (fderiv ℝ (f z.1 ∘ ψ.symm) z.2 u)
      (fderiv ℝ (fderiv ℝ (f z.1 ∘ ψ.symm)) z.2 v w)) (l ×ˢ 𝓝 x₀)
      (𝓝 (inner ℝ (fderiv ℝ (F ∘ ψ.symm) x₀ u) (fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) x₀ v w))) := by
  have hc : ContinuousAt (fderiv ℝ (F ∘ ψ.symm)) x₀ := (contDiffAt_fderiv
    ((contDiffOn_read h.smooth_base h.mem).contDiffAt (ψ.open_target.mem_nhds hx))).continuousAt
  have h1 : Tendsto (fun z : τ × E 2 => fderiv ℝ (f z.1 ∘ ψ.symm) z.2 u -
      fderiv ℝ (F ∘ ψ.symm) z.2 u) (l ×ˢ 𝓝 x₀) (𝓝 0) := by
    have h2 := (tendsto_apply (h.tendsto_one x₀ hx) (tendsto_const_nhds (x := u))).sub
      (tendsto_apply (l := l ×ˢ 𝓝 x₀) (hc.tendsto.comp tendsto_snd) (tendsto_const_nhds (x := u)))
    rwa [sub_self] at h2
  have h3 := (tendsto_inner_zero h1 (h.bounded_two x₀ hx v w)).add (h.tendsto_two x₀ hx u v w)
  rw [zero_add] at h3
  refine h3.congr fun z => ?_
  rw [inner_sub_left, sub_add_cancel]

theorem tendsto_tenMat (h : Fam l F ψ K f) {x₀ : E 2} (hx : x₀ ∈ ψ.target) (i j : Fin 2) :
    Tendsto (fun z : τ × E 2 => tenMat (gam (f z.1)) ψ z.2 i j) (l ×ˢ 𝓝 x₀)
      (𝓝 (tenMat (gam F) ψ x₀ i j)) := by
  rw [tenMat_gam h.smooth_base h.mem hx]
  refine ((tendsto_apply (h.tendsto_one x₀ hx) (tendsto_const_nhds (x := e i))).inner
    (tendsto_apply (h.tendsto_one x₀ hx) (tendsto_const_nhds (x := e j)))).congr' ?_
  filter_upwards [eventually_target l hx] with z hz
  rw [tenMat_gam (h.smooth z.1) h.mem hz]
  rfl

theorem fderiv_tenMat {F : M → E 4} (hF : Smooth F) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    {x : E 2} (hx : x ∈ ψ.target) (i j k : Fin 2) :
    fderiv ℝ (fun y => tenMat (gam F) ψ y i j) x (e k) =
      inner ℝ (fderiv ℝ (F ∘ ψ.symm) x (e i)) (fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) x (e k) (e j)) +
      inner ℝ (fderiv ℝ (F ∘ ψ.symm) x (e j)) (fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) x (e k) (e i)) := by
  have hc := (contDiffOn_read hF hψ).contDiffAt (ψ.open_target.mem_nhds hx)
  have h1 : (fun y => tenMat (gam F) ψ y i j) =ᶠ[𝓝 x] fun y => inducedMat (F ∘ ψ.symm) y i j := by
    filter_upwards [ψ.open_target.mem_nhds hx] with y hy using tenMat_gam hF hψ hy i j
  rw [h1.fderiv_eq]
  have h2 := pd_inducedMat hc k i j
  rw [pdv_pdv hc, pdv_pdv hc, real_inner_comm (pdv j (F ∘ ψ.symm) x)] at h2
  exact h2

theorem tendsto_fderiv_tenMat (h : Fam l F ψ K f) {x₀ : E 2} (hx : x₀ ∈ ψ.target) (i j : Fin 2) :
    Tendsto (fun z : τ × E 2 => fderiv ℝ (fun y => tenMat (gam (f z.1)) ψ y i j) z.2) (l ×ˢ 𝓝 x₀)
      (𝓝 (fderiv ℝ (fun y => tenMat (gam F) ψ y i j) x₀)) := by
  refine tendsto_clm_of_basis fun k => ?_
  rw [fderiv_tenMat h.smooth_base h.mem hx]
  refine ((h.tendsto_two' hx _ _ _).add (h.tendsto_two' hx _ _ _)).congr' ?_
  filter_upwards [eventually_target l hx] with z hz
  rw [fderiv_tenMat (h.smooth z.1) h.mem hz]

omit [IsManifold (𝓡 2) ∞ M] in
/-- The change of the chart in the second factor of a product filter. -/
theorem tendsto_change (h : Fam l F ψ K f) {χ : OpenPartialHomeomorph M (E 2)}
    (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x₀ : E 2} (hx : x₀ ∈ χ.target)
    (hx' : χ.symm x₀ ∈ ψ.source) :
    Tendsto (fun z : τ × E 2 => (z.1, (ψ ∘ χ.symm) z.2)) (l ×ˢ 𝓝 x₀)
      (l ×ˢ 𝓝 ((ψ ∘ χ.symm) x₀)) :=
  tendsto_fst.prodMk ((contDiffAt_chart_change h.mem hχ hx hx').continuousAt.tendsto.comp tendsto_snd)

omit [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] in
theorem eventually_overlap (l : Filter τ) {χ : OpenPartialHomeomorph M (E 2)} {x₀ : E 2}
    (hx : x₀ ∈ χ.target) (hx' : χ.symm x₀ ∈ ψ.source) :
    ∀ᶠ z : τ × E 2 in l ×ˢ 𝓝 x₀, z.2 ∈ χ.target ∧ χ.symm z.2 ∈ ψ.source :=
  tendsto_snd.eventually ((χ.open_target.eventually_mem hx).and
    ((χ.continuousAt_symm hx).eventually (ψ.open_source.mem_nhds hx')))

omit [IsManifold (𝓡 2) ∞ M] in
/-- The change of the chart for the first derivative of a map. -/
theorem fderiv_change {F : M → E 4} (hF : Smooth F) {χ : OpenPartialHomeomorph M (E 2)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    {y : E 2} (hy : y ∈ χ.target) (hy' : χ.symm y ∈ ψ.source) : fderiv ℝ (F ∘ χ.symm) y =
      (fderiv ℝ (F ∘ ψ.symm) ((ψ ∘ χ.symm) y)).comp (fderiv ℝ (ψ ∘ χ.symm) y) := by
  have h1 : F ∘ χ.symm =ᶠ[𝓝 y] (F ∘ ψ.symm) ∘ (ψ ∘ χ.symm) := by
    filter_upwards [(χ.continuousAt_symm hy).eventually (ψ.open_source.mem_nhds hy')] with z hz
    simp [ψ.left_inv hz]
  rw [h1.fderiv_eq]
  exact fderiv_comp_plane ((contDiffOn_read hF hψ).contDiffAt
    (ψ.open_target.mem_nhds (ψ.map_source hy'))) (contDiffAt_chart_change hψ hχ hy hy')

/-- In every chart the values and first derivatives of the maps and of the metrics converge. -/
theorem tendsto_chart [T2Space M] (h : Fam l F ψ K f) {χ : OpenPartialHomeomorph M (E 2)}
    (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x₀ : E 2} (hx : x₀ ∈ χ.target) :
    Tendsto (fun z : τ × E 2 => f z.1 (χ.symm z.2)) (l ×ˢ 𝓝 x₀) (𝓝 (F (χ.symm x₀))) ∧
    Tendsto (fun z : τ × E 2 => fderiv ℝ (f z.1 ∘ χ.symm) z.2) (l ×ˢ 𝓝 x₀)
      (𝓝 (fderiv ℝ (F ∘ χ.symm) x₀)) ∧
    ∀ i j, Tendsto (fun z : τ × E 2 => tenMat (gam (f z.1)) χ z.2 i j) (l ×ˢ 𝓝 x₀)
        (𝓝 (tenMat (gam F) χ x₀ i j)) ∧
      Tendsto (fun z : τ × E 2 => fderiv ℝ (fun y => tenMat (gam (f z.1)) χ y i j) z.2) (l ×ˢ 𝓝 x₀)
        (𝓝 (fderiv ℝ (fun y => tenMat (gam F) χ y i j) x₀)) := by
  by_cases hx' : χ.symm x₀ ∈ ψ.source
  · have ht : (ψ ∘ χ.symm) x₀ ∈ ψ.target := ψ.map_source hx'
    have hch := h.tendsto_change hχ hx hx'
    have hτ := contDiffAt_chart_change h.mem hχ hx hx'
    have hev := eventually_overlap (ψ := ψ) l hx hx'
    have hdτ : Tendsto (fun z : τ × E 2 => fderiv ℝ (ψ ∘ χ.symm) z.2) (l ×ˢ 𝓝 x₀)
        (𝓝 (fderiv ℝ (ψ ∘ χ.symm) x₀)) := (contDiffAt_fderiv hτ).continuousAt.tendsto.comp tendsto_snd
    refine ⟨?_, ?_, fun i j => ⟨?_, ?_⟩⟩
    · have h1 := (h.tendsto_zero _ ht).comp hch
      simp only [Function.comp_apply, ψ.left_inv hx'] at h1
      refine h1.congr' ?_
      filter_upwards [hev] with z hz
      simp [ψ.left_inv hz.2]
    · rw [fderiv_change h.smooth_base h.mem hχ hx hx']
      refine (tendsto_clm_comp ((h.tendsto_one _ ht).comp hch) hdτ).congr' ?_
      filter_upwards [hev] with z hz
      rw [fderiv_change (h.smooth z.1) h.mem hχ hz.1 hz.2]
      rfl
    · rw [tenMat_change_sum _ h.mem hχ hx hx']
      have hJ : ∀ a i, Tendsto (fun z : τ × E 2 => jac (ψ ∘ χ.symm) z.2 a i) (l ×ˢ 𝓝 x₀)
          (𝓝 (jac (ψ ∘ χ.symm) x₀ a i)) := fun a i =>
        (contDiffAt_jac hτ a i).continuousAt.tendsto.comp tendsto_snd
      have h1 := tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ =>
        ((hJ a i).mul (hJ b j)).mul ((h.tendsto_tenMat ht a b).comp hch)
      refine h1.congr' ?_
      filter_upwards [hev] with z hz
      rw [tenMat_change_sum _ h.mem hχ hz.1 hz.2]
      rfl
    · rw [fderiv_tenMat_change (isSmoothSym_gam h.smooth_base) h.mem hχ hx hx']
      have hJ : ∀ a b, ContDiffAt ℝ ∞
          (fun y => jac (ψ ∘ χ.symm) y a i * jac (ψ ∘ χ.symm) y b j) x₀ := fun a b =>
        (contDiffAt_jac hτ a i).mul (contDiffAt_jac hτ b j)
      have hJ1 : ∀ a b, Tendsto (fun z : τ × E 2 =>
          jac (ψ ∘ χ.symm) z.2 a i * jac (ψ ∘ χ.symm) z.2 b j) (l ×ˢ 𝓝 x₀)
          (𝓝 (jac (ψ ∘ χ.symm) x₀ a i * jac (ψ ∘ χ.symm) x₀ b j)) := fun a b =>
        (hJ a b).continuousAt.tendsto.comp tendsto_snd
      have hJ2 : ∀ a b, Tendsto (fun z : τ × E 2 => fderiv ℝ (fun y =>
          jac (ψ ∘ χ.symm) y a i * jac (ψ ∘ χ.symm) y b j) z.2) (l ×ˢ 𝓝 x₀)
          (𝓝 (fderiv ℝ (fun y => jac (ψ ∘ χ.symm) y a i * jac (ψ ∘ χ.symm) y b j) x₀)) := fun a b =>
        ((hJ a b).fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp tendsto_snd
      have h1 := tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ =>
        ((hJ1 a b).smul (tendsto_clm_comp ((h.tendsto_fderiv_tenMat ht a b).comp hch) hdτ)).add
          (((h.tendsto_tenMat ht a b).comp hch).smul (hJ2 a b))
      refine h1.congr' ?_
      filter_upwards [hev] with z hz
      rw [fderiv_tenMat_change (isSmoothSym_gam (h.smooth z.1)) h.mem hχ hz.1 hz.2]
      rfl
  · have hp : χ.symm x₀ ∉ ψ.symm '' K := fun h1 => hx' (h.image_subset h1)
    have hO : ∀ᶠ y in 𝓝 x₀, y ∈ χ.target ∧ χ.symm y ∉ ψ.symm '' K :=
      (χ.open_target.eventually_mem hx).and ((χ.continuousAt_symm hx).eventually
        (h.isCompact_image.isClosed.isOpen_compl.mem_nhds hp))
    have hev : ∀ᶠ z : τ × E 2 in l ×ˢ 𝓝 x₀, ∀ᶠ y in 𝓝 z.2, y ∈ χ.target ∧ χ.symm y ∉ ψ.symm '' K :=
      tendsto_snd.eventually hO.eventually_nhds
    have hG : ContDiffAt ℝ ∞ (F ∘ χ.symm) x₀ :=
      (contDiffOn_read h.smooth_base hχ).contDiffAt (χ.open_target.mem_nhds hx)
    have hT : ∀ i j, ContDiffAt ℝ ∞ (fun y => tenMat (gam F) χ y i j) x₀ := fun i j =>
      ((isSmoothSym_gam h.smooth_base).2 χ hχ i j).contDiffAt (χ.open_target.mem_nhds hx)
    have hten : ∀ r y, χ.symm y ∉ ψ.symm '' K → tenMat (gam (f r)) χ y = tenMat (gam F) χ y := by
      intro r y hy
      ext i j
      rw [tenMat_apply, tenMat_apply, gam_congr (h.eventuallyEq hy r)]
    refine ⟨?_, ?_, fun i j => ⟨?_, ?_⟩⟩
    · refine (hG.continuousAt.tendsto.comp tendsto_snd).congr' ?_
      filter_upwards [hev] with z hz
      exact (h.off z.1 _ hz.self_of_nhds.2).symm
    · refine ((contDiffAt_fderiv hG).continuousAt.tendsto.comp tendsto_snd).congr' ?_
      filter_upwards [hev] with z hz
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hz] with y hy using (h.off z.1 _ hy.2).symm
    · refine ((hT i j).continuousAt.tendsto.comp tendsto_snd).congr' ?_
      filter_upwards [hev] with z hz
      simp only [Function.comp_apply, hten z.1 z.2 hz.self_of_nhds.2]
    · refine (((hT i j).fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp
        tendsto_snd).congr' ?_
      filter_upwards [hev] with z hz
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hz] with y hy
      rw [hten z.1 y hy.2]

omit [IsManifold (𝓡 2) ∞ M] in
/-- A condition on the compact sets of a net holds for small parameters if it holds near each point
and holds off a compact set. -/
theorem eventually_net {κ : Type*} (N : Net M κ) {C : Set M} (hC : IsCompact C)
    {P : τ → κ → E 2 → Prop} (h1 : ∀ k, ∀ x ∈ N.K k, ∀ᶠ z in l ×ˢ 𝓝 x, P z.1 k z.2)
    (h2 : ∀ k, ∀ x ∈ N.K k, (N.chart k).symm x ∉ C → ∀ r, P r k x) :
    ∀ᶠ r in l, ∀ k, ∀ x ∈ N.K k, P r k x := by
  have hfin := N.locallyFinite.finite_nonempty_inter_compact hC
  have h3 : ∀ᶠ r in l, ∀ k ∈ {k | ((N.chart k).symm '' N.K k ∩ C).Nonempty}, ∀ x ∈ N.K k, P r k x :=
    (eventually_all_finite hfin).2 fun k _ => eventually_forall_compact (N.isCompact_K k) (h1 k)
  filter_upwards [h3] with r hr k x hx
  by_cases hxC : (N.chart k).symm x ∈ C
  · exact hr k ⟨_, ⟨x, hx, rfl⟩, hxC⟩ x hx
  · exact h2 k x hx hxC r

omit [IsManifold (𝓡 2) ∞ M] in
theorem fderiv_eq_off [T2Space M] (h : Fam l F ψ K f) {χ : OpenPartialHomeomorph M (E 2)} {x : E 2}
    (hx : x ∈ χ.target) (hp : χ.symm x ∉ ψ.symm '' K) (r : τ) :
    fderiv ℝ (f r ∘ χ.symm) x = fderiv ℝ (F ∘ χ.symm) x :=
  Filter.EventuallyEq.fderiv_eq ((χ.continuousAt_symm hx).eventually (h.eventuallyEq hp r))

theorem eventually_norm_sub_lt {W : Type*} [NormedAddCommGroup W] {X : Type*} [TopologicalSpace X]
    {f : τ × X → W} {g : X → W} {x : X} {a : W} {b : ℝ} (hf : Tendsto f (l ×ˢ 𝓝 x) (𝓝 a))
    (hg : ContinuousAt g x) (h : ‖a - g x‖ < b) : ∀ᶠ z in l ×ˢ 𝓝 x, ‖f z - g z.2‖ < b :=
  (hf.sub (hg.tendsto.comp tendsto_snd)).norm.eventually_lt_const h

/-- Closeness in the fine `C¹` topology persists for small parameters. -/
theorem eventually_close [T2Space M] (h : Fam l F ψ K f) {κ : Type*} (N : Net M κ) {F₀ : M → E 4}
    (h0 : Smooth F₀) (hc : N.Close F₀ F) : ∀ᶠ r in l, N.Close F₀ (f r) := by
  refine eventually_net N h.isCompact_image (fun k x hx => ?_) fun k x hx hp r => ?_
  · have hxt := N.K_subset k hx
    obtain ⟨h1, h2, -⟩ := h.tendsto_chart (N.chart_mem k) hxt
    have hG : ContDiffAt ℝ ∞ (F₀ ∘ (N.chart k).symm) x :=
      (contDiffOn_read h0 (N.chart_mem k)).contDiffAt ((N.chart k).open_target.mem_nhds hxt)
    exact (eventually_norm_sub_lt h1 (g := F₀ ∘ (N.chart k).symm) hG.continuousAt (hc k x hx).1).and
      (eventually_norm_sub_lt h2 (contDiffAt_fderiv hG).continuousAt (hc k x hx).2)
  · rw [h.off r _ hp, h.fderiv_eq_off (N.K_subset k hx) hp]
    exact hc k x hx

/-- Closeness of the metrics in the fine `C¹` topology persists for small parameters. -/
theorem eventually_tenClose [T2Space M] (h : Fam l F ψ K f) (β : FineBound M) {F₀ : M → E 4}
    (h0 : Smooth F₀) (hc : β.TenClose (gam F₀) (gam F)) :
    ∀ᶠ r in l, β.TenClose (gam F₀) (gam (f r)) := by
  refine eventually_net (ofFine β) h.isCompact_image (P := fun r k x => ∀ i j,
    |tenMat (gam (f r)) (β.chart k) x i j - tenMat (gam F₀) (β.chart k) x i j| < β.bound k ∧
    ‖fderiv ℝ (fun y => tenMat (gam (f r)) (β.chart k) y i j) x -
      fderiv ℝ (fun y => tenMat (gam F₀) (β.chart k) y i j) x‖ < β.bound k)
    (fun k x hx => ?_) fun k x hx hp r i j => ?_
  · have hxt := β.K_subset k hx
    obtain ⟨-, -, h1⟩ := h.tendsto_chart (β.chart_mem k) hxt
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have hG : ContDiffAt ℝ ∞ (fun y => tenMat (gam F₀) (β.chart k) y i j) x :=
      ((isSmoothSym_gam h0).2 _ (β.chart_mem k) i j).contDiffAt
        ((β.chart k).open_target.mem_nhds hxt)
    exact (eventually_norm_sub_lt (h1 i j).1 hG.continuousAt (hc k x hx i j).1).and
      (eventually_norm_sub_lt (h1 i j).2 (hG.fderiv_right (m := ∞) (by simp)).continuousAt
        (hc k x hx i j).2)
  · have h1 := (β.chart k).continuousAt_symm (β.K_subset k hx)
    have h2 : (fun y => tenMat (gam (f r)) (β.chart k) y i j) =ᶠ[𝓝 x]
        fun y => tenMat (gam F) (β.chart k) y i j := by
      filter_upwards [h1.eventually (h.eventuallyEq hp r).eventuallyEq_nhds] with y hy
      rw [tenMat_apply, tenMat_apply, gam_congr hy]
    rw [h2.fderiv_eq, h2.eq_of_nhds]
    exact hc k x hx i j

end Fam

end SurfaceEmbedding.Jets
