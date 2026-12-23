-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.OpenStep.Normal
public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Hessian

@[expose] public section

/-!
# Limits of the second form and of the conditions on the disks

Let `G_z → F` with two derivatives near a point. Then the second forms, the transported normals and the
metrics with their first derivatives converge there, jointly in `z` and the point. All strict conditions
that hold for `F` at the point hold for `G_z` at the nearby points for small `z`.
-/

namespace SurfaceEmbedding.OpenStep

open Set Topology Manifold Filter
open scoped Manifold ContDiff

/-- A property that holds near each point of a compact set for small `z` holds on the whole set for
small `z`. -/
theorem eventually_forall_compact {X : Type*} [TopologicalSpace X] {l : Filter ℝ} {K : Set X}
    (hK : IsCompact K) {Q : ℝ → X → Prop} (h : ∀ x ∈ K, ∀ᶠ w in l ×ˢ 𝓝 x, Q w.1 w.2) :
    ∀ᶠ z in l, ∀ x ∈ K, Q z x := by
  refine hK.induction_on (p := fun T => ∀ᶠ z in l, ∀ x ∈ T, Q z x) (by simp)
    (fun s t hst ht => ht.mono fun z hz y hy => hz y (hst hy))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with z h1 h2 y hy
      exact hy.elim (h1 y) (h2 y)) fun x hx => ?_
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.1 (h x hx)
  exact ⟨{y | pb y}, mem_nhdsWithin_of_mem_nhds hpb, hpa.mono fun z hz y hy => hab hz hy⟩

section Operators

variable {ι V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {l : Filter ι}

theorem tendsto_apply {A : ι → V →L[ℝ] W} {v : ι → V} {A₀ : V →L[ℝ] W} {v₀ : V}
    (hA : Tendsto A l (𝓝 A₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i => A i (v i)) l (𝓝 (A₀ v₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := W)).continuous.tendsto (A₀, v₀)).comp
    (hA.prodMk_nhds hv)

theorem tendsto_comp {A : ι → W →L[ℝ] Z} {B : ι → V →L[ℝ] W} {A₀ : W →L[ℝ] Z} {B₀ : V →L[ℝ] W}
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun i => (A i).comp (B i)) l (𝓝 (A₀.comp B₀)) :=
  ((isBoundedBilinearMap_comp (𝕜 := ℝ) (E := V) (F := W) (G := Z)).continuous.tendsto (A₀, B₀)).comp
    (hA.prodMk_nhds hB)

omit [NormedSpace ℝ V] in
/-- A family close in norm to a convergent family converges. -/
theorem tendsto_of_norm_sub {f g : ι → V} {v : V} (h : Tendsto (fun i => ‖f i - g i‖) l (𝓝 0))
    (hg : Tendsto g l (𝓝 v)) : Tendsto f l (𝓝 v) := by
  have h1 := (tendsto_zero_iff_norm_tendsto_zero.2 h).add hg
  simpa using h1

end Operators

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

theorem tendstoCq_self {n : ℕ} (q : ℕ) (F : M → E n) (T : Set M) : TendstoCq q (fun _ => F) F T := by
  intro φ _ K _ _ k _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine Eventually.of_forall fun z x _ => ?_
  have h1 : (fun y => F (φ.symm y) - F (φ.symm y)) = fun _ => (0 : E n) := by
    funext y
    exact sub_self _
  rw [h1, iteratedFDeriv_fun_zero]
  simpa using hε

section Read

variable {G : ℝ → M → E 4} {F : M → E 4} {T : Set M} {ψ : OpenPartialHomeomorph M (E 2)}

/-- The first and second derivatives in a chart converge, jointly in the parameter and the point. -/
theorem tendsto_read (hG : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G z)) (hF : Smooth F)
    (h : TendstoCq 2 G F T) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x₀ : E 2}
    (hx₀ : x₀ ∈ ψ.target) (hT : T ∈ 𝓝 (ψ.symm x₀)) :
    Tendsto (fun w : ℝ × E 2 => fderiv ℝ (G w.1 ∘ ψ.symm) w.2) (𝓝[>] 0 ×ˢ 𝓝 x₀)
        (𝓝 (fderiv ℝ (F ∘ ψ.symm) x₀)) ∧
      Tendsto (fun w : ℝ × E 2 => fderiv ℝ (fderiv ℝ (G w.1 ∘ ψ.symm)) w.2) (𝓝[>] 0 ×ˢ 𝓝 x₀)
        (𝓝 (fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) x₀)) := by
  have hB : ψ.target ∩ ψ.symm ⁻¹' T ∈ 𝓝 x₀ :=
    inter_mem (ψ.open_target.mem_nhds hx₀) ((ψ.continuousAt_symm hx₀).preimage_mem_nhds hT)
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hB
  have key : ∀ k ≤ 2, Tendsto (fun w : ℝ × E 2 =>
      ‖iteratedFDeriv ℝ k (fun y => G w.1 (ψ.symm y) - F (ψ.symm y)) w.2‖) (𝓝[>] 0 ×ˢ 𝓝 x₀)
      (𝓝 0) := by
    intro k hk
    have h1 := Metric.tendstoUniformlyOn_iff.mp
      (h ψ hψ _ (hrt.trans inter_subset_left) (isCompact_closedBall _ _) k hk)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hball : ∀ᶠ x in 𝓝 x₀, x ∈ Metric.closedBall x₀ r := Metric.closedBall_mem_nhds x₀ hr
    filter_upwards [(h1 ε hε).prod_mk hball] with w hw
    have h3 := hw.1 w.2 ⟨hw.2, (hrt hw.2).2⟩
    simpa using h3
  have hGw : ∀ᶠ w : ℝ × E 2 in 𝓝[>] 0 ×ˢ 𝓝 x₀, Smooth (G w.1) ∧ w.2 ∈ ψ.target :=
    hG.prod_mk (ψ.open_target.mem_nhds hx₀)
  have hsub : ∀ z, Smooth (G z) → ∀ x ∈ ψ.target,
      fderiv ℝ (fun y => G z (ψ.symm y) - F (ψ.symm y)) x =
        fderiv ℝ (G z ∘ ψ.symm) x - fderiv ℝ (F ∘ ψ.symm) x := fun z hz x hx =>
    fderiv_fun_sub (Oblique.differentiableAt_read hz hψ hx) (Oblique.differentiableAt_read hF hψ hx)
  have hFc : ContDiffAt ℝ ∞ (F ∘ ψ.symm) x₀ :=
    (contDiffOn_read hF hψ).contDiffAt (ψ.open_target.mem_nhds hx₀)
  constructor
  · have e1 : Tendsto (fun w : ℝ × E 2 => ‖fderiv ℝ (G w.1 ∘ ψ.symm) w.2 -
        fderiv ℝ (F ∘ ψ.symm) w.2‖) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 0) := by
      refine (key 1 one_le_two).congr' ?_
      filter_upwards [hGw] with w hw
      rw [norm_iteratedFDeriv_one, hsub _ hw.1 _ hw.2]
    have c1 : Tendsto (fun w : ℝ × E 2 => fderiv ℝ (F ∘ ψ.symm) w.2) (𝓝[>] 0 ×ˢ 𝓝 x₀)
        (𝓝 (fderiv ℝ (F ∘ ψ.symm) x₀)) :=
      (contDiffAt_fderiv hFc).continuousAt.tendsto.comp tendsto_snd
    exact tendsto_of_norm_sub e1 c1
  · have e1 : Tendsto (fun w : ℝ × E 2 => ‖fderiv ℝ (fderiv ℝ (G w.1 ∘ ψ.symm)) w.2 -
        fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) w.2‖) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 0) := by
      refine (key 2 le_rfl).congr' ?_
      filter_upwards [hGw] with w hw
      have h2 : fderiv ℝ (fun y => G w.1 (ψ.symm y) - F (ψ.symm y)) =ᶠ[𝓝 w.2]
          fun x => fderiv ℝ (G w.1 ∘ ψ.symm) x - fderiv ℝ (F ∘ ψ.symm) x := by
        filter_upwards [ψ.open_target.mem_nhds hw.2] with x hx using hsub _ hw.1 _ hx
      have h3 : ∀ {H : M → E 4}, Smooth H → DifferentiableAt ℝ (fderiv ℝ (H ∘ ψ.symm)) w.2 :=
        fun hH => (contDiffAt_fderiv ((contDiffOn_read hH hψ).contDiffAt
          (ψ.open_target.mem_nhds hw.2))).differentiableAt (by simp)
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, h2.fderiv_eq,
        fderiv_fun_sub (h3 hw.1) (h3 hF)]
    have c1 : Tendsto (fun w : ℝ × E 2 => fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) w.2) (𝓝[>] 0 ×ˢ 𝓝 x₀)
        (𝓝 (fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) x₀)) :=
      ((contDiffAt_fderiv hFc).fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp
        tendsto_snd
    refine tendsto_of_norm_sub (V := E 2 →L[ℝ] E 2 →L[ℝ] E 4)
      (f := fun w : ℝ × E 2 => fderiv ℝ (fderiv ℝ (G w.1 ∘ ψ.symm)) w.2)
      (g := fun w : ℝ × E 2 => fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) w.2) ?_ c1
    exact e1

/-- The same limits at the points of the surface. -/
theorem tendsto_read_point (hG : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G z)) (hF : Smooth F)
    (h : TendstoCq 2 G F T) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p₀ : M}
    (hp₀ : p₀ ∈ ψ.source) (hT : T ∈ 𝓝 p₀) :
    Tendsto (fun w : ℝ × M => fderiv ℝ (G w.1 ∘ ψ.symm) (ψ w.2)) (𝓝[>] 0 ×ˢ 𝓝 p₀)
        (𝓝 (fderiv ℝ (F ∘ ψ.symm) (ψ p₀))) ∧
      Tendsto (fun w : ℝ × M => fderiv ℝ (fderiv ℝ (G w.1 ∘ ψ.symm)) (ψ w.2)) (𝓝[>] 0 ×ˢ 𝓝 p₀)
        (𝓝 (fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) (ψ p₀))) := by
  obtain ⟨h1, h2⟩ := tendsto_read hG hF h hψ (ψ.map_source hp₀) (by rwa [ψ.left_inv hp₀])
  have h3 : Tendsto (fun w : ℝ × M => (w.1, ψ w.2)) (𝓝[>] 0 ×ˢ 𝓝 p₀) (𝓝[>] 0 ×ˢ 𝓝 (ψ p₀)) :=
    tendsto_fst.prodMk ((ψ.continuousAt hp₀).tendsto.comp tendsto_snd)
  exact ⟨h1.comp h3, h2.comp h3⟩

end Read

section Metric

variable {G : ℝ → M → E 4} {F : M → E 4} {T : Set M} {ψ : OpenPartialHomeomorph M (E 2)}

/-- The derivative of an entry of the induced metric in terms of the first and second derivatives. -/
noncomputable def entryDeriv (i k : Fin 2) (A : E 2 →L[ℝ] E 4) (B : E 2 →L[ℝ] E 2 →L[ℝ] E 4) :
    E 2 →L[ℝ] ℝ :=
  (innerSL ℝ (A (e i))).comp ((ContinuousLinearMap.apply ℝ (E 4) (e k)).comp B) +
    (innerSL ℝ (A (e k))).comp ((ContinuousLinearMap.apply ℝ (E 4) (e i)).comp B)

theorem tenMat_gam_eq (hF : Smooth F) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ ψ.target) (i k : Fin 2) :
    tenMat (gam F) ψ x i k =
      inner ℝ (fderiv ℝ (F ∘ ψ.symm) x (e i)) (fderiv ℝ (F ∘ ψ.symm) x (e k)) :=
  Oblique.tenMat_gam hF hψ hx i k

theorem fderiv_tenMat_gam (hF : Smooth F) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ ψ.target) (i k : Fin 2) :
    fderiv ℝ (fun y => tenMat (gam F) ψ y i k) x =
      entryDeriv i k (fderiv ℝ (F ∘ ψ.symm) x) (fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) x) := by
  have h1 : (fun y => tenMat (gam F) ψ y i k) =ᶠ[𝓝 x] fun y =>
      inner ℝ (pdv i (F ∘ ψ.symm) y) (pdv k (F ∘ ψ.symm) y) := by
    filter_upwards [ψ.open_target.mem_nhds hx] with y hy using tenMat_gam_eq hF hψ hy i k
  have hFc : ContDiffAt ℝ ∞ (F ∘ ψ.symm) x :=
    (contDiffOn_read hF hψ).contDiffAt (ψ.open_target.mem_nhds hx)
  have h2 : DifferentiableAt ℝ (fderiv ℝ (F ∘ ψ.symm)) x :=
    (contDiffAt_fderiv hFc).differentiableAt (by simp)
  have h3 : ∀ (l : Fin 2) (v : E 2), fderiv ℝ (pdv l (F ∘ ψ.symm)) x v =
      fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) x v (e l) := by
    intro l v
    change fderiv ℝ (fun y => fderiv ℝ (F ∘ ψ.symm) y (e l)) x v = _
    rw [fderiv_clm_apply h2 (differentiableAt_const (e l))]
    simp
  rw [h1.fderiv_eq]
  ext v
  rw [fderiv_inner_apply ℝ (differentiableAt_pdv hFc i) (differentiableAt_pdv hFc k), h3, h3]
  simp only [entryDeriv, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.apply_apply]
  rw [real_inner_comm (pdv k (F ∘ ψ.symm) x)]
  rfl

theorem tendsto_metric (hG : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G z)) (hF : Smooth F)
    (h : TendstoCq 2 G F T) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x₀ : E 2}
    (hx₀ : x₀ ∈ ψ.target) (hT : T ∈ 𝓝 (ψ.symm x₀)) (i k : Fin 2) :
    Tendsto (fun w : ℝ × E 2 => tenMat (gam (G w.1)) ψ w.2 i k) (𝓝[>] 0 ×ˢ 𝓝 x₀)
        (𝓝 (tenMat (gam F) ψ x₀ i k)) ∧
      Tendsto (fun w : ℝ × E 2 => fderiv ℝ (fun y => tenMat (gam (G w.1)) ψ y i k) w.2)
        (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 (fderiv ℝ (fun y => tenMat (gam F) ψ y i k) x₀)) := by
  obtain ⟨h1, h2⟩ := tendsto_read hG hF h hψ hx₀ hT
  have hGw : ∀ᶠ w : ℝ × E 2 in 𝓝[>] 0 ×ˢ 𝓝 x₀, Smooth (G w.1) ∧ w.2 ∈ ψ.target :=
    hG.prod_mk (ψ.open_target.mem_nhds hx₀)
  have h3 : ∀ l, Tendsto (fun w : ℝ × E 2 => fderiv ℝ (G w.1 ∘ ψ.symm) w.2 (e l)) (𝓝[>] 0 ×ˢ 𝓝 x₀)
      (𝓝 (fderiv ℝ (F ∘ ψ.symm) x₀ (e l))) := fun l => tendsto_apply h1 tendsto_const_nhds
  constructor
  · rw [tenMat_gam_eq hF hψ hx₀]
    refine ((h3 i).inner (h3 k)).congr' ?_
    filter_upwards [hGw] with w hw using (tenMat_gam_eq hw.1 hψ hw.2 i k).symm
  · rw [fderiv_tenMat_gam hF hψ hx₀]
    have h4 : Tendsto (fun w : ℝ × E 2 => entryDeriv i k (fderiv ℝ (G w.1 ∘ ψ.symm) w.2)
        (fderiv ℝ (fderiv ℝ (G w.1 ∘ ψ.symm)) w.2)) (𝓝[>] 0 ×ˢ 𝓝 x₀)
        (𝓝 (entryDeriv i k (fderiv ℝ (F ∘ ψ.symm) x₀) (fderiv ℝ (fderiv ℝ (F ∘ ψ.symm)) x₀))) := by
      have h5 : ∀ l, Tendsto (fun w : ℝ × E 2 => innerSL ℝ (fderiv ℝ (G w.1 ∘ ψ.symm) w.2 (e l)))
          (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 (innerSL ℝ (fderiv ℝ (F ∘ ψ.symm) x₀ (e l)))) := fun l =>
        ((innerSL ℝ).continuous.tendsto _).comp (h3 l)
      exact (tendsto_comp (h5 i) (tendsto_comp tendsto_const_nhds h2)).add
        (tendsto_comp (h5 k) (tendsto_comp tendsto_const_nhds h2))
    refine h4.congr' ?_
    filter_upwards [hGw] with w hw using (fderiv_tenMat_gam hw.1 hψ hw.2 i k).symm

/-- The induced metrics are close with their first derivatives, near a point of a chart. -/
theorem eventually_metric_close (hG : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G z)) (hF : Smooth F)
    (h : TendstoCq 2 G F T) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x₀ : E 2}
    (hx₀ : x₀ ∈ ψ.target) (hT : T ∈ 𝓝 (ψ.symm x₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℝ × E 2 in 𝓝[>] 0 ×ˢ 𝓝 x₀, ∀ i k,
      |tenMat (gam (G w.1)) ψ w.2 i k - tenMat (gam F) ψ w.2 i k| < ε ∧
        ‖fderiv ℝ (fun y => tenMat (gam (G w.1)) ψ y i k) w.2 -
          fderiv ℝ (fun y => tenMat (gam F) ψ y i k) w.2‖ < ε := by
  refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
  obtain ⟨h1, h2⟩ := tendsto_metric hG hF h hψ hx₀ hT i k
  obtain ⟨h3, h4⟩ := tendsto_metric (Eventually.of_forall fun _ => hF) hF (tendstoCq_self 2 F T) hψ
    hx₀ hT i k
  have h5 := (h1.sub h3).norm
  have h6 := (h2.sub h4).norm
  rw [sub_self, norm_zero] at h5 h6
  exact (h5.eventually_lt_const hε).and (h6.eventually_lt_const hε)

end Metric

section Conditions

variable [IsManifold (𝓡 2) ∞ M] {G : ℝ → M → E 4} {F n : M → E 4} {T : Set M}
  {ψ : OpenPartialHomeomorph M (E 2)} {p₀ : M}

omit [IsManifold (𝓡 2) ∞ M] in
theorem tendsto_sform(hG : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G z)) (hF : Imm F)
    (h : TendstoCq 2 G F T) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp₀ : p₀ ∈ ψ.source)
    (hT : T ∈ 𝓝 p₀) {a b : M → E 2} (ha : ContinuousAt a p₀) (hb : ContinuousAt b p₀) :
    Tendsto (fun w : ℝ × M => sform (G w.1 ∘ ψ.symm) (ψ w.2) (a w.2) (b w.2)) (𝓝[>] 0 ×ˢ 𝓝 p₀)
      (𝓝 (sform (F ∘ ψ.symm) (ψ p₀) (a p₀) (b p₀))) := by
  obtain ⟨h1, h2⟩ := tendsto_read_point hG hF.1 h hψ hp₀ hT
  exact tendsto_nproj (injective_read hF hψ hp₀) h1
    (tendsto_apply (tendsto_apply h2 (ha.tendsto.comp tendsto_snd)) (hb.tendsto.comp tendsto_snd))

theorem tendsto_secondForm (hG : ∀ᶠ z in 𝓝[>] (0 : ℝ), Imm (G z)) (hF : Imm F)
    (h : TendstoCq 2 G F T) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp₀ : p₀ ∈ ψ.source)
    (hT : T ∈ 𝓝 p₀) {v u : M → E 2} (hv : ContinuousAt (fun p => dch ψ p (v p)) p₀)
    (hu : ContinuousAt (fun p => dch ψ p (u p)) p₀) :
    Tendsto (fun w : ℝ × M => secondForm (G w.1) w.2 (v w.2) (u w.2)) (𝓝[>] 0 ×ˢ 𝓝 p₀)
      (𝓝 (secondForm F p₀ (v p₀) (u p₀))) := by
  rw [secondForm_eq hF hψ hp₀]
  refine (tendsto_sform (hG.mono fun z hz => hz.1) hF h hψ hp₀ hT hv hu).congr' ?_
  filter_upwards [hG.prod_mk (ψ.open_source.mem_nhds hp₀)] with w hw
  exact (secondForm_eq hw.1 hψ hw.2 _ _).symm

/-- The transported normal converges to the normal, and its projection does not vanish. -/
theorem tendsto_transport (hG : ∀ᶠ z in 𝓝[>] (0 : ℝ), Imm (G z)) (hF : Imm F)
    (h : TendstoCq 2 G F T) (hT : T ∈ 𝓝 p₀) (hn : IsUnitNormalOn F n univ) :
    (∀ᶠ w : ℝ × M in 𝓝[>] 0 ×ˢ 𝓝 p₀, (normalSpace (G w.1) w.2).starProjection (n w.2) ≠ 0) ∧
      Tendsto (fun w : ℝ × M => transport (G w.1) n w.2) (𝓝[>] 0 ×ˢ 𝓝 p₀) (𝓝 (n p₀)) := by
  set ψ := chartAt (E 2) p₀
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀ : p₀ ∈ ψ.source := mem_chart_source _ p₀
  have hinj := injective_read hF hψ hp₀
  have h1 := (tendsto_read_point (hG.mono fun z hz => hz.1) hF.1 h hψ hp₀ hT).1
  have hnc : ContinuousAt n p₀ :=
    (hn.1.1.contMDiffAt univ_mem).continuousAt
  have hn1 : ‖n p₀‖ = 1 := hn.2 p₀ (mem_univ _)
  have hself : nproj (fderiv ℝ (F ∘ ψ.symm) (ψ p₀)) (n p₀) = n p₀ := by
    refine nproj_of_normal fun v => ?_
    obtain ⟨v', rfl⟩ := (dch_bijective hψ hp₀).2 v
    rw [← dmap_eq_dch hF.1 hψ hp₀]
    exact hn.1.2 p₀ (mem_univ _) v'
  have h2 : Tendsto (fun w : ℝ × M => (normalSpace (G w.1) w.2).starProjection (n w.2))
      (𝓝[>] 0 ×ˢ 𝓝 p₀) (𝓝 (n p₀)) := by
    have h3 := tendsto_nproj hinj h1 (hnc.tendsto.comp tendsto_snd)
    rw [hself] at h3
    refine h3.congr' ?_
    filter_upwards [hG.prod_mk (ψ.open_source.mem_nhds hp₀)] with w hw
    exact (normalProj_eq hw.1 hψ hw.2 _).symm
  have hne : n p₀ ≠ 0 := by
    rw [← norm_ne_zero_iff, hn1]
    exact one_ne_zero
  refine ⟨h2.eventually_ne hne, ?_⟩
  have h4 := (h2.norm.inv₀ (norm_ne_zero_iff.2 hne)).smul h2
  rw [hn1, inv_one, one_smul] at h4
  exact h4

/-- The field `Y` of a disk is continuous in the coordinates of a chart. -/
theorem continuousAt_dch_Y (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp₀ : p₀ ∈ ψ.source)
    (d : CoordDisk M) (hp' : p₀ ∈ d.coord.source) :
    ContinuousAt (fun p => dch ψ p (d.Y p)) p₀ := by
  have hc := contDiffAt_chart_change hψ d.coord_mem (d.coord.map_source hp')
    (by rwa [d.coord.left_inv hp'])
  have h1 : ContinuousAt (fun x => fderiv ℝ (ψ ∘ d.coord.symm) x (e 1)) (d.coord p₀) :=
    (contDiffAt_pdv hc 1).continuousAt
  refine (ContinuousAt.comp (g := fun x => fderiv ℝ (ψ ∘ d.coord.symm) x (e 1)) h1
    (d.coord.continuousAt hp')).congr ?_
  filter_upwards [ψ.open_source.mem_nhds hp₀, d.coord.open_source.mem_nhds hp'] with p hp hq
  have hinv := d.coord.left_inv hq
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) ψ (d.coord.symm (d.coord p)) := by
    rw [hinv]
    exact (mdifferentiable_of_mem hψ).mdifferentiableAt hp
  have h3 := mfderiv_comp (d.coord p) h2
    ((mdifferentiable_of_mem d.coord_mem).mdifferentiableAt_symm (d.coord.map_source hq))
  have h4 : (fderiv ℝ (ψ ∘ d.coord.symm) (d.coord p) (e 1) : E 2) =
      dch ψ (d.coord.symm (d.coord p)) (d.Y p) := by
    rw [mfderiv_eq_fderiv] at h3
    exact congrArg (fun L => L (e 1)) h3
  change fderiv ℝ (ψ ∘ d.coord.symm) (d.coord p) (e 1) = _
  rw [h4, hinv]

omit [IsManifold (𝓡 2) ∞ M] in
theorem isClosed_circle [T2Space M] (d : CoordDisk M) : IsClosed d.circle :=
  ((isCompact_sphere d.center d.radius).image_of_continuousOn
    (d.round.continuousOn_symm.mono (Metric.sphere_subset_closedBall.trans d.closedBall_subset))).isClosed

/-- All strict conditions pass from a map to its approximations near a point. -/
theorem eventually_conditions [T2Space M] (hG : ∀ᶠ z in 𝓝[>] (0 : ℝ), Imm (G z)) (hF : Imm F)
    (h : TendstoCq 2 G F T) (hT : T ∈ 𝓝 p₀) (hn : IsUnitNormalOn F n univ) (hnz : NonzeroOn F univ)
    {d : ℕ → CoordDisk M} (hloc : LocallyFinite fun i => (d i).closedDisk)
    (hb : BoundaryOn F n d univ) :
    ∀ᶠ w : ℝ × M in 𝓝[>] 0 ×ˢ 𝓝 p₀, (normalSpace (G w.1) w.2).starProjection (n w.2) ≠ 0 ∧
      (∃ v u, secondForm (G w.1) w.2 v u ≠ 0) ∧
        BoundaryOn (G w.1) (transport (G w.1) n) d {w.2} := by
  set ψ := chartAt (E 2) p₀
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀ : p₀ ∈ ψ.source := mem_chart_source _ p₀
  obtain ⟨ht0, ht⟩ := tendsto_transport hG hF h hT hn
  have h1 : ∀ᶠ w : ℝ × M in 𝓝[>] 0 ×ˢ 𝓝 p₀, ∃ v u, secondForm (G w.1) w.2 v u ≠ 0 := by
    obtain ⟨v, u, hvu⟩ := (exists_secondForm_ne_zero hF hψ hp₀).1 (hnz p₀ (mem_univ _))
    have h2 := tendsto_sform (hG.mono fun z hz => hz.1) hF h hψ hp₀ hT
      (continuousAt_const (y := v)) (continuousAt_const (y := u))
    filter_upwards [h2.eventually_ne hvu, hG.prod_mk (ψ.open_source.mem_nhds hp₀)] with w hw hw'
    exact (exists_secondForm_ne_zero hw'.1 hψ hw'.2).2 ⟨v, u, hw⟩
  have hsrc : ∀ i, p₀ ∈ (d i).circle → p₀ ∈ (d i).coord.source := fun i hi =>
    (d i).image_subset (image_mono Metric.sphere_subset_closedBall hi)
  have hY : ∀ i, p₀ ∈ (d i).circle → ContinuousAt (fun p => dch ψ p ((d i).Y p)) p₀ :=
    fun i hi => continuousAt_dch_Y hψ hp₀ (d i) (hsrc i hi)
  have hA : ∀ i k, p₀ ∈ (d i).circle → p₀ ∈ (d k).circle →
      Tendsto (fun w : ℝ × M => secondForm (G w.1) w.2 ((d i).Y w.2) ((d k).Y w.2))
        (𝓝[>] 0 ×ˢ 𝓝 p₀) (𝓝 (secondForm F p₀ ((d i).Y p₀) ((d k).Y p₀))) := fun i k hi hk =>
    tendsto_secondForm hG hF h hψ hp₀ hT (hY i hi) (hY k hk)
  have hdir : ∀ i, p₀ ∈ (d i).circle → Tendsto (fun w : ℝ × M =>
      ‖secondForm (G w.1) w.2 ((d i).Y w.2) ((d i).Y w.2)‖⁻¹ •
        secondForm (G w.1) w.2 ((d i).Y w.2) ((d i).Y w.2)) (𝓝[>] 0 ×ˢ 𝓝 p₀)
      (𝓝 (‖secondForm F p₀ ((d i).Y p₀) ((d i).Y p₀)‖⁻¹ •
        secondForm F p₀ ((d i).Y p₀) ((d i).Y p₀))) := fun i hi =>
    ((hA i i hi hi).norm.inv₀ (norm_ne_zero_iff.2 (hb.ne_zero i p₀ ⟨hi, mem_univ _⟩))).smul
      (hA i i hi hi)
  have hoff : ∀ i, p₀ ∉ (d i).circle → ∀ᶠ w : ℝ × M in 𝓝[>] 0 ×ˢ 𝓝 p₀, w.2 ∉ (d i).circle :=
    fun i hi => tendsto_snd.eventually ((isClosed_circle (d i)).isOpen_compl.mem_nhds hi)
  have h3 : ∀ i, ∀ᶠ w : ℝ × M in 𝓝[>] 0 ×ˢ 𝓝 p₀, w.2 ∈ (d i).circle →
      secondForm (G w.1) w.2 ((d i).Y w.2) ((d i).Y w.2) ≠ 0 ∧
      ‖secondForm (G w.1) w.2 ((d i).Y w.2) ((d i).Y w.2)‖⁻¹ •
        secondForm (G w.1) w.2 ((d i).Y w.2) ((d i).Y w.2) ≠ -transport (G w.1) n w.2 := by
    intro i
    by_cases hi : p₀ ∈ (d i).circle
    · filter_upwards [(hA i i hi hi).eventually_ne (hb.ne_zero i p₀ ⟨hi, mem_univ _⟩),
        ((hdir i hi).sub ht.neg).eventually_ne
          (sub_ne_zero.2 (hb.ne_neg i p₀ ⟨hi, mem_univ _⟩))] with w h4 h5 _
      exact ⟨h4, sub_ne_zero.1 h5⟩
    · filter_upwards [hoff i hi] with w hw hw' using absurd hw' hw
  have h4 : ∀ i k, ∀ᶠ w : ℝ × M in 𝓝[>] 0 ×ˢ 𝓝 p₀, i ≠ k → w.2 ∈ (d i).circle →
      w.2 ∈ (d k).circle →
      0 < inner ℝ (secondForm (G w.1) w.2 ((d i).Y w.2) ((d i).Y w.2)) (transport (G w.1) n w.2) ∧
        0 < crossTest (G w.1) w.2 ((d i).Y w.2) ((d k).Y w.2) := by
    intro i k
    by_cases hik : i = k
    · exact Eventually.of_forall fun w hw => absurd hik hw
    by_cases hi : p₀ ∈ (d i).circle
    swap
    · filter_upwards [hoff i hi] with w hw _ hw' using absurd hw' hw
    by_cases hk : p₀ ∈ (d k).circle
    swap
    · filter_upwards [hoff k hk] with w hw _ _ hw' using absurd hw' hw
    have h5 := (hA i i hi hi).inner (𝕜 := ℝ) ht
    have h6 := hb.pos i k hik p₀ ⟨⟨hi, hk⟩, mem_univ _⟩
    have h7 := hb.cross i k hik p₀ ⟨⟨hi, hk⟩, mem_univ _⟩
    have hd := hdir i hi
    have h8 : Tendsto (fun w : ℝ × M => crossTest (G w.1) w.2 ((d i).Y w.2) ((d k).Y w.2))
        (𝓝[>] 0 ×ˢ 𝓝 p₀) (𝓝 (crossTest F p₀ ((d i).Y p₀) ((d k).Y p₀))) :=
      ((hA i i hi hi).inner (𝕜 := ℝ) (hA k k hk hk)).sub
        (((hA i k hi hk).sub (((hA i k hi hk).inner (𝕜 := ℝ) hd).smul hd)).norm.pow 2)
    filter_upwards [h5.eventually_const_lt h6, h8.eventually_const_lt h7] with w h9 h10 _ _ _
    exact ⟨h9, h10⟩
  obtain ⟨U, hU, hfin⟩ := hloc p₀
  have h5 := (eventually_all_finite hfin).2 fun i _ => h3 i
  have h6 := (eventually_all_finite hfin).2 fun i _ => (eventually_all_finite hfin).2 fun k _ => h4 i k
  have h7 : ∀ᶠ w : ℝ × M in 𝓝[>] 0 ×ˢ 𝓝 p₀, w.2 ∈ U := tendsto_snd.eventually hU
  filter_upwards [ht0, h1, h5, h6, h7] with w w1 w2 w3 w4 w5
  have hmem : ∀ i, w.2 ∈ (d i).circle → i ∈ {i | ((d i).closedDisk ∩ U).Nonempty} := fun i hi =>
    ⟨w.2, image_mono Metric.sphere_subset_closedBall hi, w5⟩
  refine ⟨w1, w2, ?_, ?_, ?_, ?_⟩
  · rintro i p ⟨hp, rfl⟩
    exact (w3 i (hmem i hp) hp).1
  · rintro i p ⟨hp, rfl⟩
    exact (w3 i (hmem i hp) hp).2
  · rintro i k hik p ⟨⟨hp, hp'⟩, rfl⟩
    exact (w4 i (hmem i hp) k (hmem k hp') hik hp hp').1
  · rintro i k hik p ⟨⟨hp, hp'⟩, rfl⟩
    exact (w4 i (hmem i hp) k (hmem k hp') hik hp hp').2

end Conditions

end SurfaceEmbedding.OpenStep
