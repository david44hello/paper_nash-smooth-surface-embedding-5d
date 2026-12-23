-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Tensors
public import SurfaceEmbedding.Proofs.GaussFormula

@[expose] public section

/-!
# Open subsets of a surface

The preferred charts of an open subset are restrictions of those of the surface. So derivatives of
maps, the metric and its curvature at a point of the subset are those of the surface.
-/

namespace SurfaceEmbedding.UniversalAssembly

open Set Topology Manifold Filter Bundle TopologicalSpace
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {U : Opens M}

section Charts

/-- The inverse charts agree at every point of the domain. -/
theorem symm_eventuallyEq (x₀ : U) {x : U} (hx : x.1 ∈ (chartAt (E 2) x₀.1).source) :
    (Subtype.val ∘ (chartAt (E 2) x₀).symm : E 2 → M) =ᶠ[𝓝 (chartAt (E 2) x₀.1 x.1)]
      (chartAt (E 2) x₀.1).symm := by
  have h1 : ((chartAt (E 2) x₀.1).subtypeRestr ⟨x₀⟩).target ∈ 𝓝 (chartAt (E 2) x₀.1 x.1) :=
    ((chartAt (E 2) x₀.1).subtypeRestr ⟨x₀⟩).open_target.mem_nhds
      ((chartAt (E 2) x₀.1).map_subtype_source ⟨x₀⟩ hx)
  exact (Filter.eventuallyEq_of_mem h1 ((chartAt (E 2) x₀.1).subtypeRestr_symm_eqOn ⟨x₀⟩)).symm

variable [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
/-- In the preferred charts the derivative of the inclusion is the identity. -/
theorem mfderiv_val (x : U) :
    mfderiv (𝓡 2) (𝓡 2) (Subtype.val : U → M) x = ContinuousLinearMap.id ℝ (E 2) := by
  have h : MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : U → M) x :=
    (contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp)
  rw [mfderiv, ite_eq_left h]
  have h1 : writtenInExtChartAt (𝓡 2) (𝓡 2) x (Subtype.val : U → M)
      =ᶠ[𝓝 (chartAt (E 2) x.1 x.1)] id := by
    have h2 := (chartAt (E 2) x.1).open_target.mem_nhds (mem_chart_target (E 2) x.1)
    filter_upwards [symm_eventuallyEq x (mem_chart_source (E 2) x.1), h2] with y hy hy2
    have h3 : (((chartAt (E 2) x).symm y : U) : M) = (chartAt (E 2) x.1).symm y := hy
    change chartAt (E 2) x.1 ((chartAt (E 2) x).symm y : U).1 = y
    rw [h3, (chartAt (E 2) x.1).right_inv hy2]
  have h4 : range (𝓡 2) = univ := by simp
  rw [h4, fderivWithin_univ]
  have h5 : fderiv ℝ (id : E 2 → E 2) (chartAt (E 2) x.1 x.1) = ContinuousLinearMap.id ℝ (E 2) :=
    fderiv_id
  exact h1.fderiv_eq.trans h5

/-- The changes of tangent coordinates agree. -/
theorem coordChange_eq (x₀ : U) {x : U} (hx : x.1 ∈ (chartAt (E 2) x₀.1).source) :
    tangentCoordChange (𝓡 2) x₀ x x = tangentCoordChange (𝓡 2) x₀.1 x.1 x.1 := by
  rw [tangentCoordChange_def, tangentCoordChange_def]
  have h4 : range (𝓡 2) = univ := by simp
  rw [h4, fderivWithin_univ, fderivWithin_univ]
  refine Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) ?_
  filter_upwards [symm_eventuallyEq x₀ hx] with y hy
  have h3 : (((chartAt (E 2) x₀).symm y : U) : M) = (chartAt (E 2) x₀.1).symm y := hy
  change chartAt (E 2) x.1 ((chartAt (E 2) x₀).symm y : U).1 =
    chartAt (E 2) x.1 ((chartAt (E 2) x₀.1).symm y)
  rw [h3]

end Charts

section Maps

variable {n : ℕ}

theorem smooth_comp_val {f : M → E n} (hf : Smooth f) : Smooth (fun x : U => f x) :=
  fun x => contMDiffAt_subtype_iff.mpr (hf x)

variable [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
theorem dmap_comp_val {f : M → E n} {x : U} (hf : MDifferentiableAt (𝓡 2) (𝓡 n) f x.1)
    (v : TangentSpace (𝓡 2) x) : dmap (fun x : U => f x) x v = dmap f x.1 v := by
  have h : MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : U → M) x :=
    (contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp x hf h
  rw [mfderiv_val] at h1
  exact congrArg (fun L : E 2 →L[ℝ] E n => L v) h1

omit [IsManifold (𝓡 2) ∞ M] in
theorem imm_comp_val {f : M → E n} (hf : Imm f) : Imm (fun x : U => f x) := by
  refine ⟨smooth_comp_val hf.1, fun x v w hvw => hf.2 x.1 ?_⟩
  have h2 := (hf.1 x.1).mdifferentiableAt (by simp)
  exact (dmap_comp_val h2 v).symm.trans (Eq.trans hvw (dmap_comp_val h2 w))

omit [IsManifold (𝓡 2) ∞ M] in
theorem liftEmb_comp_val {k : ℕ} {u : M → E k} {F : M → E 4} (hF : LiftEmb u F) :
    LiftEmb (fun x : U => u x) (fun x : U => F x) :=
  ⟨imm_comp_val hF.1, hF.2.comp IsEmbedding.subtypeVal⟩

end Maps

section Metric

variable [IsManifold (𝓡 2) ∞ M]

/-- Bilinear forms on `ℝ²`. -/
abbrev Bil := E 2 →L[ℝ] E 2 →L[ℝ] ℝ

/-- A bilinear form on a tangent space, read in the trivialization at `x₀`. -/
theorem trivialization_apply {x₀ x : M} (hx : x ∈ (chartAt (E 2) x₀).source) (L : Bil) (v w : E 2) :
    (trivializationAt Bil
        (fun p : M => TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ) x₀ ⟨x, L⟩).2 v w =
      L (tangentCoordChange (𝓡 2) x₀ x x v) (tangentCoordChange (𝓡 2) x₀ x x w) := by
  rw [tangentCoordChange, ← TangentBundle.symmL_trivializationAt_eq_core (I := 𝓡 2) hx]
  have h1 : x ∈ (trivializationAt (E 2 →L[ℝ] ℝ)
      (fun p : M => TangentSpace (𝓡 2) p →L[ℝ] ℝ) x₀).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hx, mem_univ x⟩
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply,
    Trivialization.coe_linearMapAt_of_mem _ h1]
  simp
  rfl

/-- The metric on an open subset. -/
noncomputable def restrict (g : Met M) (U : Opens M) : Met U where
  inner x := g.inner x.1
  symm x := g.symm x.1
  pos x := g.pos x.1
  isVonNBounded x := g.isVonNBounded x.1
  contMDiff := by
    intro x₀
    refine (Bundle.contMDiffAt_section x₀).mpr ?_
    have h1 := (Bundle.contMDiffAt_section x₀.1).mp (g.contMDiff x₀.1)
    have h2 := contMDiffAt_subtype_iff.mpr h1
    refine h2.congr_of_eventuallyEq ?_
    have h3 : ∀ᶠ x : U in 𝓝 x₀, x.1 ∈ (chartAt (E 2) x₀.1).source :=
      continuous_subtype_val.continuousAt.eventually
        ((chartAt (E 2) x₀.1).open_source.mem_nhds (mem_chart_source (E 2) x₀.1))
    filter_upwards [h3] with x hx
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    have h4 : x ∈ (chartAt (E 2) x₀).source := by
      change x ∈ ((chartAt (E 2) x₀.1).subtypeRestr ⟨x₀⟩).source
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact hx
    refine (trivialization_apply h4 (g.inner x.1) v w).trans ?_
    refine Eq.trans ?_ (trivialization_apply hx (g.inner x.1) v w).symm
    rw [coordChange_eq x₀ hx]

theorem restrict_inner (g : Met M) (x : U) (v w : E 2) :
    (restrict g U).inner x v w = g.inner x.1 v w := rfl

theorem short_comp_val {n : ℕ} {g : Met M} {f : M → E n} (hf : Short g f) :
    Short (restrict g U) (fun x : U => f x) := by
  refine ⟨smooth_comp_val hf.1, fun x v hv => ?_⟩
  have h2 := (hf.1 x.1).mdifferentiableAt (by simp)
  have h3 := dmap_comp_val h2 v
  exact (congrArg₂ (inner ℝ) h3 h3).trans_lt (hf.2 x.1 v hv)

end Metric

section Curvature

theorem christoffel_congr {G G' : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {x : E 2} (h : G =ᶠ[𝓝 x] G')
    (k i j : Fin 2) : christoffel G k i j x = christoffel G' k i j x := by
  have h1 : ∀ a b c : Fin 2, pd a (fun y => G y b c) x = pd a (fun y => G' y b c) x :=
    fun a b c => pd_congr (h.mono fun y hy => by rw [hy]) a
  simp only [christoffel, h1, h.eq_of_nhds]

/-- The curvature depends only on the matrix near the point. -/
theorem curvLocal_congr {G G' : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {x : E 2} (h : G =ᶠ[𝓝 x] G') :
    curvLocal G x = curvLocal G' x := by
  have h1 : ∀ k i j, christoffel G k i j =ᶠ[𝓝 x] christoffel G' k i j := fun k i j =>
    h.eventuallyEq_nhds.mono fun y hy => christoffel_congr hy k i j
  have h2 : ∀ a k i j, pd a (christoffel G k i j) x = pd a (christoffel G' k i j) x :=
    fun a k i j => pd_congr (h1 k i j) a
  simp only [curvLocal, h2, h.eq_of_nhds, fun k i j => (h1 k i j).eq_of_nhds]

variable [IsManifold (𝓡 2) ∞ M]

/-- The coordinate vectors agree. -/
theorem coordVec_eq (p : U) (i : Fin 2) : ∀ᶠ y in 𝓝 (chartAt (E 2) p.1 p.1),
    (coordVec (chartAt (E 2) p) i y : E 2) = (coordVec (chartAt (E 2) p.1) i y : E 2) := by
  have h1 := (symm_eventuallyEq p (mem_chart_source (E 2) p.1)).eventuallyEq_nhds
  have h2 := (chartAt (E 2) p).open_target.mem_nhds (mem_chart_target (E 2) p)
  filter_upwards [h1, h2] with y hy hy2
  have h3 : MDifferentiableAt (𝓡 2) (𝓡 2) (chartAt (E 2) p).symm y :=
    ((contMDiffOn_chart_symm (n := ∞) (I := 𝓡 2) (x := p)).contMDiffAt
      ((chartAt (E 2) p).open_target.mem_nhds hy2)).mdifferentiableAt (by simp)
  have h4 : MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : U → M) ((chartAt (E 2) p).symm y) :=
    (contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp)
  have h5 := mfderiv_comp y h4 h3
  rw [mfderiv_val] at h5
  have h6 : (mfderiv (𝓡 2) (𝓡 2) (Subtype.val ∘ (chartAt (E 2) p).symm : E 2 → M) y : E 2 →L[ℝ] E 2)
      = (mfderiv (𝓡 2) (𝓡 2) (chartAt (E 2) p.1).symm y : E 2 →L[ℝ] E 2) := hy.mfderiv_eq
  exact congrArg (fun L : E 2 →L[ℝ] E 2 => L (e i)) (h5.symm.trans h6)

theorem gaussK_restrict (g : Met M) (p : U) : gaussK (restrict g U) p = gaussK g p.1 := by
  refine curvLocal_congr (x := chartAt (E 2) p.1 p.1) ?_
  filter_upwards [symm_eventuallyEq p (mem_chart_source (E 2) p.1), coordVec_eq p 0,
    coordVec_eq p 1] with y hy h0 h1
  have h2 : ∀ i, (coordVec (chartAt (E 2) p) i y : E 2) =
      (coordVec (chartAt (E 2) p.1) i y : E 2) :=
    fun i => by fin_cases i <;> assumption
  have h3 : ∀ (q q' : M) (v w v' w' : E 2), q = q' → v = v' → w = w' →
      (g.inner q : Bil) v w = (g.inner q' : Bil) v' w' := by
    rintro q _ v w _ _ rfl rfl rfl
    rfl
  exact Matrix.ext fun i j => h3 _ _ _ _ _ _ hy (h2 i) (h2 j)

end Curvature

section Glue

variable {κ : Type*} {q : M → κ} {W : κ → Opens M} {n : ℕ}

/-- The map given by a family of maps on the parts of a partition. -/
def glue (hW : ∀ p, p ∈ W (q p)) (f : ∀ c, W c → E n) (p : M) : E n := f (q p) ⟨p, hW p⟩

omit [ChartedSpace (E 2) M] in
theorem glue_val {hW : ∀ p, p ∈ W (q p)} (hq : ∀ c, ∀ p ∈ W c, q p = c) (f : ∀ c, W c → E n)
    (c : κ) :
    (fun x : W c => glue hW f x) = f c := by
  funext ⟨p, hp⟩
  obtain rfl := hq c p hp
  rfl

theorem smooth_glue {hW : ∀ p, p ∈ W (q p)} (hq : ∀ c, ∀ p ∈ W c, q p = c) {f : ∀ c, W c → E n}
    (hf : ∀ c, Smooth (f c)) : Smooth (glue hW f) := by
  intro p
  refine (contMDiffAt_subtype_iff (U := W (q p)) (x := ⟨p, hW p⟩)).mp ?_
  rw [glue_val hq]
  exact hf (q p) ⟨p, hW p⟩

variable [IsManifold (𝓡 2) ∞ M]

theorem iso_glue {hW : ∀ p, p ∈ W (q p)} (hq : ∀ c, ∀ p ∈ W c, q p = c) {f : ∀ c, W c → E n}
    {g : Met M} (hf : ∀ c, Iso (restrict g (W c)) (f c)) : Iso g (glue hW f) := by
  have hs := smooth_glue (hW := hW) hq fun c => (hf c).1
  refine ⟨hs, fun p v w => ?_⟩
  have h1 := (hf (q p)).2 ⟨p, hW p⟩ v w
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 n) (glue hW f) p := (hs p).mdifferentiableAt (by simp)
  rw [← glue_val (hW := hW) hq f (q p)] at h1
  exact (congrArg₂ (inner ℝ) (dmap_comp_val (x := ⟨p, hW p⟩) h2 v)
    (dmap_comp_val (x := ⟨p, hW p⟩) h2 w)).symm.trans h1

end Glue

end SurfaceEmbedding.UniversalAssembly
