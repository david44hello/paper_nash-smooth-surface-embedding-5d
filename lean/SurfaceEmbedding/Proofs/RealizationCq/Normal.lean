-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.TensorBasics
public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Asymptotics

@[expose] public section

/-!
# The normal projection by an explicit formula

The projection to the orthogonal complement of two independent vectors is a smooth function of the vectors.
It gives the second fundamental form in any chart, and the smoothness of the mean of a velocity loop.
-/

namespace SurfaceEmbedding.RealizationCq

open Set Topology Manifold Filter
open scoped Manifold ContDiff

section Projection

variable {n : ℕ}

/-- The Gram determinant of the columns of a linear map on the plane. -/
noncomputable def gramDet (A : E 2 →L[ℝ] E n) : ℝ :=
  inner ℝ (A (e 0)) (A (e 0)) * inner ℝ (A (e 1)) (A (e 1)) - inner ℝ (A (e 0)) (A (e 1)) ^ 2

/-- The projection to the orthogonal complement of the columns, by the explicit formula. -/
noncomputable def nproj (A : E 2 →L[ℝ] E n) (w : E n) : E n :=
  w - (gramDet A)⁻¹ •
    ((inner ℝ (A (e 1)) (A (e 1)) * inner ℝ w (A (e 0)) -
        inner ℝ (A (e 0)) (A (e 1)) * inner ℝ w (A (e 1))) • A (e 0) +
      (inner ℝ (A (e 0)) (A (e 0)) * inner ℝ w (A (e 1)) -
        inner ℝ (A (e 0)) (A (e 1)) * inner ℝ w (A (e 0))) • A (e 1))

theorem gramDet_pos {A : E 2 →L[ℝ] E n} (hA : Function.Injective A) : 0 < gramDet A := by
  have h1 : fderiv ℝ A 0 = A := A.fderiv
  have h2 := inducedMat_det_pos (G := A) (x := 0) (by rw [h1]; exact hA)
  rw [Matrix.det_fin_two] at h2
  simp only [inducedMat_apply, pdv, h1] at h2
  rw [real_inner_comm (A (e 0)) (A (e 1))] at h2
  rw [gramDet, sq]
  exact h2

/-- The explicit formula gives the orthogonal projection. -/
theorem nproj_eq {A : E 2 →L[ℝ] E n} (hA : Function.Injective A) (w : E n) :
    (LinearMap.range A.toLinearMap)ᗮ.starProjection w = nproj A w := by
  have hd := (gramDet_pos hA).ne'
  refine Submodule.eq_starProjection_of_mem_orthogonal' (z := w - nproj A w) ?_ ?_
    (add_sub_cancel _ _).symm
  · rw [Submodule.mem_orthogonal']
    rintro _ ⟨v, rfl⟩
    change inner ℝ (nproj A w) (A v) = 0
    rw [eq_e_add_e v, map_add, map_smul, map_smul]
    simp only [nproj, inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm (A (e 0)) (A (e 1))]
    field_simp
    simp only [gramDet]
    ring
  · rw [Submodule.orthogonal_orthogonal, nproj, sub_sub_cancel]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_) <;>
    · refine Submodule.smul_mem _ _ ?_
      exact ⟨_, rfl⟩

/-- If the projection vanishes, the vector is in the span of the columns. -/
theorem exists_of_nproj_eq_zero {A : E 2 →L[ℝ] E n} {w : E n} (h : nproj A w = 0) : ∃ v, w = A v := by
  refine ⟨(gramDet A)⁻¹ • ((inner ℝ (A (e 1)) (A (e 1)) * inner ℝ w (A (e 0)) -
    inner ℝ (A (e 0)) (A (e 1)) * inner ℝ w (A (e 1))) • e 0 +
      (inner ℝ (A (e 0)) (A (e 0)) * inner ℝ w (A (e 1)) -
        inner ℝ (A (e 0)) (A (e 1)) * inner ℝ w (A (e 0))) • e 1), ?_⟩
  rw [map_smul, map_add, map_smul, map_smul]
  exact sub_eq_zero.1 h

theorem contDiffAt_nproj {A : E 2 →L[ℝ] E n} (hA : Function.Injective A) (w : E n) :
    ContDiffAt ℝ ∞ (fun z : (E 2 →L[ℝ] E n) × E n => nproj z.1 z.2) (A, w) := by
  have a : ∀ i, ContDiffAt ℝ ∞ (fun z : (E 2 →L[ℝ] E n) × E n => z.1 (e i)) (A, w) := fun i =>
    contDiffAt_fst.clm_apply contDiffAt_const
  have b : ContDiffAt ℝ ∞ (fun z : (E 2 →L[ℝ] E n) × E n => z.2) (A, w) := contDiffAt_snd
  have hd : ContDiffAt ℝ ∞ (fun z : (E 2 →L[ℝ] E n) × E n => gramDet z.1) (A, w) :=
    (((a 0).inner ℝ (a 0)).mul ((a 1).inner ℝ (a 1))).sub (((a 0).inner ℝ (a 1)).pow 2)
  have h1 := (((a 1).inner ℝ (a 1)).mul (b.inner ℝ (a 0))).sub
    (((a 0).inner ℝ (a 1)).mul (b.inner ℝ (a 1)))
  have h2 := (((a 0).inner ℝ (a 0)).mul (b.inner ℝ (a 1))).sub
    (((a 0).inner ℝ (a 1)).mul (b.inner ℝ (a 0)))
  exact b.sub ((hd.inv (gramDet_pos hA).ne').smul ((h1.smul (a 0)).add (h2.smul (a 1))))

/-- Limits pass through the projection at an injective map. -/
theorem tendsto_nproj {τ : Type*} {l : Filter τ} {A : E 2 →L[ℝ] E n} (hA : Function.Injective A)
    {w : E n} {f : τ → E 2 →L[ℝ] E n} {g : τ → E n} (hf : Tendsto f l (𝓝 A))
    (hg : Tendsto g l (𝓝 w)) : Tendsto (fun z => nproj (f z) (g z)) l (𝓝 (nproj A w)) :=
  (contDiffAt_nproj hA w).continuousAt.tendsto.comp (hf.prodMk_nhds hg)

end Projection

section Columns

/-- The linear map on the plane with the given columns. -/
noncomputable def cols {n : ℕ} (a b : E n) : E 2 →L[ℝ] E n :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight a +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight b

theorem cols_apply {n : ℕ} (a b : E n) (v : E 2) : cols a b v = v 0 • a + v 1 • b := rfl

theorem cols_e0 {n : ℕ} (a b : E n) : cols a b (e 0) = a := by simp [cols_apply, e]

theorem cols_e1 {n : ℕ} (a b : E n) : cols a b (e 1) = b := by simp [cols_apply, e]

theorem eq_cols {n : ℕ} (A : E 2 →L[ℝ] E n) : A = cols (A (e 0)) (A (e 1)) := by
  ext v : 1
  conv_lhs => rw [eq_e_add_e v, map_add, map_smul, map_smul]
  rfl

theorem range_cols {n : ℕ} (a b : E n) :
    LinearMap.range (cols a b).toLinearMap = Submodule.span ℝ {a, b} := by
  ext x
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v 0, v 1, rfl⟩
  · rintro ⟨s, t, rfl⟩
    exact ⟨!₂[s, t], by simp [cols_apply]⟩

theorem cols_injective {n : ℕ} {a b : E n} (h : LinearIndependent ℝ ![a, b]) :
    Function.Injective (cols a b) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨h0, h1⟩ := LinearIndependent.pair_iff.1 h (v 0) (v 1) hv
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem contDiff_cols {n : ℕ} : ContDiff ℝ ∞ fun w : E n × E n => cols w.1 w.2 :=
  (contDiff_const.smulRight contDiff_fst).add (contDiff_const.smulRight contDiff_snd)

theorem loopMean_eq {j : PosJet} (h : LinearIndependent ℝ ![j.2 1, j.2 4]) :
    loopMean j = nproj (cols (j.2 1) (j.2 4)) (j.2 0) := by
  rw [← nproj_eq (cols_injective h), loopMean]
  simp only [loopPlane, range_cols]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F : M → E 4} {d : CoordDisk M}
  {a : M → ℝ}

/-- The mean of a velocity loop is a smooth function of the 2-jet. -/
theorem contDiffOn_loopMean (V : VelocityLoop F d a) : ContDiffOn ℝ ∞ loopMean V.N := by
  have h1 : ContDiffOn ℝ ∞ (fun j : PosJet => nproj (cols (j.2 1) (j.2 4)) (j.2 0)) V.N := by
    intro j hj
    refine ContDiffAt.contDiffWithinAt ?_
    have hp : ∀ i, ContDiffAt ℝ ∞ (fun j : PosJet => j.2 i) j := fun i =>
      contDiffAt_pi.1 contDiffAt_snd i
    exact ContDiffAt.comp (g := fun z : (E 2 →L[ℝ] E 4) × E 4 => nproj z.1 z.2)
      (f := fun j : PosJet => (cols (j.2 1) (j.2 4), j.2 0)) j
      (contDiffAt_nproj (cols_injective (V.independent j hj)) _)
      ((contDiff_cols.contDiffAt.comp j ((hp 1).prodMk (hp 4))).prodMk (hp 0))
  exact h1.congr fun j hj => loopMean_eq (V.independent j hj)

/-- The velocity of a loop minus its mean. -/
noncomputable def osc (V : VelocityLoop F d a) (j : PosJet) (θ : ℝ) : E 4 := V.V j θ - loopMean j

theorem contDiffOn_osc (V : VelocityLoop F d a) :
    ContDiffOn ℝ ∞ (fun w : PosJet × ℝ => osc V w.1 w.2) (V.N ×ˢ univ) :=
  V.smooth.sub ((contDiffOn_loopMean V).comp contDiffOn_fst fun _ hw => hw.1)

theorem osc_periodic (V : VelocityLoop F d a) : ∀ j ∈ V.N, Function.Periodic (osc V j) (2 * Real.pi) :=
  fun j hj θ => congrArg (· - loopMean j) (V.periodic j hj θ)

theorem lead_eq (V : VelocityLoop F d a) (x : E 2) (θ : ℝ) :
    V.lead x θ = pdv 0 (d.read F) x + osc V (x, jet (d.read F) x) θ := by
  rw [VelocityLoop.lead, osc, VelocityLoop.along]
  abel

/-- The leading derivatives `X`, `Y` are independent, and `F_yy` is not in their span. -/
theorem lead_independent (V : VelocityLoop F d a) {x : E 2} (hj : (x, jet (d.read F) x) ∈ V.N) (θ : ℝ) :
    Function.Injective (cols (V.lead x θ) (pdv 1 (d.read F) x)) ∧
      nproj (cols (V.lead x θ) (pdv 1 (d.read F) x)) (pdv 1 (pdv 1 (d.read F)) x) ≠ 0 := by
  set j : PosJet := (x, jet (d.read F) x)
  set P := (loopPlane j).starProjection with hP
  have hY : P (j.2 1) = 0 := by
    have h1 : j.2 1 ∈ Submodule.span ℝ {j.2 1, j.2 4} := Submodule.subset_span (by simp)
    exact Submodule.starProjection_orthogonal_apply_eq_zero h1
  have hC : P (j.2 4) = 0 := by
    have h1 : j.2 4 ∈ Submodule.span ℝ {j.2 1, j.2 4} := Submodule.subset_span (by simp)
    exact Submodule.starProjection_orthogonal_apply_eq_zero h1
  have hX : P (V.lead x θ) = V.V j θ := by
    have h1 : P (loopMean j) = loopMean j :=
      Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)
    have h2 : P (V.V j θ) = V.V j θ := Submodule.starProjection_eq_self_iff.2 (V.mem_plane j hj θ)
    have h3 : V.lead x θ = j.2 0 - loopMean j + V.V j θ := rfl
    rw [h3, map_add, map_sub, h1, h2]
    change loopMean j - loopMean j + _ = _
    rw [sub_self, zero_add]
  have hV : V.V j θ ≠ 0 := by
    intro h0
    have h1 := V.norm_sq j hj θ
    have h2 := V.radius_pos j hj
    rw [← h1, h0] at h2
    simp at h2
  have hind := LinearIndependent.pair_iff.1 (V.independent j hj)
  have key : ∀ v : E 2, P (cols (V.lead x θ) (j.2 1) v) = 0 → v 0 = 0 := by
    intro v hv
    rw [cols_apply, map_add, map_smul, map_smul, hX, hY, smul_zero, add_zero] at hv
    exact (smul_eq_zero.1 hv).resolve_right hV
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : cols (V.lead x θ) (j.2 1) v = 0 := hv
    have h0 := key v (by rw [hv', map_zero])
    rw [cols_apply, h0, zero_smul, zero_add] at hv'
    have h1 := (hind (v 1) 0 (by rw [hv', zero_smul, add_zero])).1
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · intro h0
    obtain ⟨v, hv⟩ := exists_of_nproj_eq_zero h0
    have hv' : j.2 4 = cols (V.lead x θ) (j.2 1) v := hv
    have h1 := key v (by rw [← hv', hC])
    rw [cols_apply, h1, zero_smul, zero_add] at hv'
    have h2 := (hind (v 1) (-1) (by rw [← hv']; simp)).2
    norm_num at h2

end Columns

section Form

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F : M → E 4}
  {ψ : OpenPartialHomeomorph M (E 2)} {p : M}

/-- The second fundamental form of a map on the plane. -/
noncomputable def sform (G : E 2 → E 4) (x v w : E 2) : E 4 :=
  nproj (fderiv ℝ G x) (fderiv ℝ (fderiv ℝ G) x v w)

/-- The derivative of a chart at a point, read in the preferred chart there. -/
noncomputable def dch (ψ : OpenPartialHomeomorph M (E 2)) (p : M) : E 2 →L[ℝ] E 2 :=
  mfderiv (𝓡 2) (𝓡 2) ψ p

theorem dmap_eq_dch (hF : Smooth F) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ ψ.source) (v : E 2) : dmap F p v = fderiv ℝ (F ∘ ψ.symm) (ψ p) (dch ψ p v) :=
  dmap_eq_fderiv_read hF hψ hp v

theorem dch_bijective (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ ψ.source) :
    Function.Bijective (dch ψ p) :=
  ⟨(chart_mdifferentiable hψ).mfderiv_injective hp, (chart_mdifferentiable hψ).mfderiv_surjective hp⟩

/-- An immersion read in a chart. -/
theorem injective_read (hF : Imm F) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ ψ.source) : Function.Injective (fderiv ℝ (F ∘ ψ.symm) (ψ p)) := by
  intro v w hvw
  obtain ⟨v', rfl⟩ := (dch_bijective hψ hp).2 v
  obtain ⟨w', rfl⟩ := (dch_bijective hψ hp).2 w
  rw [← dmap_eq_dch hF.1 hψ hp, ← dmap_eq_dch hF.1 hψ hp] at hvw
  exact congrArg _ (hF.2 p hvw)

/-- The normal projection read in a chart. -/
theorem normalProj_eq (hF : Imm F) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ ψ.source) (w : E 4) :
    (normalSpace F p).starProjection w = nproj (fderiv ℝ (F ∘ ψ.symm) (ψ p)) w := by
  have h1 : normalSpace F p = (LinearMap.range (fderiv ℝ (F ∘ ψ.symm) (ψ p)).toLinearMap)ᗮ := by
    rw [normalSpace]
    congr 1
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨dch ψ p v, (dmap_eq_dch hF.1 hψ hp v).symm⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨v', rfl⟩ := (dch_bijective hψ hp).2 v
      exact ⟨v', dmap_eq_dch hF.1 hψ hp v'⟩
  rw [← nproj_eq (injective_read hF hψ hp)]
  simp only [h1]

theorem dch_eq_fderiv (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ ψ.source) :
    dch ψ p = fderiv ℝ (ψ ∘ (chartAt (E 2) p).symm) (chartAt (E 2) p p) := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) ψ p := (chart_mdifferentiable hψ).mdifferentiableAt hp
  have h2 : writtenInExtChartAt (𝓡 2) (𝓡 2) p ψ = ψ ∘ (chartAt (E 2) p).symm := by
    ext x
    simp [writtenInExtChartAt, extChartAt]
  have h3 : dch ψ p = fderivWithin ℝ (writtenInExtChartAt (𝓡 2) (𝓡 2) p ψ) (range (𝓡 2))
      (extChartAt (𝓡 2) p p) := by
    rw [dch, mfderiv, ite_eq_left h1]
    rfl
  rw [h3, h2]
  simp [extChartAt]

/-- The second fundamental form read in any chart. -/
theorem secondForm_eq [IsManifold (𝓡 2) ∞ M] (hF : Imm F)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ ψ.source) (v w : E 2) :
    secondForm F p v w = sform (F ∘ ψ.symm) (ψ p) (dch ψ p v) (dch ψ p w) := by
  have hc : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hpc := mem_chart_source (E 2) p
  have hy : chartAt (E 2) p p ∈ (chartAt (E 2) p).target := (chartAt (E 2) p).map_source hpc
  have hinv : (chartAt (E 2) p).symm (chartAt (E 2) p p) = p := (chartAt (E 2) p).left_inv hpc
  have h1 : F ∘ (chartAt (E 2) p).symm =ᶠ[𝓝 (chartAt (E 2) p p)]
      (F ∘ ψ.symm) ∘ (ψ ∘ (chartAt (E 2) p).symm) := by
    filter_upwards [((chartAt (E 2) p).continuousAt_symm hy).eventually
      (ψ.open_source.mem_nhds (by rwa [hinv]))] with z hz
    simp [ψ.left_inv hz]
  have hτ : ContDiffAt ℝ ∞ (ψ ∘ (chartAt (E 2) p).symm) (chartAt (E 2) p p) :=
    contDiffAt_chart_change hψ hc hy (by rwa [hinv])
  have hval : (ψ ∘ (chartAt (E 2) p).symm) (chartAt (E 2) p p) = ψ p := by simp [hinv]
  have hG : ContDiffAt ℝ ∞ (F ∘ ψ.symm) ((ψ ∘ (chartAt (E 2) p).symm) (chartAt (E 2) p p)) := by
    rw [hval]
    exact (contDiffOn_read hF.1 hψ).contDiffAt (ψ.open_target.mem_nhds (ψ.map_source hp))
  have hinj := injective_read hF hψ hp
  rw [secondForm, secondFormIn, normalProj_eq hF hψ hp, h1.fderiv.fderiv_eq,
    fderiv_fderiv_comp hG hτ, ← nproj_eq hinj, map_add, hval, ← dch_eq_fderiv hψ hp, sform,
    ← nproj_eq hinj]
  have h2 : (LinearMap.range (fderiv ℝ (F ∘ ψ.symm) (ψ p)).toLinearMap)ᗮ.starProjection
      (fderiv ℝ (F ∘ ψ.symm) (ψ p)
        (fderiv ℝ (fderiv ℝ (ψ ∘ (chartAt (E 2) p).symm)) (chartAt (E 2) p p) v w)) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero ⟨_, rfl⟩
  rw [h2, zero_add]

end Form

end SurfaceEmbedding.RealizationCq
