-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.TensorBasics

@[expose] public section

/-!
# The normal projection and the second fundamental form in an arbitrary chart
-/

namespace SurfaceEmbedding.Jets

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

theorem inner_nproj {A : E 2 →L[ℝ] E n} (hA : Function.Injective A) (v : E 2) (w : E n) :
    inner ℝ (A v) (nproj A w) = 0 := by
  rw [← nproj_eq hA]
  exact Submodule.inner_right_of_mem_orthogonal (K := LinearMap.range A.toLinearMap) ⟨v, rfl⟩
    (Submodule.starProjection_apply_mem _ _)

theorem nproj_add (A : E 2 →L[ℝ] E n) (w w' : E n) : nproj A (w + w') = nproj A w + nproj A w' := by
  simp only [nproj, inner_add_left]
  module

theorem nproj_smul (A : E 2 →L[ℝ] E n) (c : ℝ) (w : E n) : nproj A (c • w) = c • nproj A w := by
  simp only [nproj, real_inner_smul_left]
  module

/-- A vector orthogonal to the columns is fixed. -/
theorem nproj_of_normal {A : E 2 →L[ℝ] E n} {w : E n} (h : ∀ v, inner ℝ (A v) w = 0) :
    nproj A w = w := by
  simp only [nproj, real_inner_comm (A _) w, h]
  simp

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

section Form

/-- The second fundamental form of a map on the plane. -/
noncomputable def sform (G : E 2 → E 4) (x v w : E 2) : E 4 :=
  nproj (fderiv ℝ G x) (fderiv ℝ (fderiv ℝ G) x v w)

theorem sform_congr {G G' : E 2 → E 4} {x : E 2} (h : G =ᶠ[𝓝 x] G') (v w : E 2) :
    sform G x v w = sform G' x v w := by
  rw [sform, sform, h.fderiv_eq, h.fderiv.fderiv_eq]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The derivative of a chart at a point, read in the preferred chart there. -/
noncomputable def dch (ψ : OpenPartialHomeomorph M (E 2)) (p : M) : E 2 →L[ℝ] E 2 :=
  mfderiv (𝓡 2) (𝓡 2) ψ p

variable {F : M → E 4} {ψ : OpenPartialHomeomorph M (E 2)} {p : M}

theorem dmap_eq_dch {n : ℕ} {F : M → E n} (hF : Smooth F) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ ψ.source) (v : E 2) : dmap F p v = fderiv ℝ (F ∘ ψ.symm) (ψ p) (dch ψ p v) :=
  dmap_eq_fderiv_read hF hψ hp v

theorem dch_bijective (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ ψ.source) :
    Function.Bijective (dch ψ p) :=
  ⟨(chart_mdifferentiable hψ).mfderiv_injective hp, (chart_mdifferentiable hψ).mfderiv_surjective hp⟩

/-- An immersion read in a chart. -/
theorem injective_read {n : ℕ} {F : M → E n} (hF : Imm F) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ ψ.source) : Function.Injective (fderiv ℝ (F ∘ ψ.symm) (ψ p)) := by
  intro v w hvw
  obtain ⟨v', rfl⟩ := (dch_bijective hψ hp).2 v
  obtain ⟨w', rfl⟩ := (dch_bijective hψ hp).2 w
  rw [← dmap_eq_dch hF.1 hψ hp, ← dmap_eq_dch hF.1 hψ hp] at hvw
  exact congrArg _ (hF.2 p hvw)

/-- The normal plane read in a chart. -/
theorem normalSpace_eq (hF : Smooth F) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ ψ.source) :
    normalSpace F p = (LinearMap.range (fderiv ℝ (F ∘ ψ.symm) (ψ p)).toLinearMap)ᗮ := by
  rw [normalSpace]
  congr 1
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨dch ψ p v, (dmap_eq_dch hF hψ hp v).symm⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨v', rfl⟩ := (dch_bijective hψ hp).2 v
    exact ⟨v', dmap_eq_dch hF hψ hp v'⟩

/-- The normal projection read in a chart. -/
theorem normalProj_eq (hF : Imm F) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ ψ.source) (w : E 4) :
    (normalSpace F p).starProjection w = nproj (fderiv ℝ (F ∘ ψ.symm) (ψ p)) w := by
  rw [← nproj_eq (injective_read hF hψ hp)]
  simp only [normalSpace_eq hF.1 hψ hp]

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
    fderiv_fderiv_comp hG hτ, nproj_add, hval, ← dch_eq_fderiv hψ hp, sform, ← nproj_eq hinj]
  have h2 : (LinearMap.range (fderiv ℝ (F ∘ ψ.symm) (ψ p)).toLinearMap)ᗮ.starProjection
      (fderiv ℝ (F ∘ ψ.symm) (ψ p)
        (fderiv ℝ (fderiv ℝ (ψ ∘ (chartAt (E 2) p).symm)) (chartAt (E 2) p p) v w)) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero ⟨_, rfl⟩
  rw [h2, zero_add]

/-- The second fundamental form is nonzero exactly if this holds in one chart. -/
theorem exists_secondForm_ne_zero [IsManifold (𝓡 2) ∞ M] (hF : Imm F)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ ψ.source) :
    (∃ v w, secondForm F p v w ≠ 0) ↔ ∃ v w, sform (F ∘ ψ.symm) (ψ p) v w ≠ 0 := by
  constructor
  · rintro ⟨v, w, h⟩
    exact ⟨_, _, by rwa [secondForm_eq hF hψ hp] at h⟩
  · rintro ⟨v, w, h⟩
    obtain ⟨v', rfl⟩ := (dch_bijective hψ hp).2 v
    obtain ⟨w', rfl⟩ := (dch_bijective hψ hp).2 w
    exact ⟨v', w', by rwa [secondForm_eq hF hψ hp]⟩

theorem inner_dmap_secondForm (F : M → E 4) (p : M) (u : TangentSpace (𝓡 2) p) (v w : E 2) :
    inner ℝ (dmap F p u) (secondForm F p v w) = 0 :=
  Submodule.inner_right_of_mem_orthogonal (K := LinearMap.range (dmap F p).toLinearMap) ⟨u, rfl⟩
    (Submodule.starProjection_apply_mem _ _)

/-- Maps that agree near a point have the same second form there. -/
theorem secondForm_congr {F F' : M → E 4} (h : F =ᶠ[𝓝 p] F') (v w : E 2) :
    secondForm F p v w = secondForm F' p v w := by
  have h0 : dmap F p = dmap F' p := h.mfderiv_eq
  have h1 : F ∘ (chartAt (E 2) p).symm =ᶠ[𝓝 (chartAt (E 2) p p)]
      F' ∘ (chartAt (E 2) p).symm := by
    have h2 := (chartAt (E 2) p).continuousAt_symm (mem_chart_target (E 2) p)
    rw [ContinuousAt, (chartAt (E 2) p).left_inv (mem_chart_source _ p)] at h2
    exact h2.eventually h
  simp only [secondForm, secondFormIn, normalSpace, h0]
  rw [h1.fderiv.fderiv_eq]

end Form

section Transport

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {F n : M → E 4} {U : Set M}

omit [IsManifold (𝓡 2) ∞ M] in
theorem transport_congr {F F' : M → E 4} {p : M} (h : F =ᶠ[𝓝 p] F') :
    transport F n p = transport F' n p := by
  have h0 : dmap F p = dmap F' p := h.mfderiv_eq
  simp only [transport, normalSpace, h0]

omit [IsManifold (𝓡 2) ∞ M] in
/-- A unit normal is its own projection. -/
theorem transport_self {p : M} (h : ∀ v : TangentSpace (𝓡 2) p, inner ℝ (dmap F p v) (n p) = 0)
    (h1 : ‖n p‖ = 1) : transport F n p = n p := by
  have h2 : (normalSpace F p).starProjection (n p) = n p := by
    refine Submodule.starProjection_eq_self_iff.2 ?_
    rw [normalSpace, Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    exact h v
  rw [transport, h2, h1, inv_one, one_smul]

omit [IsManifold (𝓡 2) ∞ M] in
theorem inner_transport {p : M} (v : TangentSpace (𝓡 2) p) :
    inner ℝ (dmap F p v) (transport F n p) = 0 := by
  have h : inner ℝ (dmap F p v) ((normalSpace F p).starProjection (n p)) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (K := LinearMap.range (dmap F p).toLinearMap) ⟨v, rfl⟩
      (Submodule.starProjection_apply_mem _ _)
  rw [transport, real_inner_smul_right, h, mul_zero]

/-- The transported normal is a smooth unit normal where the projection does not vanish. -/
theorem isUnitNormalOn_transport (hF : Imm F) (hU : IsOpen U)
    (hn : ContMDiffOn (𝓡 2) (𝓡 4) ∞ n U)
    (h0 : ∀ p ∈ U, (normalSpace F p).starProjection (n p) ≠ 0) :
    IsUnitNormalOn F (transport F n) U := by
  refine ⟨⟨fun p hp => ContMDiffAt.contMDiffWithinAt ?_, fun p _ v => inner_transport v⟩,
    fun p hp => ?_⟩
  · set ψ := chartAt (E 2) p with hψ'
    have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
    have hps : p ∈ ψ.source := mem_chart_source (E 2) p
    have hx : ψ p ∈ ψ.target := ψ.map_source hps
    set N : E 2 → E 4 := fun x => nproj (fderiv ℝ (F ∘ ψ.symm) x) (n (ψ.symm x)) with hN
    have hG : ContDiffAt ℝ ∞ (F ∘ ψ.symm) (ψ p) :=
      (contDiffOn_read hF.1 hψ).contDiffAt (ψ.open_target.mem_nhds hx)
    have hnn : ContDiffAt ℝ ∞ (fun x => n (ψ.symm x)) (ψ p) := by
      refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (ψ p) (g := n) (f := ψ.symm) ?_
        (contMDiffAt_symm_of_mem_maximalAtlas hψ hx))
      rw [ψ.left_inv hps]
      exact hn.contMDiffAt (hU.mem_nhds hp)
    have h1 : ContDiffAt ℝ ∞ N (ψ p) :=
      ContDiffAt.comp (ψ p) (g := fun z : (E 2 →L[ℝ] E 4) × E 4 => nproj z.1 z.2)
        (f := fun x => (fderiv ℝ (F ∘ ψ.symm) x, n (ψ.symm x)))
        (contDiffAt_nproj (injective_read hF hψ hps) (n (ψ.symm (ψ p))))
        ((contDiffAt_fderiv hG).prodMk hnn)
    have h2 : N (ψ p) ≠ 0 := by
      have := h0 p hp
      rw [normalProj_eq hF hψ hps] at this
      simpa only [hN, ψ.left_inv hps] using this
    have h3 : ContDiffAt ℝ ∞ (fun x => ‖N x‖⁻¹ • N x) (ψ p) :=
      ((h1.norm ℝ h2).inv (norm_ne_zero_iff.2 h2)).smul h1
    have h4 : transport F n =ᶠ[𝓝 p] (fun x => ‖N x‖⁻¹ • N x) ∘ ψ := by
      filter_upwards [ψ.open_source.mem_nhds hps] with q hq
      simp only [transport, normalProj_eq hF hψ hq, hN, Function.comp_apply, ψ.left_inv hq]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h4
    exact ContMDiffAt.comp p h3.contMDiffAt (contMDiffAt_of_mem_maximalAtlas hψ hps)
  · rw [transport, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 p hp))]

omit [IsManifold (𝓡 2) ∞ M] in
/-- The pairing with the transported normal has the sign of the pairing with the normal. -/
theorem inner_transport_of_normal {p : M} {A : E 4} (hA : A ∈ normalSpace F p) :
    inner ℝ A (transport F n p) =
      ‖(normalSpace F p).starProjection (n p)‖⁻¹ * inner ℝ A (n p) := by
  rw [transport, real_inner_smul_right]
  congr 1
  have h1 := Submodule.starProjection_eq_self_iff.2 hA
  rw [← Submodule.inner_starProjection_left_eq_right, h1]

omit [IsManifold (𝓡 2) ∞ M] in
/-- A map whose derivative changes by at most one third keeps the projection of a unit normal
nonzero. -/
theorem normalProj_ne_zero {F' : M → E 4} {p : M}
    (h : ∀ v : TangentSpace (𝓡 2) p, inner ℝ (dmap F p v) (n p) = 0) (h1 : ‖n p‖ = 1)
    (hc : ∀ v : TangentSpace (𝓡 2) p, ‖dmap F' p v - dmap F p v‖ ≤ 1 / 3 * ‖dmap F p v‖) :
    (normalSpace F' p).starProjection (n p) ≠ 0 := by
  intro h0
  rw [normalSpace, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at h0
  obtain ⟨v, hv⟩ := h0
  have hv' : dmap F' p v = n p := hv
  have h2 := hc v
  have h3 : inner ℝ (dmap F' p v - dmap F p v) (n p) = 1 := by
    rw [inner_sub_left, h v, hv', real_inner_self_eq_norm_sq, h1]
    norm_num
  have h4 := real_inner_le_norm (dmap F' p v - dmap F p v) (n p)
  rw [h3, h1, mul_one] at h4
  have h5 := norm_sub_norm_le (dmap F p v) (dmap F' p v)
  rw [hv', h1, norm_sub_rev, ← hv'] at h5
  linarith

end Transport

/-- A locally finite family of compact sets in charts with positive bounds, with any index type. -/
structure Net (M : Type*) [TopologicalSpace M] [ChartedSpace (E 2) M] (κ : Type*) where
  chart : κ → OpenPartialHomeomorph M (E 2)
  chart_mem : ∀ k, chart k ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M
  K : κ → Set (E 2)
  isCompact_K : ∀ k, IsCompact (K k)
  K_subset : ∀ k, K k ⊆ (chart k).target
  locallyFinite : LocallyFinite fun k => (chart k).symm '' K k
  bound : κ → ℝ
  bound_pos : ∀ k, 0 < bound k

section Net

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {κ : Type*}

/-- Two maps are close in the fine `C¹` topology. -/
def Net.Close {n : ℕ} (N : Net M κ) (f f' : M → E n) : Prop :=
  ∀ k, ∀ x ∈ N.K k, ‖f' ((N.chart k).symm x) - f ((N.chart k).symm x)‖ < N.bound k ∧
    ‖fderiv ℝ (f' ∘ (N.chart k).symm) x - fderiv ℝ (f ∘ (N.chart k).symm) x‖ < N.bound k

/-- The family of a `FineBound`. -/
def ofFine (β : FineBound M) : Net M ℕ :=
  ⟨β.chart, β.chart_mem, β.K, β.isCompact_K, β.K_subset, β.locallyFinite, β.bound, β.bound_pos⟩

theorem close_ofFine {n : ℕ} (β : FineBound M) (f f' : M → E n) :
    (ofFine β).Close f f' ↔ β.MapClose f f' := Iff.rfl

end Net

end SurfaceEmbedding.Jets
