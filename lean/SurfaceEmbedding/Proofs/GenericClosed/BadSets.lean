-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.MeanCurvature
public import SurfaceEmbedding.Proofs.Join

@[expose] public section

/-!
# Small sets of exceptional directions

A map `f` into `ℝ⁴⁺ᵏ` is changed to `f + hᵢ c`, with one coordinate `hᵢ` of a second map and a
constant vector `c`. The vectors `c` that produce a new double point or a new degenerate direction
form a set of dimension less than `4 + k`.
-/

namespace SurfaceEmbedding.GenericClosed

open Set Topology Manifold Filter Module
open scoped Manifold ContDiff ENNReal

section Projections

/-- The first four coordinates of a vector of `ℝ⁴⁺ᵏ`. -/
noncomputable def joinFst (k : ℕ) : E (4 + k) →L[ℝ] E 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => x (Fin.castAdd k i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The last `k` coordinates of a vector of `ℝ⁴⁺ᵏ`. -/
noncomputable def joinSnd (k : ℕ) : E (4 + k) →L[ℝ] E k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => x (Fin.natAdd 4 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem joinFst_apply {k : ℕ} (x : E (4 + k)) (i : Fin 4) :
    joinFst k x i = x (Fin.castAdd k i) := rfl

theorem joinSnd_apply {k : ℕ} (x : E (4 + k)) (i : Fin k) :
    joinSnd k x i = x (Fin.natAdd 4 i) := rfl

theorem join_fst_snd {k : ℕ} (x : E (4 + k)) : join (joinFst k x) (joinSnd k x) = x := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [join, joinFst_apply]
  · simp [join, joinSnd_apply]

end Projections

section Direction

/-- The unit vector of `ℝ²` with angle `θ`. -/
noncomputable def dir (θ : ℝ) : E 2 := Real.cos θ • e 0 + Real.sin θ • e 1

theorem differentiable_dir : Differentiable ℝ dir := by
  unfold dir
  fun_prop

/-- Polar coordinates in `ℝ²`. -/
theorem exists_polar (w : E 2) : ∃ r θ : ℝ, w = r • dir θ := by
  refine ⟨‖(⟨w 0, w 1⟩ : ℂ)‖, Complex.arg ⟨w 0, w 1⟩, ?_⟩
  have h0 := Complex.norm_mul_cos_arg ⟨w 0, w 1⟩
  have h1 := Complex.norm_mul_sin_arg ⟨w 0, w 1⟩
  ext i
  fin_cases i
  · simp [dir, e, h0]
  · simp [dir, e, h1]

end Direction

section Dimension

/-- The image of a set under a differentiable map has at most the dimension of the source. -/
theorem dimH_image_le_finrank {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {G : V → W} {S : Set V}
    (hG : DifferentiableOn ℝ G S) : dimH (G '' S) ≤ finrank ℝ V :=
  hG.dimH_image_le.trans ((dimH_mono (subset_univ S)).trans_eq (Real.dimH_univ_eq_finrank V))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {m n k : ℕ}

/-- The vectors `c` for which `f + hᵢ c` has a double point with different values of `hᵢ`, with the
two points in the domains of the charts `φ` and `ψ`. -/
noncomputable def badPair (f : M → E m) (h : M → E n) (i : Fin n)
    (φ ψ : OpenPartialHomeomorph M (E 2)) : Set (E m) :=
  (fun z : E 2 × E 2 => ((h ∘ φ.symm) z.1 i - (h ∘ ψ.symm) z.2 i)⁻¹ •
      ((f ∘ ψ.symm) z.2 - (f ∘ φ.symm) z.1)) ''
    {z | z.1 ∈ φ.target ∧ z.2 ∈ ψ.target ∧ (h ∘ φ.symm) z.1 i - (h ∘ ψ.symm) z.2 i ≠ 0}

theorem dimH_badPair_le {f : M → E m} {h : M → E n} (hf : Smooth f) (hh : Smooth h) (i : Fin n)
    {φ ψ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) : dimH (badPair f h i φ ψ) ≤ 4 := by
  set S : Set (E 2 × E 2) :=
    {z | z.1 ∈ φ.target ∧ z.2 ∈ ψ.target ∧ (h ∘ φ.symm) z.1 i - (h ∘ ψ.symm) z.2 i ≠ 0} with hS
  have m1 : MapsTo Prod.fst S φ.target := fun z hz => hz.1
  have m2 : MapsTo Prod.snd S ψ.target := fun z hz => hz.2.1
  have f1 : DifferentiableOn ℝ (fun z : E 2 × E 2 => (f ∘ φ.symm) z.1) S :=
    ((contDiffOn_read hf hφ).differentiableOn (by simp)).comp differentiableOn_fst m1
  have f2 : DifferentiableOn ℝ (fun z : E 2 × E 2 => (f ∘ ψ.symm) z.2) S :=
    ((contDiffOn_read hf hψ).differentiableOn (by simp)).comp differentiableOn_snd m2
  have h1 : DifferentiableOn ℝ (fun z : E 2 × E 2 => (h ∘ φ.symm) z.1) S :=
    ((contDiffOn_read hh hφ).differentiableOn (by simp)).comp differentiableOn_fst m1
  have h2 : DifferentiableOn ℝ (fun z : E 2 × E 2 => (h ∘ ψ.symm) z.2) S :=
    ((contDiffOn_read hh hψ).differentiableOn (by simp)).comp differentiableOn_snd m2
  have h3 := ((differentiableOn_euclidean.1 h1 i).sub (differentiableOn_euclidean.1 h2 i)).inv
    fun z hz => hz.2.2
  refine (dimH_image_le_finrank (h3.smul (f2.sub f1))).trans ?_
  simp only [finrank_prod, finrank_euclideanSpace, Fintype.card_fin]
  norm_num

/-- The vectors `c` for which the first four coordinates of `f + hᵢ c` have a derivative that
vanishes on a vector on which `dhᵢ` does not vanish, at a point of the domain of the chart `φ`. -/
noncomputable def badDir (f : M → E (4 + k)) (h : M → E n) (i : Fin n)
    (φ : OpenPartialHomeomorph M (E 2)) : Set (E (4 + k)) :=
  (fun z : (E 2 × ℝ) × E k => joinPair k
      (-(fderiv ℝ (h ∘ φ.symm) z.1.1 (dir z.1.2) i)⁻¹ •
        joinFst k (fderiv ℝ (f ∘ φ.symm) z.1.1 (dir z.1.2)), z.2)) ''
    {z | z.1.1 ∈ φ.target ∧ fderiv ℝ (h ∘ φ.symm) z.1.1 (dir z.1.2) i ≠ 0}

/-- The derivative of a map read in a chart, on the vector with angle `θ`. -/
theorem differentiableOn_fderiv_dir {f : M → E m} (hf : Smooth f)
    {φ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    {S : Set ((E 2 × ℝ) × E k)} (hS : ∀ z ∈ S, z.1.1 ∈ φ.target) :
    DifferentiableOn ℝ (fun z : (E 2 × ℝ) × E k => fderiv ℝ (f ∘ φ.symm) z.1.1 (dir z.1.2)) S := by
  have h1 : DifferentiableOn ℝ (fderiv ℝ (f ∘ φ.symm)) φ.target :=
    ((contDiffOn_read hf hφ).fderiv_of_isOpen (m := ∞) φ.open_target
      (by simp)).differentiableOn (by simp)
  have h2 : DifferentiableOn ℝ (fun z : (E 2 × ℝ) × E k => fderiv ℝ (f ∘ φ.symm) z.1.1) S :=
    h1.comp (differentiable_fst.comp differentiable_fst).differentiableOn hS
  have h3 : Differentiable ℝ (fun z : (E 2 × ℝ) × E k => dir z.1.2) :=
    differentiable_dir.comp (differentiable_snd.comp differentiable_fst)
  exact h2.clm_apply h3.differentiableOn

theorem dimH_badDir_le {f : M → E (4 + k)} {h : M → E n} (hf : Smooth f) (hh : Smooth h) (i : Fin n)
    {φ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) :
    dimH (badDir f h i φ) ≤ (3 + k : ℕ) := by
  set S : Set ((E 2 × ℝ) × E k) :=
    {z | z.1.1 ∈ φ.target ∧ fderiv ℝ (h ∘ φ.symm) z.1.1 (dir z.1.2) i ≠ 0} with hS
  have hm : ∀ z ∈ S, z.1.1 ∈ φ.target := fun z hz => hz.1
  have f1 := (joinFst k).differentiable.comp_differentiableOn (differentiableOn_fderiv_dir hf hφ hm)
  have h1 := differentiableOn_euclidean.1 (differentiableOn_fderiv_dir hh hφ hm) i
  have h2 := (h1.inv fun z hz => hz.2).neg.smul f1
  have h3 := (joinPair k).differentiable.comp_differentiableOn (h2.prodMk differentiableOn_snd)
  refine (dimH_image_le_finrank h3).trans ?_
  simp only [finrank_prod, finrank_euclideanSpace, Fintype.card_fin, finrank_self]
  norm_num

end Dimension

section Generic

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  [SecondCountableTopology M] {n k : ℕ}

/-- For a dense set of vectors `c`, a double point of `f + hᵢ c` is a double point of `hᵢ` and a
degenerate direction of its first four coordinates is a degenerate direction of `hᵢ`. -/
theorem exists_generic_vector (hk : 1 ≤ k) {f : M → E (4 + k)} {h : M → E n} (hf : Smooth f)
    (hh : Smooth h) (i : Fin n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : E (4 + k), ‖c‖ < δ ∧
      (∀ p q, f p + h p i • c = f q + h q i • c → h p i = h q i) ∧
      ∀ p (v : TangentSpace (𝓡 2) p),
        joinFst k (dmap f p v + dmap h p v i • c) = 0 → dmap h p v i = 0 := by
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.countable_cover_nhds
    fun p : M => (chartAt (E 2) p).open_source.mem_nhds (mem_chart_source (E 2) p)
  have hat : ∀ p : M, chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    IsManifold.chart_mem_maximalAtlas
  have hcov : ∀ p : M, ∃ a ∈ t, p ∈ (chartAt (E 2) a).source := fun p => by
    simpa using ht.ge (mem_univ p)
  set B₁ : Set (E (4 + k)) :=
    ⋃ a ∈ t, ⋃ b ∈ t, badPair f h i (chartAt (E 2) a) (chartAt (E 2) b) with hB₁
  set B₂ : Set (E (4 + k)) := ⋃ a ∈ t, badDir f h i (chartAt (E 2) a) with hB₂
  have d₁ : dimH B₁ ≤ (3 + k : ℕ) := by
    rw [hB₁, dimH_bUnion htc]
    refine iSup₂_le fun a _ => ?_
    rw [dimH_bUnion htc]
    refine iSup₂_le fun b _ => (dimH_badPair_le hf hh i (hat a) (hat b)).trans ?_
    exact_mod_cast (by omega : 4 ≤ 3 + k)
  have d₂ : dimH B₂ ≤ (3 + k : ℕ) := by
    rw [hB₂, dimH_bUnion htc]
    exact iSup₂_le fun a _ => dimH_badDir_le hf hh i (hat a)
  have hd : dimH (B₁ ∪ B₂) < finrank ℝ (E (4 + k)) := by
    rw [dimH_union, finrank_euclideanSpace, Fintype.card_fin]
    refine (max_le d₁ d₂).trans_lt ?_
    exact_mod_cast (by omega : 3 + k < 4 + k)
  obtain ⟨c, hcB, hc⟩ := (dense_compl_of_dimH_lt_finrank hd).exists_dist_lt 0 hδ
  rw [dist_comm, dist_zero_right] at hc
  refine ⟨c, hc, fun p q hpq => ?_, fun p v hv => ?_⟩
  · by_contra hne
    obtain ⟨a, ha, hpa⟩ := hcov p
    obtain ⟨b, hb, hqb⟩ := hcov q
    have hne' : h p i - h q i ≠ 0 := sub_ne_zero.mpr hne
    refine hcB (Or.inl (mem_biUnion ha (mem_biUnion hb ?_)))
    refine ⟨(chartAt (E 2) a p, chartAt (E 2) b q),
      ⟨(chartAt (E 2) a).map_source hpa, (chartAt (E 2) b).map_source hqb, ?_⟩, ?_⟩
    · simpa [(chartAt (E 2) a).left_inv hpa, (chartAt (E 2) b).left_inv hqb] using hne'
    · simp only [Function.comp_apply, (chartAt (E 2) a).left_inv hpa,
        (chartAt (E 2) b).left_inv hqb]
      have h1 : f q - f p = (h p i - h q i) • c := by
        rw [sub_smul, sub_eq_sub_iff_add_eq_add]
        exact hpq.symm.trans (add_comm _ _)
      rw [h1, inv_smul_smul₀ hne']
  · by_contra hne
    obtain ⟨a, ha, hpa⟩ := hcov p
    obtain ⟨r, θ, hr⟩ := exists_polar (mfderiv (𝓡 2) (𝓡 2) (chartAt (E 2) a) p v)
    have hfv := dmap_eq_fderiv_read hf (hat a) hpa v
    have hhv := dmap_eq_fderiv_read hh (hat a) hpa v
    rw [hr, map_smul] at hfv hhv
    set y := fderiv ℝ (f ∘ (chartAt (E 2) a).symm) (chartAt (E 2) a p) (dir θ) with hy
    set s := fderiv ℝ (h ∘ (chartAt (E 2) a).symm) (chartAt (E 2) a p) (dir θ) with hs
    have hsi : dmap h p v i = r * s i := by rw [hhv]; rfl
    rw [hsi] at hne hv
    have hr0 : r ≠ 0 := left_ne_zero_of_mul hne
    have hs0 : s i ≠ 0 := right_ne_zero_of_mul hne
    have h1 : joinFst k y + s i • joinFst k c = 0 := by
      have h2 : r • (joinFst k y + s i • joinFst k c) = 0 := by
        rw [← hv, hfv, map_add, map_smul, map_smul, smul_add, smul_smul]
      exact (smul_eq_zero.mp h2).resolve_left hr0
    refine hcB (Or.inr (mem_biUnion ha ?_))
    refine ⟨((chartAt (E 2) a p, θ), joinSnd k c), ⟨(chartAt (E 2) a).map_source hpa, hs0⟩, ?_⟩
    change joinPair k (-(s i)⁻¹ • joinFst k y, joinSnd k c) = c
    have h3 : -(s i)⁻¹ • joinFst k y = joinFst k c := by
      rw [eq_neg_of_add_eq_zero_left h1, neg_smul_neg, inv_smul_smul₀ hs0]
    rw [h3, joinPair_apply, join_fst_snd]

end Generic

end SurfaceEmbedding.GenericClosed
