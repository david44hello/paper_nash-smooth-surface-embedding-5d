-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.TensorBasics
public import SurfaceEmbedding.Proofs.Join
public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Charts

@[expose] public section

/-!
# Small changes of the extra coordinates

On a closed surface let `F` be an immersion with an embedded and strictly short lift `(F, w)`. If
`w'` is `C¹`-close to `w`, then the lift `(F, w')` is again an embedding and strictly short.
-/

namespace SurfaceEmbedding.ClosedStarting

open Set Topology Manifold Filter
open scoped Manifold ContDiff

section Injective

/-- A smooth map of the plane with injective derivative at a point is injective near it. -/
theorem exists_injOn_nhds_plane {n : ℕ} {G : E 2 → E n} {x : E 2} (hG : ContDiffAt ℝ ∞ G x)
    (hinj : Function.Injective (fderiv ℝ G x)) : ∃ V ∈ 𝓝 x, InjOn G V := by
  obtain ⟨L, hL⟩ := (fderiv ℝ G x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  have h1 : HasStrictFDerivAt G (fderiv ℝ G x) x := hG.hasStrictFDerivAt (by simp)
  have h2 : HasStrictFDerivAt (fun y => L.toContinuousLinearMap (G y))
      ((ContinuousLinearEquiv.refl ℝ (E 2) : E 2 ≃L[ℝ] E 2) : E 2 →L[ℝ] E 2) x := by
    refine (L.toContinuousLinearMap.hasStrictFDerivAt.comp x h1).congr_fderiv ?_
    ext v : 1
    exact LinearMap.congr_fun hL v
  refine ⟨_, (h2.toOpenPartialHomeomorph _).open_source.mem_nhds
    h2.mem_toOpenPartialHomeomorph_source, fun y hy z hz hyz => ?_⟩
  refine (h2.toOpenPartialHomeomorph _).injOn hy hz ?_
  exact congrArg L.toContinuousLinearMap hyz

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] {k : ℕ}

/-- An immersion is locally injective. -/
theorem exists_injOn_nhds {n : ℕ} {F : M → E n} (hF : Imm F) (p : M) : ∃ V ∈ 𝓝 p, InjOn F V := by
  set φ := chartAt (E 2) p with hφ
  have hp : p ∈ φ.source := mem_chart_source _ p
  have hG : ContDiffAt ℝ ∞ (F ∘ φ.symm) (φ p) :=
    (Oblique.contDiffOn_read hF.1 (IsManifold.chart_mem_maximalAtlas p)).contDiffAt
      (φ.open_target.mem_nhds (φ.map_source hp))
  have hinj : Function.Injective (fderiv ℝ (F ∘ φ.symm) (φ p)) := fun v v' h =>
    hF.2 p (by rw [Oblique.dmap_eq_fderiv hF.1 p v, Oblique.dmap_eq_fderiv hF.1 p v']; exact h)
  obtain ⟨V, hV, hi⟩ := exists_injOn_nhds_plane hG hinj
  refine ⟨φ.source ∩ φ ⁻¹' V, inter_mem (φ.open_source.mem_nhds hp)
    ((φ.continuousAt hp).preimage_mem_nhds hV), fun q hq q' hq' h => ?_⟩
  refine φ.injOn hq.1 hq'.1 (hi hq.2 hq'.2 ?_)
  simpa [φ.left_inv hq.1, φ.left_inv hq'.1] using h

/-- The points that `F` identifies have a positive distance in the extra coordinates. -/
theorem exists_separation [T2Space M] [CompactSpace M] {F : M → E 4} {w : M → E k}
    (hF : LiftEmb w F) :
    ∃ η > 0, ∀ p q, p ≠ q → F p = F q → η ≤ dist (w p) (w q) := by
  choose V hV hi using exists_injOn_nhds hF.1
  set O : Set (M × M) := ⋃ p, interior (V p) ×ˢ interior (V p) with hO
  have hOo : IsOpen O := isOpen_iUnion fun p => isOpen_interior.prod isOpen_interior
  have hFc : Continuous F := hF.1.1.continuous
  have hwc : Continuous w := (continuous_snd.comp hF.2.continuous :)
  set S : Set (M × M) := {z | F z.1 = F z.2} ∩ Oᶜ with hS
  have hSc : IsCompact S :=
    ((isClosed_eq (hFc.comp continuous_fst) (hFc.comp continuous_snd)).inter
      hOo.isClosed_compl).isCompact
  have hmem : ∀ p q, p ≠ q → F p = F q → (p, q) ∈ S := by
    refine fun p q hne h => ⟨h, fun hpq => ?_⟩
    obtain ⟨r, h1, h2⟩ := mem_iUnion.mp hpq
    exact hne (hi r (interior_subset h1) (interior_subset h2) h)
  have hpos : ∀ z ∈ S, 0 < dist (w z.1) (w z.2) := by
    refine fun z hz => dist_pos.mpr fun h => hz.2 ?_
    have h1 : z.1 = z.2 := hF.2.injective (Prod.ext hz.1 h)
    refine mem_iUnion.mpr ⟨z.1, mem_interior_iff_mem_nhds.mpr (hV _), ?_⟩
    rw [← h1]
    exact mem_interior_iff_mem_nhds.mpr (hV _)
  rcases S.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun p q h1 h2 => absurd (hmem p q h1 h2) (he ▸ notMem_empty _)⟩
  · obtain ⟨z, hz, hmin⟩ := hSc.exists_isMinOn hne
      ((hwc.comp continuous_fst).dist (hwc.comp continuous_snd)).continuousOn
    exact ⟨dist (w z.1) (w z.2), hpos z hz, fun p q h1 h2 =>
      isMinOn_iff.mp hmin (p, q) (hmem p q h1 h2)⟩

/-- A uniformly small change of the extra coordinates keeps the lift embedded. -/
theorem exists_liftEmb_of_close [T2Space M] [CompactSpace M] {F : M → E 4} {w : M → E k}
    (hF : LiftEmb w F) :
    ∃ δ > 0, ∀ w' : M → E k, Smooth w' → (∀ p, dist (w' p) (w p) < δ) → LiftEmb w' F := by
  obtain ⟨η, hη, h⟩ := exists_separation hF
  refine ⟨η / 2, by positivity, fun w' hw' hd => ⟨hF.1, ?_⟩⟩
  refine ((hF.1.1.continuous.prodMk hw'.continuous).isClosedEmbedding fun p q hpq => ?_).isEmbedding
  by_contra hne
  have h1 : F p = F q := congrArg Prod.fst hpq
  have h2 : w' p = w' q := congrArg Prod.snd hpq
  have h3 := h p q hne h1
  have h4 := dist_triangle_left (w p) (w q) (w' p)
  have h5 := hd p
  have h6 := hd q
  rw [← h2] at h6
  linarith

end Injective

section Short

/-- The square of the norm of a sum with a small second term. -/
theorem norm_add_sq_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x d : V}
    {G δ : ℝ} (hG : 0 ≤ G) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hx : ‖x‖ ^ 2 ≤ G)
    (hd : ‖d‖ ^ 2 ≤ δ ^ 2 * G) :
    ‖x + d‖ ^ 2 ≤ ‖x‖ ^ 2 + 3 * δ * G := by
  have h1 : (‖x‖ * ‖d‖) ^ 2 ≤ (δ * G) ^ 2 := by
    calc (‖x‖ * ‖d‖) ^ 2 = ‖x‖ ^ 2 * ‖d‖ ^ 2 := by ring
      _ ≤ G * (δ ^ 2 * G) := mul_le_mul hx hd (by positivity) hG
      _ = (δ * G) ^ 2 := by ring
  have h2 : ‖x‖ * ‖d‖ ≤ δ * G := le_of_sq_le_sq h1 (by positivity)
  have h3 : δ ^ 2 * G ≤ δ * G := by
    refine mul_le_mul_of_nonneg_right ?_ hG
    nlinarith
  have h4 : ‖x + d‖ ^ 2 ≤ (‖x‖ + ‖d‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x d) 2
  nlinarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] {k : ℕ}

theorem short_join_iff {g : Met M} {F : M → E 4} {w : M → E k} (hF : Smooth F) (hw : Smooth w) :
    Short g (fun p => join (F p) (w p)) ↔ ∀ p (v : TangentSpace (𝓡 2) p), v ≠ 0 →
      ‖dmap F p v‖ ^ 2 + ‖dmap w p v‖ ^ 2 < g.inner p v v := by
  refine ⟨fun h p v hv => ?_, fun h => ⟨smooth_join hF hw, fun p v hv => ?_⟩⟩
  · have h1 := h.2 p v hv
    rwa [dmap_join hF hw, inner_join, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  · rw [dmap_join hF hw, inner_join, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact h p v hv

/-- On a closed surface strict shortness is uniform. -/
theorem exists_short_gap [CompactSpace M] {g : Met M} {n : ℕ} {f : M → E n} (hf : Short g f) :
    ∃ C > 0, ∀ p (v : TangentSpace (𝓡 2) p),
      g.inner p v v ≤ C * (g.inner p v v - ‖dmap f p v‖ ^ 2) := by
  obtain ⟨g', hg'⟩ := exists_met ((isSmoothSym_met g).sub (isSmoothSym_gam hf.1))
    fun p v hv => sub_pos.mpr (hf.2 p v hv)
  obtain ⟨C, hC, h⟩ := exists_bound_of_compact g' (isSmoothSym_met g)
  refine ⟨C, hC, fun p v => ?_⟩
  have h1 := (le_abs_self _).trans (h p v)
  rw [hg'] at h1
  rw [← real_inner_self_eq_norm_sq]
  exact h1

/-- A `C¹`-small change of the extra coordinates keeps the lift strictly short. -/
theorem exists_short_of_close [CompactSpace M] {g : Met M} {F : M → E 4} {w : M → E k}
    (hF : Smooth F) (hw : Smooth w) (hs : Short g fun p => join (F p) (w p)) :
    ∃ δ > 0, ∀ w' : M → E k, Smooth w' →
      (∀ p (v : TangentSpace (𝓡 2) p), ‖dmap w' p v - dmap w p v‖ ^ 2 ≤ δ ^ 2 * g.inner p v v) →
      Short g fun p => join (F p) (w' p) := by
  obtain ⟨C, hC, h⟩ := exists_short_gap hs
  refine ⟨min 1 (1 / (4 * C)), by positivity, fun w' hw' hd => ?_⟩
  set δ := min 1 (1 / (4 * C)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδC : δ * (4 * C) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  rw [short_join_iff hF hw']
  intro p v hv
  have hg := g.pos p v hv
  have h1 := (short_join_iff hF hw).mp hs p v hv
  have h2 := h p v
  rw [dmap_join hF hw, norm_join_sq] at h2
  have h3 := norm_add_sq_le (x := dmap w p v) (d := dmap w' p v - dmap w p v) hg.le hδ0.le
    (min_le_left _ _) (by nlinarith [sq_nonneg ‖dmap F p v‖]) (hd p v)
  rw [add_sub_cancel] at h3
  set T := g.inner p v v - (‖dmap F p v‖ ^ 2 + ‖dmap w p v‖ ^ 2) with hT
  have hT0 : 0 < T := sub_pos.mpr h1
  have h4 : 3 * δ * g.inner p v v < T := by
    calc 3 * δ * g.inner p v v ≤ 3 * δ * (C * T) := by gcongr
      _ = 3 / 4 * (δ * (4 * C)) * T := by ring
      _ ≤ 3 / 4 * 1 * T := by gcongr
      _ < T := by linarith
  linarith

end Short

end SurfaceEmbedding.ClosedStarting
