-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Asymptotics
public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Embed
public import SurfaceEmbedding.Proofs.OpenStep.Converge

@[expose] public section

/-!
# Lifts stay embedded under a small change on a compact set

The surface need not be compact, and the image of the old lift need not be closed. The part where the map
changes has positive distance from the image of the complement of a compact neighbourhood.
-/

namespace SurfaceEmbedding.OpenStep

open Set Topology Manifold Filter
open scoped Manifold ContDiff

section Topology

variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] {L L' : X → Y} {K K' : Set X}

/-- An embedding separates a compact set from the complement of a neighbourhood. -/
theorem exists_separation (hL : IsEmbedding L) (hK : IsCompact K) (hKK' : K ⊆ interior K') :
    ∃ δ > 0, ∀ p ∈ K, ∀ q ∉ K', δ ≤ dist (L p) (L q) := by
  have hdisj : Disjoint (L '' K) (closure (L '' K'ᶜ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hcl
    have h1 : interior K' ∈ comap L (𝓝 (L p)) := by
      rw [← hL.isInducing.nhds_eq_comap]
      exact isOpen_interior.mem_nhds (hKK' hp)
    obtain ⟨U, hU, hUK⟩ := h1
    obtain ⟨_, hy, q, hq, rfl⟩ := mem_closure_iff_nhds.1 hcl U hU
    exact hq (interior_subset (hUK hy))
  obtain ⟨r, hr, h1⟩ := Metric.exists_pos_forall_lt_edist (hK.image hL.continuous) isClosed_closure
    hdisj
  refine ⟨r, hr, fun p hp q hq => ?_⟩
  have h2 := h1 _ (mem_image_of_mem L hp) _ (subset_closure (mem_image_of_mem L hq))
  rw [edist_nndist, ENNReal.coe_lt_coe] at h2
  exact_mod_cast h2.le

/-- A continuous injective map that differs from an embedding only on a compact set is an embedding if
the changed part stays away from the image of the complement of a compact set. -/
theorem isEmbedding_of_change (hL : IsEmbedding L) (hc : Continuous L') (hinj : Function.Injective L')
    (hK' : IsCompact K') (hKK' : K ⊆ K') (he : ∀ p ∉ K, L' p = L p) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ p ∈ K, ∀ q ∉ K', δ ≤ dist (L' p) (L' q)) : IsEmbedding L' := by
  refine ⟨isInducing_iff_nhds.2 fun p => le_antisymm (hc.tendsto p).le_comap ?_, hinj⟩
  rw [le_iff_ultrafilter]
  intro g hg
  have hg' : Tendsto L' g (𝓝 (L' p)) := map_le_iff_le_comap.2 hg
  by_cases hK : K' ∈ g
  · obtain ⟨q, _, hgq⟩ := hK'.ultrafilter_le_nhds g (le_principal_iff.2 hK)
    have h1 : L' q = L' p := tendsto_nhds_unique ((hc.tendsto q).mono_left hgq) hg'
    exact hinj h1 ▸ hgq
  · have hKc : K'ᶜ ∈ g := Ultrafilter.compl_mem_iff_notMem.2 hK
    have hpK : p ∉ K := fun hp => by
      obtain ⟨q, hq1, hq2⟩ := ((hg'.eventually (Metric.ball_mem_nhds _ hδ)).and hKc).exists
      have h2 : dist (L' q) (L' p) < δ := hq1
      rw [dist_comm] at h2
      exact absurd (hsep p hp q hq2) (not_le.2 h2)
    have h1 : Tendsto L g (𝓝 (L p)) := by
      rw [← he p hpK]
      refine hg'.congr' ?_
      filter_upwards [hKc] with q hq using he q fun h => hq (hKK' h)
    exact (hL.tendsto_nhds_iff (f := id)).2 h1

end Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- Off the set where a map oscillates, the approximations are injective immersions near each point. -/
theorem local_injective_of_tendstoCq [IsManifold (𝓡 2) ∞ M] {F : M → E 4} (hF : Imm F)
    {G : ℝ → M → E 4} (hG : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G z)) {T : Set M}
    (h : TendstoCq 2 G F T) {p₀ : M} (hT : T ∈ 𝓝 p₀) :
    ∃ W ∈ 𝓝 p₀, ∀ᶠ z in 𝓝[>] (0 : ℝ), InjOn (G z) W ∧
      ∀ p ∈ W, Function.Injective (dmap (G z) p) := by
  obtain ⟨P, hP⟩ := Oblique.exists_projection hF p₀
  obtain ⟨W, hW, h1⟩ := Oblique.local_injective hF.1 hG p₀ hP fun ε hε => by
    obtain ⟨V, hV, h2⟩ := Oblique.exterior_estimate hF.1 hG h p₀ P hε
    exact ⟨V ∩ T, inter_mem hV hT, h2.mono fun z hz p hp => hz p hp.1 hp.2⟩
  refine ⟨W, hW, h1.mono fun z hz => ?_⟩
  have h3 : Oblique.interp F (G z) 1 = G z := by
    funext p
    simp [Oblique.interp]
  have h4 := hz 1 ⟨zero_le_one, le_rfl⟩
  rwa [h3] at h4

/-- The lifts of the approximations are embeddings for small `z`. -/
theorem eventually_liftEmb [T2Space M] [LocallyCompactSpace M] {F : M → E 4} {k : ℕ} {u : M → E k}
    (hu : Smooth u) (hF : LiftEmb u F) {G : ℝ → M → E 4} (hG : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G z))
    {K₁ K₂ : Set M} (hK₂ : IsCompact K₂) (he : ∀ z, ∀ p ∉ K₂, G z p = F p)
    (hunif : ∀ ε > 0, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p, dist (G z p) (F p) < ε)
    (hin : ∀ᶠ z in 𝓝[>] (0 : ℝ), InjOn (fun p => (G z p, u p)) K₁ ∧
      ∀ p ∈ interior K₁, Function.Injective (dmap (G z) p))
    (hloc : ∀ p₀ ∉ interior K₁, ∃ W ∈ 𝓝 p₀, ∀ᶠ z in 𝓝[>] (0 : ℝ), InjOn (G z) W ∧
      ∀ p ∈ W, Function.Injective (dmap (G z) p)) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), LiftEmb u (G z) := by
  obtain ⟨K₄, hK₄, hK₂₄⟩ := exists_compact_superset hK₂
  have hsub : K₂ ⊆ K₄ := hK₂₄.trans interior_subset
  obtain ⟨δ, hδ, hsep⟩ := exists_separation hF.2 hK₂ hK₂₄
  have hd : ∀ (H : M → E 4) (p : M), dist (H p, u p) (F p, u p) = dist (H p) (F p) := fun H p => by
    rw [Prod.dist_eq]
    simp
  have himm : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p ∈ K₂, Function.Injective (dmap (G z) p) := by
    refine eventually_forall_compact hK₂ fun p₀ _ => ?_
    by_cases hp : p₀ ∈ interior K₁
    · filter_upwards [hin.prod_mk (isOpen_interior.mem_nhds hp)] with w hw using hw.1.2 w.2 hw.2
    · obtain ⟨W, hW, h1⟩ := hloc p₀ hp
      filter_upwards [h1.prod_mk hW] with w hw using hw.1.2 w.2 hw.2
  have hinj : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ q ∈ K₄ ×ˢ K₄, G z q.1 = G z q.2 → u q.1 = u q.2 →
      q.1 = q.2 := by
    refine eventually_forall_compact (hK₄.prod hK₄) ?_
    rintro ⟨p₀, q₀⟩ _
    by_cases hpq : p₀ = q₀
    · subst hpq
      by_cases hp : p₀ ∈ interior K₁
      · have h1 : K₁ ×ˢ K₁ ∈ 𝓝 (p₀, p₀) :=
          prod_mem_nhds (mem_interior_iff_mem_nhds.1 hp) (mem_interior_iff_mem_nhds.1 hp)
        filter_upwards [hin.prod_mk h1] with w hw h2 h3
        exact hw.1.1 hw.2.1 hw.2.2 (Prod.ext h2 h3)
      · obtain ⟨W, hW, h1⟩ := hloc p₀ hp
        filter_upwards [h1.prod_mk (prod_mem_nhds hW hW)] with w hw h2 _
        exact hw.1.1 hw.2.1 hw.2.2 h2
    · set η := dist (F p₀, u p₀) (F q₀, u q₀) with hη
      have hη0 : 0 < η := dist_pos.2 fun h => hpq (hF.2.injective h)
      have hcont : Continuous fun q : M × M => dist (F q.1, u q.1) (F q.2, u q.2) := by
        have h1 := hF.1.1.continuous
        have h2 := hu.continuous
        fun_prop
      have h2 : ∀ᶠ q : M × M in 𝓝 (p₀, q₀), η / 2 < dist (F q.1, u q.1) (F q.2, u q.2) :=
        hcont.continuousAt.eventually_const_lt (by
          change η / 2 < η
          linarith)
      filter_upwards [(hunif (η / 4) (by positivity)).prod_mk h2] with w hw h3 h4
      exfalso
      have h5 := hw.1 w.2.1
      have h6 := hw.1 w.2.2
      have h7 : η / 2 < dist (F w.2.1, u w.2.1) (F w.2.2, u w.2.2) := hw.2
      rw [Prod.dist_eq, h4, dist_self, max_eq_left dist_nonneg] at h7
      rw [h3] at h5
      have h8 := dist_triangle_left (F w.2.1) (F w.2.2) (G w.1 w.2.2)
      linarith
  filter_upwards [hG, himm, hinj, hunif (δ / 4) (by positivity)] with z hz h1 h2 h3
  have hfar : ∀ p ∈ K₂, ∀ q ∉ K₄, δ / 2 ≤ dist (G z p, u p) (G z q, u q) := by
    intro p hp q hq
    have h4 := hsep p hp q hq
    have h5 := dist_triangle4 (F p, u p) (G z p, u p) (G z q, u q) (F q, u q)
    rw [dist_comm (F p, u p) (G z p, u p), hd, hd] at h5
    linarith [h3 p, h3 q]
  have hinj' : Function.Injective fun p => (G z p, u p) := by
    intro p q hpq
    have hpq' : (G z p, u p) = (G z q, u q) := hpq
    have h4 := congrArg Prod.fst hpq'
    have h5 := congrArg Prod.snd hpq'
    by_cases hp : p ∈ K₂
    · by_cases hq : q ∈ K₄
      · exact h2 (p, q) ⟨hsub hp, hq⟩ h4 h5
      · have h6 := hfar p hp q hq
        rw [hpq', dist_self] at h6
        linarith
    · by_cases hq : q ∈ K₂
      · by_cases hp' : p ∈ K₄
        · exact h2 (p, q) ⟨hp', hsub hq⟩ h4 h5
        · have h6 := hfar q hq p hp'
          rw [hpq', dist_self] at h6
          linarith
      · refine hF.2.injective ?_
        rw [← he z p hp, ← he z q hq]
        exact hpq
  refine ⟨⟨hz, fun p => ?_⟩, ?_⟩
  · by_cases hp : p ∈ K₂
    · exact h1 p hp
    · have h4 : G z =ᶠ[𝓝 p] F := by
        filter_upwards [hK₂.isClosed.isOpen_compl.mem_nhds hp] with q hq using he z q hq
      have h5 : dmap (G z) p = dmap F p := h4.mfderiv_eq
      rw [h5]
      exact hF.1.2 p
  · exact isEmbedding_of_change hF.2 (hz.continuous.prodMk hu.continuous) hinj' hK₄ hsub
      (fun p hp => by rw [he z p hp]) (half_pos hδ) hfar

end SurfaceEmbedding.OpenStep
