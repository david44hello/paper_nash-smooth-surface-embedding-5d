-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Jets.Limit
public import SurfaceEmbedding.Proofs.Jets.Normal

@[expose] public section

/-!
# Embedded lifts are open in the fine `C¹` topology
-/

namespace SurfaceEmbedding.Jets

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

section Linear

variable {n : ℕ}

/-- An injective linear map of the plane is bounded below. -/
theorem exists_lower_bound {A : E 2 →L[ℝ] E n} (hA : Function.Injective A) :
    ∃ m > 0, ∀ v, m * ‖v‖ ≤ ‖A v‖ := by
  obtain ⟨K, hK, h⟩ := LinearMap.exists_antilipschitzWith A.toLinearMap
    (LinearMap.ker_eq_bot.mpr hA)
  have hK' : (0 : ℝ) < K := hK
  refine ⟨(K : ℝ)⁻¹, by positivity, fun v => ?_⟩
  have h1 := h.le_mul_dist v 0
  simp only [dist_eq_norm, map_zero, sub_zero, ContinuousLinearMap.coe_coe] at h1
  rw [inv_mul_le_iff₀ hK']
  exact h1

/-- A map whose derivative stays near a linear map that is bounded below is injective on convex
sets. -/
theorem injOn_of_near {A : E 2 →L[ℝ] E n} {m c : ℝ} (hA : ∀ v, m * ‖v‖ ≤ ‖A v‖) (hc : c < m)
    {S : Set (E 2)} (hS : Convex ℝ S) {g : E 2 → E n} (hg : ∀ x ∈ S, DifferentiableAt ℝ g x)
    (h : ∀ x ∈ S, ‖fderiv ℝ g x - A‖ ≤ c) : InjOn g S := by
  intro x hx y hy hxy
  have h1 := hS.norm_image_sub_le_of_norm_fderiv_le' hg h hx hy
  rw [hxy, sub_self, zero_sub, norm_neg] at h1
  have h2 := (hA (y - x)).trans h1
  by_contra hne
  have : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  nlinarith

end Linear

/-- An embedding keeps a compact set at a positive distance from the complement of a
neighbourhood. -/
theorem exists_separation {X Z : Type*} [TopologicalSpace X] [PseudoMetricSpace Z] {Φ : X → Z}
    (hΦ : IsInducing Φ) {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ > 0, ∀ p ∈ K, ∀ q ∉ U, δ ≤ dist (Φ p) (Φ q) := by
  rcases (Uᶜ).eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, fun p _ q hq => absurd (show q ∈ Uᶜ from hq) (by simp [h0])⟩
  rcases K.eq_empty_or_nonempty with h1 | h1
  · exact ⟨1, one_pos, fun p hp => absurd hp (by simp [h1])⟩
  have hc : ContinuousOn (fun p => Metric.infDist (Φ p) (Φ '' Uᶜ)) K :=
    ((Metric.continuous_infDist_pt _).comp hΦ.continuous).continuousOn
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn h1 hc
  refine ⟨Metric.infDist (Φ p₀) (Φ '' Uᶜ), ?_, fun p hp q hq =>
    (hmin hp).trans (Metric.infDist_le_dist_of_mem ⟨q, hq, rfl⟩)⟩
  rw [gt_iff_lt, ← Metric.infDist_pos_iff_notMem_closure (h0.image Φ)]
  intro h2
  have h3 : p₀ ∈ closure Uᶜ := by rw [hΦ.closure_eq_preimage_closure_image]; exact h2
  rw [hU.isClosed_compl.closure_eq] at h3
  exact h3 (hKU hp₀)

section Lift

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

/-- A ball in a chart where every map that is close enough to an immersion is injective, with a
derivative that changes by at most one third. -/
theorem exists_good_ball {n : ℕ} {F : M → E n} (hF : Imm F) (p : M) :
    ∃ ρ > 0, ∃ m > 0, Metric.closedBall (chartAt (E 2) p p) ρ ⊆ (chartAt (E 2) p).target ∧
      ∀ r ≤ ρ, ∀ F' : M → E n, Smooth F' →
        (∀ x ∈ Metric.closedBall (chartAt (E 2) p p) r, ‖fderiv ℝ (F' ∘ (chartAt (E 2) p).symm) x -
          fderiv ℝ (F ∘ (chartAt (E 2) p).symm) x‖ < m) →
        InjOn (F' ∘ (chartAt (E 2) p).symm) (Metric.closedBall (chartAt (E 2) p p) r) ∧
        ∀ x ∈ Metric.closedBall (chartAt (E 2) p p) r, ∀ v,
          ‖fderiv ℝ (F' ∘ (chartAt (E 2) p).symm) x v - fderiv ℝ (F ∘ (chartAt (E 2) p).symm) x v‖ ≤
            1 / 3 * ‖fderiv ℝ (F ∘ (chartAt (E 2) p).symm) x v‖ := by
  set ψ := chartAt (E 2) p with hψ'
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hps : p ∈ ψ.source := mem_chart_source (E 2) p
  have hx : ψ p ∈ ψ.target := ψ.map_source hps
  set A := fderiv ℝ (F ∘ ψ.symm) (ψ p) with hA
  obtain ⟨m, hm, hAm⟩ := exists_lower_bound (injective_read hF hψ hps)
  have hc : ContinuousAt (fderiv ℝ (F ∘ ψ.symm)) (ψ p) :=
    (contDiffAt_fderiv ((contDiffOn_read hF.1 hψ).contDiffAt (ψ.open_target.mem_nhds hx))).continuousAt
  have h1 : ∀ᶠ x in 𝓝 (ψ p), x ∈ ψ.target ∧ dist (fderiv ℝ (F ∘ ψ.symm) x) A < m / 4 :=
    (ψ.open_target.eventually_mem hx).and (Metric.continuousAt_iff'.1 hc _ (by positivity))
  obtain ⟨ρ, hρ, hρs⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
  refine ⟨ρ, hρ, m / 4, by positivity, fun x hx => (hρs hx).1, fun r hr F' hF' hn => ?_⟩
  have hsub : ∀ x ∈ Metric.closedBall (ψ p) r, x ∈ Metric.closedBall (ψ p) ρ :=
    fun x hx => Metric.closedBall_subset_closedBall hr hx
  refine ⟨injOn_of_near (A := A) (c := m / 2) hAm (by linarith) (convex_closedBall _ _)
    (fun x hx => ?_) fun x hx => ?_, fun x hx v => ?_⟩
  · exact ((contDiffOn_read hF' hψ).contDiffAt
      (ψ.open_target.mem_nhds (hρs (hsub x hx)).1)).differentiableAt (by simp)
  · have h2 := (hρs (hsub x hx)).2
    rw [dist_eq_norm] at h2
    have h3 := norm_add_le (fderiv ℝ (F' ∘ ψ.symm) x - fderiv ℝ (F ∘ ψ.symm) x)
      (fderiv ℝ (F ∘ ψ.symm) x - A)
    rw [sub_add_sub_cancel] at h3
    linarith [hn x hx]
  · have h2 := (hρs (hsub x hx)).2
    rw [dist_eq_norm] at h2
    have h3 := (fderiv ℝ (F' ∘ ψ.symm) x - fderiv ℝ (F ∘ ψ.symm) x).le_of_opNorm_le (hn x hx).le v
    have h4 := (fderiv ℝ (F ∘ ψ.symm) x - A).le_of_opNorm_le h2.le v
    rw [sub_apply] at h3 h4
    have h5 := norm_sub_norm_le (A v) (A v - fderiv ℝ (F ∘ ψ.symm) x v)
    rw [sub_sub_cancel, norm_sub_rev] at h5
    have h6 := hAm v
    linarith

omit [IsManifold (𝓡 2) ∞ M] in
/-- The images of small balls in the preferred chart are a basis of the neighbourhoods. -/
theorem hasBasis_chart_ball (p : M) {ρ : ℝ} (hρ : 0 < ρ) :
    (𝓝 p).HasBasis (fun r : ℝ => 0 < r ∧ r ≤ ρ)
      fun r => (chartAt (E 2) p).symm '' Metric.ball (chartAt (E 2) p p) r := by
  have h1 := (Metric.nhds_basis_ball (x := chartAt (E 2) p p)).map (chartAt (E 2) p).symm
  rw [(chartAt (E 2) p).symm_map_nhds_eq (mem_chart_source (E 2) p)] at h1
  refine h1.to_hasBasis (fun r hr => ⟨min r ρ, ⟨lt_min hr hρ, min_le_right _ _⟩, ?_⟩)
    fun r hr => ⟨r, hr.1, subset_rfl⟩
  exact image_mono (Metric.ball_subset_ball (min_le_left _ _))

variable [T2Space M] [SecondCountableTopology M]

/-- An embedded lift stays embedded under changes that are small in the fine `C¹` topology. -/
theorem exists_net_liftEmb {k : ℕ} {u : M → E k} (hu : Smooth u) {F : M → E 4} (hF : LiftEmb u F) :
    ∃ (κ : Type u) (N : Net M κ), ∀ F' : M → E 4, Smooth F' → N.Close F F' → LiftEmb u F' ∧
      ∀ p, ∀ v : TangentSpace (𝓡 2) p, ‖dmap F' p v - dmap F p v‖ ≤ 1 / 3 * ‖dmap F p v‖ := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 2)
  choose ρ hρ m hm hsub hgood using fun p => exists_good_ball hF.1 p
  set B : M → ℝ → Set M := fun p r => (chartAt (E 2) p).symm '' Metric.ball (chartAt (E 2) p p) r
    with hB
  set C : M → ℝ → Set M := fun p r =>
    (chartAt (E 2) p).symm '' Metric.closedBall (chartAt (E 2) p p) r with hC
  have hbt : ∀ p r, r ≤ ρ p → Metric.closedBall (chartAt (E 2) p p) r ⊆ (chartAt (E 2) p).target :=
    fun p r hr => (Metric.closedBall_subset_closedBall hr).trans (hsub p)
  have hBC : ∀ p r, B p r ⊆ C p r := fun p r => image_mono Metric.ball_subset_closedBall
  have hCc : ∀ p r, r ≤ ρ p → IsCompact (C p r) := fun p r hr =>
    (isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt (E 2) p).continuousOn_symm.mono (hbt p r hr))
  have hCB : ∀ p r, 0 < r → r ≤ ρ p → C p r ⊆ closure (B p r) := by
    rintro p r hr hr' _ ⟨x, hx, rfl⟩
    refine ContinuousWithinAt.mem_closure_image (s := Metric.ball (chartAt (E 2) p p) r) ?_ ?_
    · exact ((chartAt (E 2) p).continuousAt_symm (hbt p r hr' hx)).continuousWithinAt
    · rwa [closure_ball _ hr.ne']
  obtain ⟨α, _, c, r, K, a1, a2, a3, a4, a5⟩ := exists_cover_basis
    (fun p => hasBasis_chart_ball p (hρ p))
    (fun p r hr => (chartAt (E 2) p).symm.isOpen_image_of_subset_source Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans (hbt p r hr.2)))
    (fun p r hr => (hCc p r hr.2).of_isClosed_subset isClosed_closure
      (closure_minimal (hBC p r) (hCc p r hr.2).isClosed))
  have hopen : ∀ a, IsOpen (B (c a) (r a)) := fun a =>
    (chartAt (E 2) (c a)).symm.isOpen_image_of_subset_source Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans (hbt _ _ (a1 a).2))
  set Φ : M → E 4 × E k := fun p => (F p, u p) with hΦ
  choose δ hδ hsep using fun a => exists_separation hF.2.isInducing (a3 a) (hopen a) (a4 a)
  have hcov : ∀ p, ∃ a, p ∈ K a := fun p => mem_iUnion.1 (a5.ge (mem_univ p))
  refine ⟨α, ⟨fun a => chartAt (E 2) (c a), fun a => IsManifold.chart_mem_maximalAtlas _,
    fun a => Metric.closedBall (chartAt (E 2) (c a) (c a)) (r a), fun a => isCompact_closedBall _ _,
    fun a => hbt _ _ (a1 a).2, ?_, fun a => min (m (c a)) (δ a / 4),
    fun a => lt_min (hm _) (by linarith [hδ a])⟩, fun F' hF' hcl => ?_⟩
  · exact a2.closure.subset fun a => hCB _ _ (a1 a).1 (a1 a).2
  have hdist : ∀ a, ∀ p ∈ C (c a) (r a), ‖F' p - F p‖ < δ a / 4 := by
    rintro a _ ⟨x, hx, rfl⟩
    exact (hcl a x hx).1.trans_le (min_le_right _ _)
  have hg : ∀ a, _ := fun a => hgood (c a) (r a) (a1 a).2 F' hF' fun x hx =>
    (hcl a x hx).2.trans_le (min_le_left _ _)
  have hinjB : ∀ a, InjOn F' (C (c a) (r a)) := by
    rintro a _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [(hg a).1 hx hy hxy]
  have hthird : ∀ p, ∀ v : TangentSpace (𝓡 2) p,
      ‖dmap F' p v - dmap F p v‖ ≤ 1 / 3 * ‖dmap F p v‖ := by
    intro p v
    obtain ⟨a, ha⟩ := hcov p
    obtain ⟨x, hx, rfl⟩ := hBC _ _ (a4 a ha)
    have hxt := hbt _ _ (a1 a).2 hx
    have hs := (chartAt (E 2) (c a)).map_target hxt
    have hψ : chartAt (E 2) (c a) ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
      IsManifold.chart_mem_maximalAtlas _
    rw [dmap_eq_dch hF' hψ hs v, dmap_eq_dch hF.1.1 hψ hs v, (chartAt (E 2) (c a)).right_inv hxt]
    exact (hg a).2 x hx _
  have hsepΦ : ∀ p q a b, p ∈ K a → q ∈ K b → q ∉ B (c a) (r a) → p ∉ B (c b) (r b) →
      δ a / 2 ≤ dist ((F' p, u p) : E 4 × E k) (F' q, u q) := by
    intro p q a b hp hq hqa hpb
    have h1 := hsep a p hp q hqa
    have h2 := hsep b q hq p hpb
    rw [dist_comm] at h2
    have h3 := hdist a p (hBC _ _ (a4 a hp))
    have h4 := hdist b q (hBC _ _ (a4 b hq))
    rw [Prod.dist_eq] at h1 h2 ⊢
    have h5 : dist (F p) (F q) ≤ dist (F' p) (F' q) + ‖F' p - F p‖ + ‖F' q - F q‖ := by
      have h6 := dist_triangle4 (F p) (F' p) (F' q) (F q)
      rw [dist_comm (F p) (F' p), dist_eq_norm (F' p) (F p), dist_eq_norm (F' q) (F q)] at h6
      linarith
    have h7 := le_max_left (dist (F' p) (F' q)) (dist (u p) (u q))
    have h8 := le_max_right (dist (F' p) (F' q)) (dist (u p) (u q))
    have := hδ a
    have := hδ b
    simp only at h1 h2 ⊢
    rcases le_max_iff.1 h1 with h1 | h1 <;> rcases le_max_iff.1 h2 with h2 | h2 <;> linarith
  have hinj : Function.Injective fun p => ((F' p, u p) : E 4 × E k) := by
    intro p q hpq
    obtain ⟨a, ha⟩ := hcov p
    obtain ⟨b, hb⟩ := hcov q
    have h1 : F' p = F' q := congrArg Prod.fst hpq
    by_cases hqa : q ∈ B (c a) (r a)
    · exact hinjB a (hBC _ _ (a4 a ha)) (hBC _ _ hqa) h1
    by_cases hpb : p ∈ B (c b) (r b)
    · exact hinjB b (hBC _ _ hpb) (hBC _ _ (a4 b hb)) h1
    have h2 := hsepΦ p q a b ha hb hqa hpb
    have h3 : dist ((F' p, u p) : E 4 × E k) (F' q, u q) = 0 := by
      rw [dist_eq_zero]; exact hpq
    have := hδ a
    linarith
  have hcont : Continuous fun p => ((F' p, u p) : E 4 × E k) :=
    (ContMDiff.continuous hF').prodMk (ContMDiff.continuous hu)
  refine ⟨⟨⟨hF', fun p => ?_⟩, ⟨isInducing_iff_nhds.2 fun p => ?_, hinj⟩⟩, hthird⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => hF.1.2 p ?_
    have h1 := hthird p v
    rw [hv, zero_sub, norm_neg] at h1
    have h2 : ‖dmap F p v‖ = 0 := by linarith [norm_nonneg (dmap F p v)]
    rw [norm_eq_zero.1 h2, map_zero]
  · refine le_antisymm hcont.continuousAt.tendsto.le_comap ?_
    intro W hW
    obtain ⟨W', hW'W, hW', hpW'⟩ := mem_nhds_iff.1 hW
    obtain ⟨a, ha⟩ := hcov p
    have hfin : {b | p ∈ B (c b) (r b)}.Finite := a2.point_finite p
    set C' : Set M := ⋃ b ∈ {b | p ∈ B (c b) (r b)}, C (c b) (r b) with hC'
    have hC'c : IsCompact C' := hfin.isCompact_biUnion fun b _ => hCc _ _ (a1 b).2
    have hcl' : IsClosed ((fun p => ((F' p, u p) : E 4 × E k)) '' (C' \ W')) :=
      ((hC'c.diff hW').image hcont).isClosed
    have hnot : (F' p, u p) ∉ (fun p => ((F' p, u p) : E 4 × E k)) '' (C' \ W') := by
      rintro ⟨q, hq, hqp⟩
      rw [hinj hqp] at hq
      exact hq.2 hpW'
    refine mem_comap.2 ⟨_, inter_mem (hcl'.isOpen_compl.mem_nhds hnot)
      (Metric.ball_mem_nhds _ (half_pos (hδ a))), ?_⟩
    rintro q ⟨hq1, hq2⟩
    by_cases hqC : q ∈ C'
    · by_contra hqW
      exact hq1 ⟨q, ⟨hqC, fun h => hqW (hW'W h)⟩, rfl⟩
    · exfalso
      obtain ⟨b, hb⟩ := hcov q
      have hnb : ∀ b, p ∈ B (c b) (r b) → q ∉ B (c b) (r b) := fun b hpb hqb =>
        hqC (mem_biUnion (x := b) hpb (hBC _ _ hqb))
      have h1 := hsepΦ p q a b ha hb (hnb a (a4 a ha)) fun hpb => hnb b hpb (a4 b hb)
      rw [Metric.mem_ball, dist_comm] at hq2
      exact absurd hq2 (not_lt.2 h1)

end Lift

end SurfaceEmbedding.Jets
