-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Disks

@[expose] public section

/-!
# Uniform convergence from the vertical derivative

If `∂_y (f_z - F) → 0` uniformly on a coordinate disk and `f_z → F` uniformly off the disk, then
`f_z → F` uniformly. One integrates along vertical slices from the boundary.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

/-- Integration along vertical slices of a bounded open set in the plane. -/
theorem norm_le_of_slices {n : ℕ} {U : Set (E 2)} (hU : IsOpen U) {R ε δ : ℝ} (hε : 0 ≤ ε)
    (hR : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ R) {u : E 2 → E n}
    (hd : ∀ x ∈ closure U, DifferentiableAt ℝ u x) (h1 : ∀ x ∈ U, ‖pdv 1 u x‖ ≤ ε)
    (h0 : ∀ x ∈ closure U, x ∉ U → ‖u x‖ ≤ δ) {x : E 2} (hx : x ∈ U) : ‖u x‖ ≤ δ + ε * R := by
  have he : ‖e 1‖ = 1 := by simp [e]
  set c : ℝ → E 2 := fun t => x + t • e 1 with hc
  have hcc : Continuous c := by fun_prop
  have hc0 : c 0 = x := by simp [hc]
  have hdist : ∀ t, ‖c t - x‖ = |t| := fun t => by simp [hc, norm_smul, he]
  set T : Set ℝ := {t | 0 ≤ t ∧ c t ∉ U} with hT
  have hTc : IsClosed T := isClosed_Ici.inter (hU.isClosed_compl.preimage hcc)
  have hTne : T.Nonempty := by
    refine ⟨|R| + 1, by positivity, fun hmem => ?_⟩
    have h2 := hR _ hmem _ hx
    rw [hdist, abs_of_pos (by positivity)] at h2
    linarith [le_abs_self R]
  have hTb : BddBelow T := ⟨0, fun t ht => ht.1⟩
  set s := sInf T with hs
  have hsT : s ∈ T := hTc.csInf_mem hTne hTb
  have hs0 : 0 ≤ s := hsT.1
  have hin : ∀ t, 0 ≤ t → t < s → c t ∈ U := fun t ht hts => by
    by_contra hcon
    exact absurd (csInf_le hTb ⟨ht, hcon⟩) (not_le.mpr hts)
  have hspos : 0 < s := by
    rcases hs0.lt_or_eq with h | h
    · exact h
    · exact absurd hx (by rw [← hc0, h]; exact hsT.2)
  have hcl : ∀ t ∈ Icc 0 s, c t ∈ closure U := by
    have h3 : closure (Ico 0 s) ⊆ c ⁻¹' closure U :=
      closure_minimal (fun t ht => subset_closure (hin t ht.1 ht.2))
        (isClosed_closure.preimage hcc)
    rwa [closure_Ico hspos.ne] at h3
  have hsR : s ≤ R := by
    refine le_of_forall_lt fun t ht => ?_
    rcases lt_or_ge t 0 with h | h
    · exact h.trans_le ((norm_nonneg _).trans (hR _ hx _ hx))
    · obtain ⟨t', h4, h5⟩ := exists_between ht
      have h6 := hR _ (hin t' (h.trans h4.le) h5) _ hx
      rw [hdist, abs_of_nonneg (h.trans h4.le)] at h6
      linarith
  have hder : ∀ t ∈ Icc 0 s, HasDerivWithinAt (fun t => u (c t)) (pdv 1 u (c t)) (Icc 0 s) t := by
    intro t ht
    have h7 : HasDerivAt c (e 1) t := by
      simpa [hc] using ((hasDerivAt_id t).smul_const (e 1)).const_add x
    exact ((hd _ (hcl t ht)).hasFDerivAt.comp_hasDerivAt t h7).hasDerivWithinAt
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hder
    (fun t ht => h1 _ (hin t ht.1 ht.2)) s (right_mem_Icc.mpr hs0)
  have h8 := h0 _ (hcl s (right_mem_Icc.mpr hs0)) hsT.2
  simp only [hc0, sub_zero] at hmv
  calc ‖u x‖ = ‖u (c s) - (u (c s) - u x)‖ := by congr 1; abel
    _ ≤ ‖u (c s)‖ + ‖u (c s) - u x‖ := norm_sub_le _ _
    _ ≤ δ + ε * R := add_le_add h8 (hmv.trans (mul_le_mul_of_nonneg_left hsR hε))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

/-- Convergence in `C⁰` on a compact set, in the sense of charts, is uniform convergence. -/
theorem TendstoCq.tendstoUniformlyOn {n q : ℕ} {f : ℝ → M → E n} {F : M → E n} {S : Set M}
    (h : TendstoCq q f F S) (hS : IsCompact S) : TendstoUniformlyOn f F (𝓝[>] 0) S := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hS]
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε p _
  set φ := chartAt (E 2) p with hφ
  have hpt : φ p ∈ φ.target := φ.map_source (mem_chart_source _ p)
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (φ.open_target.mem_nhds hpt)
  have h1 := h φ (IsManifold.chart_mem_maximalAtlas p) _ hrt (isCompact_closedBall _ _) 0 (Nat.zero_le _)
  rw [Metric.tendstoUniformlyOn_iff] at h1
  refine ⟨S ∩ (φ.source ∩ φ ⁻¹' Metric.closedBall (φ p) r), ?_, ?_⟩
  · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds <| inter_mem (φ.open_source.mem_nhds (mem_chart_source _ p))
      ((φ.continuousAt (mem_chart_source _ p)).preimage_mem_nhds
        (Metric.closedBall_mem_nhds _ hr)))
  · filter_upwards [h1 ε hε] with z hz y hy
    have h2 := hz (φ y) ⟨hy.2.2, by simpa [φ.left_inv hy.2.1] using hy.1⟩
    rw [dist_comm, dist_eq_norm]
    simpa [φ.left_inv hy.2.1, dist_eq_norm] using h2

/-- Uniform convergence on the whole closed surface. -/
theorem tendstoUniformly_of_slices [T2Space M] [CompactSpace M] {n : ℕ} (d : CoordDisk M)
    {f : ℝ → M → E n} {F : M → E n} (hf : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (f z)) (hF : Smooth F)
    (h1 : TendstoUniformlyOn (fun z x => pdv 1 (d.read (f z)) x - pdv 1 (d.read F) x) 0 (𝓝[>] 0)
      (d.coord '' d.carrier))
    (h0 : TendstoUniformlyOn f F (𝓝[>] 0) d.carrierᶜ) : TendstoUniformly f F (𝓝[>] 0) := by
  have hsub : d.carrier ⊆ d.closedDisk := image_mono Metric.ball_subset_closedBall
  have hsrc : d.closedDisk ⊆ d.coord.source := d.image_subset
  have hKc : IsCompact (d.coord '' d.closedDisk) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (d.round.continuousOn_symm.mono d.closedBall_subset)).image_of_continuousOn
      (d.coord.continuousOn.mono hsrc)
  have hUo : IsOpen (d.coord '' d.carrier) :=
    d.coord.isOpen_image_of_subset_source
      (d.round.isOpen_image_symm_of_subset_target Metric.isOpen_ball
        (Metric.ball_subset_closedBall.trans d.closedBall_subset)) (hsub.trans hsrc)
  have hclU : closure (d.coord '' d.carrier) ⊆ d.coord '' d.closedDisk :=
    closure_minimal (image_mono hsub) hKc.isClosed
  have hKt : d.coord '' d.closedDisk ⊆ d.coord.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact d.coord.map_source (hsrc hp)
  set R := Metric.diam (d.coord '' d.closedDisk) with hRdef
  have hR0 : 0 ≤ R := Metric.diam_nonneg
  have hR : ∀ x ∈ d.coord '' d.carrier, ∀ y ∈ d.coord '' d.carrier, ‖x - y‖ ≤ R := fun x hx y hy =>
    (dist_eq_norm x y).symm.trans_le (Metric.dist_le_diam_of_mem hKc.isBounded
      (image_mono hsub hx) (image_mono hsub hy))
  have hdiff : ∀ {h : M → E n}, Smooth h → ∀ x ∈ d.coord.target, DifferentiableAt ℝ (d.read h) x := by
    intro h hh x hx
    have h3 : ContMDiffOn (𝓡 2) (𝓡 n) ∞ (h ∘ d.coord.symm) d.coord.target :=
      hh.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas d.coord_mem)
    exact ((contMDiffOn_iff_contDiffOn.mp h3).contDiffAt (d.coord.open_target.mem_nhds hx)).differentiableAt
      (by simp)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at h0 h1
  have hε3 : 0 < ε / 3 := by positivity
  have hεR : 0 < ε / (3 * (R + 1)) := by positivity
  filter_upwards [hf, h0 _ hε3, h1 _ hεR] with z hz hz0 hz1 p
  by_cases hp : p ∈ d.carrier
  swap
  · exact (hz0 p hp).trans (by linarith)
  have hbound := norm_le_of_slices (u := fun x => d.read (f z) x - d.read F x) hUo hεR.le hR
    (fun x hx => (hdiff hz x (hKt (hclU hx))).sub (hdiff hF x (hKt (hclU hx))))
    (δ := ε / 3) (fun x hx => by
      have h4 := hz1 x hx
      have h5 := hKt (image_mono hsub hx)
      have h6 : pdv 1 (fun x => d.read (f z) x - d.read F x) x =
          pdv 1 (d.read (f z)) x - pdv 1 (d.read F) x := by
        simp only [pdv]
        rw [fderiv_fun_sub (hdiff hz x h5) (hdiff hF x h5)]
        rfl
      rw [h6]
      rw [dist_comm, dist_eq_norm] at h4
      simpa using h4.le)
    (fun x hx hxU => by
      obtain ⟨q, hq, rfl⟩ := hclU hx
      have h7 := hz0 q (fun hqc => hxU (mem_image_of_mem _ hqc))
      rw [dist_comm, dist_eq_norm] at h7
      simpa [CoordDisk.read, d.coord.left_inv (hsrc hq)] using h7.le)
    (mem_image_of_mem d.coord hp)
  simp only [CoordDisk.read, Function.comp_apply, d.coord.left_inv (hsrc (hsub hp))] at hbound
  rw [dist_comm, dist_eq_norm]
  refine hbound.trans_lt ?_
  have h8 : ε / (3 * (R + 1)) * R ≤ ε / 3 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

end SurfaceEmbedding
