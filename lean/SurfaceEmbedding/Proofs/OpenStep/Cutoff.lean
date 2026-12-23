-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.OpenStep.Patch
public import SurfaceEmbedding.Proofs.OpenStep.Converge

@[expose] public section

/-!
# Cutting off a change

A map on an auxiliary surface is brought back by a diffeomorphism between open sets and joined to the old
map with a cutoff function. Convergence with derivatives is preserved.
-/

namespace SurfaceEmbedding.OpenStep

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [TopologicalSpace S]
  [ChartedSpace (E 2) S]

/-- The map `F + χ (g ∘ j - F)`. -/
noncomputable def blend (χ : M → ℝ) (j : M → S) (F : M → E 4) (g : S → E 4) (p : M) : E 4 :=
  F p + χ p • (g (j p) - F p)

variable {χ : M → ℝ} {j : OpenPartialHomeomorph M S} {F : M → E 4} {K : Set M}

omit [ChartedSpace (E 2) M] [ChartedSpace (E 2) S] in
theorem blend_of_one {g : S → E 4} {p : M} (h : χ p = 1) : blend χ j F g p = g (j p) := by
  rw [blend, h, one_smul, add_sub_cancel]

omit [ChartedSpace (E 2) M] [ChartedSpace (E 2) S] in
theorem blend_of_zero {g : S → E 4} {p : M} (h : χ p = 0) : blend χ j F g p = F p := by
  rw [blend, h, zero_smul, add_zero]

theorem smooth_blend [T2Space M] (h : IsPatch j) (hχ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ χ)
    (hK : IsCompact K) (hKj : K ⊆ j.source) (h0 : ∀ p ∉ K, χ p = 0) (hF : Smooth F) {g : S → E 4}
    (hg : Smooth g) : Smooth (blend χ j F g) := by
  intro p
  by_cases hp : p ∈ j.source
  · have h1 : ContMDiffAt (𝓡 2) (𝓡 4) ∞ (fun p => g (j p)) p :=
      ContMDiffAt.comp p (hg (j p)) (h.contMDiffAt hp)
    exact (hF p).add ((hχ p).smul (h1.sub (hF p)))
  · refine (hF p).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hp (hKj h)] with q hq
    exact blend_of_zero (h0 q hq)

omit [ChartedSpace (E 2) M] [ChartedSpace (E 2) S] in
/-- The displacement of the cut-off change. -/
theorem dist_blend_lt (h0 : ∀ p ∉ K, χ p = 0) (hKj : K ⊆ j.source) (h1 : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    {Φ g : S → E 4} (hΦ : ∀ p ∈ j.source, Φ (j p) = F p) {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ s, dist (Φ s) (g s) < ε) (p : M) : dist (blend χ j F g p) (F p) < ε := by
  by_cases hp : p ∈ K
  · rw [blend, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (h1 p).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (h1 p).2).trans_lt ?_
    rw [← hΦ p (hKj hp), ← dist_eq_norm, dist_comm]
    exact hg _
  · rw [blend_of_zero (h0 p hp), dist_self]
    exact hε

/-- The cut-off changes converge with all derivatives with which the changes converge. -/
theorem tendstoCq_blend [T2Space M] [IsManifold (𝓡 2) ∞ S] (h : IsPatch j)
    (hχ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ χ) (hK : IsCompact K) (hKj : K ⊆ j.source)
    (h0 : ∀ p ∉ K, χ p = 0) {Φ : S → E 4} (hΦ : Smooth Φ) (hFΦ : ∀ p ∈ j.source, Φ (j p) = F p)
    {f : ℝ → S → E 4} (hf : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (f z)) {D : Set M} (hD : D ⊆ j.source)
    {q : ℕ} (hc : TendstoCq q f Φ (j '' D)ᶜ) :
    TendstoCq q (fun z => blend χ j F (f z)) F Dᶜ := by
  intro φ hφ C hC hCc k hk
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have key : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ C, φ.symm x ∈ Dᶜ →
      ‖iteratedFDeriv ℝ k (fun y => blend χ j F (f z) (φ.symm y) - F (φ.symm y)) x‖ < ε := by
    refine eventually_forall_compact hCc fun x₀ hx₀ => ?_
    by_cases hx : φ.symm x₀ ∈ j.source
    · set φ' := j.symm.trans φ with hφ'def
      have hφ' : φ' ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S := h.chart_mem hφ
      have hx₀' : x₀ ∈ φ'.target := ⟨hC hx₀, hx⟩
      obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (φ'.open_target.mem_nhds hx₀')
      have hcs : ContDiffOn ℝ ∞ (fun x => χ (φ.symm x)) φ'.target :=
        (contDiffOn_read_real hχ hφ).mono fun _ hz => hz.1
      have hb : ∀ i : ℕ, ∃ B, ∀ x ∈ Metric.closedBall x₀ r,
          ‖iteratedFDerivWithin ℝ i (fun x => χ (φ.symm x)) φ'.target x‖ ≤ B := fun i =>
        (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
          ((hcs.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
            φ'.open_target.uniqueDiffOn).mono hrt)
      choose B hB using hb
      have hB0 : ∀ i, 0 ≤ B i := fun i =>
        (norm_nonneg _).trans (hB i x₀ (Metric.mem_closedBall_self hr.le))
      set A := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i with hA
      have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hB0 i)
      have hδ : 0 < ε / (A + 1) := by positivity
      have h1 : ∀ i ∈ Finset.range (k + 1), ∀ᶠ z in 𝓝[>] (0 : ℝ),
          ∀ x ∈ Metric.closedBall x₀ r ∩ φ'.symm ⁻¹' (j '' D)ᶜ,
            ‖iteratedFDeriv ℝ (k - i) (fun y => f z (φ'.symm y) - Φ (φ'.symm y)) x‖ < ε / (A + 1) := by
        intro i _
        have h2 := Metric.tendstoUniformlyOn_iff.mp
          (hc φ' hφ' _ hrt (isCompact_closedBall _ _) (k - i) ((Nat.sub_le _ _).trans hk)) _ hδ
        filter_upwards [h2] with z hz x hx
        simpa using hz x hx
      have hball : ∀ᶠ x in 𝓝 x₀, x ∈ Metric.closedBall x₀ r := Metric.closedBall_mem_nhds x₀ hr
      filter_upwards [(((Finset.eventually_all _).2 h1).and hf).prod_mk hball]
      rintro ⟨z, x⟩ ⟨⟨h2, h3⟩, h4⟩ h5
      have hxt := hrt h4
      have heq : (fun y => blend χ j F (f z) (φ.symm y) - F (φ.symm y)) =ᶠ[𝓝 x]
          fun y => χ (φ.symm y) • (f z (φ'.symm y) - Φ (φ'.symm y)) := by
        filter_upwards [φ'.open_target.mem_nhds hxt] with y hy
        change F _ + χ _ • (f z (j (φ.symm y)) - F _) - F _ =
          χ _ • (f z (j (φ.symm y)) - Φ (j (φ.symm y)))
        rw [hFΦ _ hy.2, add_sub_cancel_left]
      have hgs : ContDiffOn ℝ ∞ (fun y => f z (φ'.symm y) - Φ (φ'.symm y)) φ'.target :=
        (contDiffOn_read h3 hφ').sub (contDiffOn_read hΦ hφ')
      have hxD : x ∈ Metric.closedBall x₀ r ∩ φ'.symm ⁻¹' (j '' D)ᶜ := by
        refine ⟨h4, ?_⟩
        rintro ⟨p, hp, hpx⟩
        exact h5 (j.injOn (hD hp) hxt.2 hpx ▸ hp)
      rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds,
        ← iteratedFDerivWithin_of_isOpen k φ'.open_target hxt]
      refine (norm_iteratedFDerivWithin_smul_le hcs hgs φ'.open_target.uniqueDiffOn hxt (n := k)
        (by exact_mod_cast le_top)).trans_lt ?_
      calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i * (ε / (A + 1)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [iteratedFDerivWithin_of_isOpen (k - i) φ'.open_target hxt]
            have h6 := (h2 i hi x hxD).le
            have h7 := hB i x h4
            have h8 := hB0 i
            gcongr
        _ = A * (ε / (A + 1)) := by rw [hA, Finset.sum_mul]
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
    · have h1 : φ.symm x₀ ∈ Kᶜ := fun h => hx (hKj h)
      have h2 := (φ.continuousAt_symm (hC hx₀)).eventually (hK.isClosed.isOpen_compl.mem_nhds h1)
      filter_upwards [tendsto_snd.eventually (eventually_eventually_nhds.2 h2)] with w hw _
      have heq : (fun y => blend χ j F (f w.1) (φ.symm y) - F (φ.symm y)) =ᶠ[𝓝 w.2]
          fun _ => (0 : E 4) := by
        filter_upwards [hw] with y hy
        rw [blend_of_zero (h0 _ hy), sub_self]
      rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero]
      simpa using hε
  filter_upwards [key] with z hz x hx
  simpa using hz x hx.1 hx.2

end SurfaceEmbedding.OpenStep
