-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Jets.PhaseMarked

@[expose] public section

/-!
# The pure vectors along the circles

Along a circle we add a large multiple of the square of its defining function along the normal, cut
off on a thin band. Away from the marked points this makes the pairing of the pure vector with the
normal positive. The other circles do not meet the band.
-/

namespace SurfaceEmbedding.Jets

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {κ ι : Type*} [LinearOrder ι] {N : Net M κ} {F n F' : M → E 4} {d : ι → CoordDisk M} {P O C : Set M}
  {β : FineBound M}

/-- A constant that makes a sum positive on a compact set. -/
theorem exists_mul_pos {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S) {g m : X → ℝ}
    (hg : ContinuousOn g S) (hm : ContinuousOn m S) (h : ∀ p ∈ S, 0 < m p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ p ∈ S, 0 < g p + c * m p := by
  rcases S.eq_empty_or_nonempty with h0 | h0
  · exact ⟨0, le_rfl, by simp [h0]⟩
  obtain ⟨p₁, h1, hmin1⟩ := hS.exists_isMinOn h0 hg
  obtain ⟨p₂, h2, hmin2⟩ := hS.exists_isMinOn h0 hm
  have hm2 := h p₂ h2
  refine ⟨(|g p₁| + 1) / m p₂, by positivity, fun p hp => ?_⟩
  have h3 : g p₁ ≤ g p := hmin1 hp
  have h4 : m p₂ ≤ m p := hmin2 hp
  have h5 : |g p₁| + 1 ≤ (|g p₁| + 1) / m p₂ * m p := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm2]
    gcongr
  have := neg_abs_le (g p₁)
  linarith

/-- Along the circle, the pairing after the bump converges. -/
theorem eventually_pur_pos [T2Space M] (h : Ctx N F n d P O) (h' : Ok N β C F F') {i : ι}
    {K : Set (E 2)} {ζ : E 2 → ℝ}
    (hD : BumpData F' (transport F' n) (d i).round K (circFun (d i)) ζ)
    {p₀ : M} (hp₀ : p₀ ∈ (d i).circle) (hK : (d i).round p₀ ∈ K)
    (hpos : 0 < pur d n F' i p₀ + (d i).dρ p₀ ((d i).Y p₀) ^ 2 * ζ ((d i).round p₀) *
      inner ℝ (transport F' n p₀) (n p₀)) :
    ∀ᶠ z : ℝ × M in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 p₀, z.2 ∈ (d i).circle →
      0 < inner ℝ (sform (addChart F' (d i).round (bumpFun (transport F' n) (d i).round
        (circFun (d i)) ζ z.1) ∘ (d i).round.symm) ((d i).round z.2) (dch (d i).round z.2 ((d i).Y z.2))
          (dch (d i).round z.2 ((d i).Y z.2))) (n z.2) := by
  have hF' := h.imm' h'
  set ψ := (d i).round with hψ'
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := (d i).round_mem
  have hps : p₀ ∈ ψ.source := closedDisk_subset_round _ (circle_subset_closedDisk _ hp₀)
  have hpc : p₀ ∈ (d i).coord.source := closedDisk_subset_coord _ (circle_subset_closedDisk _ hp₀)
  have hpP := h.circle_notMem hp₀
  have hxt : ψ p₀ ∈ ψ.target := ψ.map_source hps
  have hinv : ψ.symm (ψ p₀) = p₀ := ψ.left_inv hps
  -- the field `Y` as a function of the coordinates
  set y : E 2 → E 2 := fun x => dch ψ (ψ.symm x) ((d i).Y (ψ.symm x)) with hy
  have hyc : ContinuousAt y (ψ p₀) := by
    have h1 := continuousAt_dch_Y (d := d i) hψ hpc hps
    rw [← hinv] at h1
    exact ContinuousAt.comp (f := ψ.symm) (g := fun q => dch ψ q ((d i).Y q)) h1
      (ψ.continuousAt_symm hxt)
  have hmap : Tendsto (fun z : ℝ × M => (z.1, ψ z.2)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 p₀)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (ψ p₀)) :=
    tendsto_fst.prodMk ((ψ.continuousAt hps).tendsto.comp tendsto_snd)
  have hn : Tendsto (fun z : ℝ × M => n z.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 p₀) (𝓝 (n p₀)) :=
    (h.continuousAt_n hpP).tendsto.comp tendsto_snd
  have hν : Tendsto (fun z : ℝ × M => transport F' n z.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 p₀)
      (𝓝 (transport F' n p₀)) :=
    ((h.unitNormal h').1.1.contMDiffAt
      (h.isClosed_P.isOpen_compl.mem_nhds hpP)).continuousAt.tendsto.comp tendsto_snd
  have h1 := ((hD.tendsto_sform hK (injective_read hF' hψ hps) hyc).comp hmap).inner (𝕜 := ℝ) hn
  -- the second derivative of the bump along the circle
  have hYc : Tendsto (fun z : ℝ × M => dch ψ z.2 ((d i).Y z.2)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 p₀)
      (𝓝 (dch ψ p₀ ((d i).Y p₀))) := (continuousAt_dch_Y hψ hpc hps).tendsto.comp tendsto_snd
  have hdσ : Tendsto (fun z : ℝ × M => fderiv ℝ (circFun (d i)) (ψ z.2)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 p₀)
      (𝓝 (fderiv ℝ (circFun (d i)) (ψ p₀))) :=
    ((hD.smooth_σ.continuous_fderiv (by simp)).tendsto _).comp
      ((ψ.continuousAt hps).tendsto.comp tendsto_snd)
  have hζ : Tendsto (fun z : ℝ × M => ζ (ψ z.2)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 p₀) (𝓝 (ζ (ψ p₀))) :=
    (hD.smooth_ζ.continuous.tendsto _).comp ((ψ.continuousAt hps).tendsto.comp tendsto_snd)
  have h2 := h1.add ((((tendsto_apply hdσ hYc).pow 2).mul hζ).mul (hν.inner (𝕜 := ℝ) hn))
  have hlim : 0 < inner ℝ (sform (F' ∘ ψ.symm) (ψ p₀) (y (ψ p₀)) (y (ψ p₀))) (n p₀) +
      fderiv ℝ (circFun (d i)) (ψ p₀) (dch ψ p₀ ((d i).Y p₀)) ^ 2 * ζ (ψ p₀) *
        inner ℝ (transport F' n p₀) (n p₀) := by
    simp only [hy, hinv]
    rw [← pur_eq hF' hψ hps, ← dρ_eq]
    exact hpos
  have hr : ∀ᶠ z : ℝ × M in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 p₀, 0 < z.1 :=
    tendsto_fst.eventually eventually_mem_nhdsWithin
  filter_upwards [h2.eventually_const_lt hlim, hr, tendsto_snd.eventually (ψ.open_source.mem_nhds hps)]
    with z hz hz0 hzs hzc
  have h3 := (mem_circle_iff (d i) hzs).1 hzc
  have h4 := (scaled_at_zero hD.smooth_σ hD.smooth_ζ hz0.ne' h3).2.2
  simp only [Function.comp_apply, hy, ψ.left_inv hzs] at hz
  have h5 : ∀ a : ℝ, inner ℝ a a = a ^ 2 := fun a => by
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [h4, inner_sub_left, real_inner_smul_left, h5] at hz
  linarith

omit [IsManifold (𝓡 2) ∞ M] [LinearOrder ι] in
/-- The derivative of the defining function on the field `Y` is continuous along the circle. -/
theorem continuousAt_dρ_Y {i : ι} {p : M} (hp : p ∈ (d i).circle) :
    ContinuousAt (fun q => (d i).dρ q ((d i).Y q)) p := by
  have hps := closedDisk_subset_round _ (circle_subset_closedDisk _ hp)
  have hpc := closedDisk_subset_coord _ (circle_subset_closedDisk _ hp)
  simp only [dρ_eq]
  exact tendsto_apply (((contDiff_circFun (d i)).continuous_fderiv (by simp)).continuousAt.tendsto.comp
    ((d i).round.continuousAt hps)) (continuousAt_dch_Y (d i).round_mem hpc hps)

/-- The step for one circle. -/
theorem band_step [T2Space M] [LocallyCompactSpace M] (h : Ctx N F n d P O) (h' : Ok N β C F F')
    (hg : ∀ p ∈ marked d, Good d n F' p) (hC : IsClosed C) (hCO : C ⊆ O) (i : ι) {U : Set M}
    (hU : IsOpen U) (hiU : (d i).circle ⊆ U) :
    ∃ F'', Ok N β C F F'' ∧ (∀ p ∈ marked d, Good d n F'' p) ∧
      (∀ p ∈ (d i).circle, 0 < pur d n F'' i p) ∧ (∀ q ∉ U, F'' q = F' q) ∧
      ∀ j, j ≠ i → ∀ p ∈ (d j).circle, F'' =ᶠ[𝓝 p] F' := by
  have hF' := h.imm' h'
  set ψ := (d i).round with hψ'
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := (d i).round_mem
  have hcs : (d i).circle ⊆ ψ.source :=
    (circle_subset_closedDisk _).trans (closedDisk_subset_round _)
  have hcc : (d i).circle ⊆ (d i).coord.source :=
    (circle_subset_closedDisk _).trans (closedDisk_subset_coord _)
  have hgc : ∀ p ∈ (d i).circle, ContinuousAt (pur d n F' i) p := fun p hp =>
    continuousAt_pur hF' i (hcc hp) (h.continuousAt_n (h.circle_notMem hp))
  -- the part of the circle that must be changed
  set S : Set M := (d i).circle ∩ pur d n F' i ⁻¹' Iic 0 with hS
  have hSc : IsCompact S := (isCompact_circle (d i)).of_isClosed_subset
    (ContinuousOn.preimage_isClosed_of_isClosed (fun p hp => (hgc p hp).continuousWithinAt)
      (isCompact_circle (d i)).isClosed isClosed_Iic) inter_subset_left
  have hSm : ∀ p ∈ S, p ∉ marked d := fun p hp hm => not_lt.2 hp.2 ((hg p hm).1 i hp.1)
  have hSC : ∀ p ∈ S, p ∉ C := fun p hp hpC => by
    have h1 := (h.good p (hCO hpC)).1 i hp.1
    rw [← pur_congr (h'.eq p hpC)] at h1
    exact not_lt.2 hp.2 h1
  set m : M → ℝ := fun p => (d i).dρ p ((d i).Y p) ^ 2 * inner ℝ (transport F' n p) (n p) with hm
  have hνc : ∀ p ∈ (d i).circle, ContinuousAt (transport F' n) p := fun p hp =>
    ((h.unitNormal h').1.1.contMDiffAt
      (h.isClosed_P.isOpen_compl.mem_nhds (h.circle_notMem hp))).continuousAt
  have hmc : ContinuousOn m S := fun p hp => (((continuousAt_dρ_Y hp.1).pow 2).mul
    ((hνc p hp.1).inner (𝕜 := ℝ) (h.continuousAt_n (h.circle_notMem hp.1)))).continuousWithinAt
  obtain ⟨c, hc0, hc⟩ := exists_mul_pos hSc (g := pur d n F' i)
    (fun p hp => (hgc p hp.1).continuousWithinAt) hmc fun p hp =>
      mul_pos (sq_pos_of_ne_zero (dρ_ne_zero hp.1 (hSm p hp))) (h.inner_pos h' (h.circle_notMem hp.1))
  -- the cutoff
  set W : Set M := U ∩ Cᶜ ∩ (marked d)ᶜ ∩ Pᶜ with hW
  have hWo : IsOpen W := ((hU.inter hC.isOpen_compl).inter
    (isClosed_marked h.position).isOpen_compl).inter h.isClosed_P.isOpen_compl
  obtain ⟨ζ, K, z1, z2, z3, z4, z5, z6, z7⟩ := exists_chart_cutoff (ψ := ψ) hSc
    (inter_subset_left.trans hcs) hWo fun p hp =>
      ⟨⟨⟨hiU hp.1, hSC p hp⟩, hSm p hp⟩, h.circle_notMem hp.1⟩
  have hSK : ∀ p ∈ S, ψ p ∈ K := fun p hp => by
    by_contra hK
    have h1 := (z7 p hp).eq_of_nhds
    rw [z5 _ hK] at h1
    exact zero_ne_one h1
  have hoff : ∀ q ∉ W, q ∉ ψ.symm '' K := by
    rintro _ hq ⟨x, hx, rfl⟩
    exact hq (z4 x hx)
  have hD : BumpData F' (transport F' n) ψ K (circFun (d i)) (fun x => c * ζ x) :=
    h.bumpData h' hψ z2 z3 (fun x hx => (z4 x hx).2) (contDiff_circFun _) (contDiff_const.mul z1)
      fun x hx => by rw [z5 x hx, mul_zero]
  have hdisj : Disjoint (ψ.symm '' K) C := disjoint_left.2 fun q hq hqC =>
    hoff q (fun hqW => hqW.1.1.2 hqC) hq
  have ev1 := h'.eventually h.imm.1 hD.fam hdisj
  have hKc : IsClosed (ψ.symm '' K) := hD.fam.isCompact_image.isClosed
  -- positivity along the circle
  have ev2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ (d i).circle, p ∈ (d i).circle → 0 < pur d n
      (addChart F' ψ (bumpFun (transport F' n) ψ (circFun (d i)) (fun x => c * ζ x) r)) i p := by
    refine eventually_forall_compact (isCompact_circle (d i)) fun p₀ hp₀ => ?_
    by_cases hK : ψ p₀ ∈ K
    · have hpos : 0 < pur d n F' i p₀ + (d i).dρ p₀ ((d i).Y p₀) ^ 2 * (c * ζ (ψ p₀)) *
          inner ℝ (transport F' n p₀) (n p₀) := by
        by_cases hpS : p₀ ∈ S
        · have h1 := hc p₀ hpS
          rw [(z7 p₀ hpS).eq_of_nhds, Pi.one_apply, mul_one]
          simp only [hm] at h1
          linarith
        · have h1 : 0 < pur d n F' i p₀ := not_le.1 fun h2 => hpS ⟨hp₀, h2⟩
          have h2 := h.inner_pos h' (h.circle_notMem hp₀)
          have h3 := z6 (ψ p₀)
          positivity
      filter_upwards [eventually_pur_pos h h' hD hp₀ hK hpos, tendsto_fst.eventually ev1,
        tendsto_snd.eventually (ψ.open_source.mem_nhds (hcs hp₀))] with z hz hz1 hz2 hzc
      rw [pur_eq (h.imm' hz1) hψ hz2]
      exact hz hzc
    · have hpK : p₀ ∉ ψ.symm '' K := by
        rintro ⟨x, hx, rfl⟩
        exact hK (by rwa [ψ.right_inv (z3 hx)])
      have h1 : 0 < pur d n F' i p₀ := not_le.1 fun h2 => hK (hSK p₀ ⟨hp₀, h2⟩)
      have h2 : ∀ᶠ q in 𝓝 p₀, q ∉ ψ.symm '' K ∧ 0 < pur d n F' i q :=
        (hKc.isOpen_compl.eventually_mem hpK).and
          ((hgc p₀ hp₀).tendsto.eventually_const_lt h1)
      filter_upwards [tendsto_snd.eventually h2] with z hz _
      rw [pur_congr (hD.fam.eventuallyEq hz.1 z.1)]
      exact hz.2
  -- the band does not meet the other circles
  set T : Set M := ⋃ j : {j // j ≠ i}, (d j).circle with hT
  have hTc : IsClosed T := ((locallyFinite_circle h.position).comp_injective
    Subtype.val_injective).isClosed_iUnion fun j => (isCompact_circle (d j)).isClosed
  have ev3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q ∈ T ∩ ψ.symm '' K, r < |circFun (d i) (ψ q)| := by
    refine eventually_forall_compact (hD.fam.isCompact_image.inter_left hTc) fun q hq => ?_
    have hqs : q ∈ ψ.source := hD.fam.image_subset hq.2
    have h1 : 0 < |circFun (d i) (ψ q)| := by
      refine abs_pos.2 fun h0 => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 hq.1
      have h2 := crossing_mem_marked (d := d) j.2 hj ((mem_circle_iff (d i) hqs).2 h0)
      exact hoff q (fun hqW => hqW.1.2 h2) hq.2
    have h2 : Tendsto (fun z : ℝ × M => |circFun (d i) (ψ z.2)|) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 q)
        (𝓝 |circFun (d i) (ψ q)|) :=
      (((contDiff_circFun (d i)).continuous.tendsto _).comp
        ((ψ.continuousAt hqs).tendsto.comp tendsto_snd)).abs
    have h3 : Tendsto (fun z : ℝ × M => z.1) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 q) (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    exact h3.eventually_lt h2 h1
  obtain ⟨r, ⟨⟨hr1, hr2⟩, hr3⟩, hr0⟩ := (((ev1.and ev2).and ev3).and
    (eventually_mem_nhdsWithin (a := (0 : ℝ)))).exists
  have hr0' : 0 < r := hr0
  refine ⟨_, hr1, fun p hp => (hg p hp).congr (hD.fam.eventuallyEq
    (hoff p fun hpW => hpW.1.2 hp) r), fun p hp => hr2 p hp hp, fun q hq =>
    hD.fam.off r q (hoff q fun hqW => hq hqW.1.1.1), fun j hj p hp => ?_⟩
  -- near a point of another circle the bump vanishes
  set Kr : Set (E 2) := K ∩ {x | |circFun (d i) x| ≤ r} with hKr
  have hKrc : IsCompact Kr :=
    z2.inter_right (isClosed_le (contDiff_circFun (d i)).continuous.abs continuous_const)
  have hKri : IsClosed (ψ.symm '' Kr) := (hKrc.image_of_continuousOn
    (ψ.continuousOn_symm.mono (inter_subset_left.trans z3))).isClosed
  have hpKr : p ∉ ψ.symm '' Kr := by
    rintro ⟨x, hx, rfl⟩
    have h1 := hr3 _ ⟨mem_iUnion.2 ⟨⟨j, hj⟩, hp⟩, x, hx.1, rfl⟩
    rw [ψ.right_inv (z3 hx.1)] at h1
    exact absurd h1 (not_lt.2 hx.2)
  filter_upwards [hKri.isOpen_compl.mem_nhds hpKr] with q hq
  refine addChart_off (fun x hx => ?_) hq
  by_cases hxK : x ∈ K
  · have h1 : r ≤ ‖circFun (d i) x‖ := le_of_lt (not_le.1 fun h2 => hx ⟨hxK, h2⟩)
    rw [bumpFun, scaled_eq_zero hr0' h1, zero_smul]
  · exact hD.bumpFun_off r hxK

/-- After all bands the pure vectors pair positively with the normal along all circles. -/
theorem exists_bands [T2Space M] [SecondCountableTopology M] (h : Ctx N F n d P O)
    (h' : Ok N β C F F') (hg : ∀ p ∈ marked d, Good d n F' p) (hC : IsClosed C) (hCO : C ⊆ O) :
    ∃ F₂, Ok N β C F F₂ ∧ ∀ p, Good d n F₂ p := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 2)
  have := countable_index h.position
  obtain ⟨U, u1, u2, u3⟩ := exists_locallyFinite_nhds (locallyFinite_circle h.position)
  obtain ⟨F₂, hF₂⟩ := exists_limit u3
    (fun F' => Ok N β C F F' ∧ ∀ p ∈ marked d, Good d n F' p)
    (fun i F' => ∀ p ∈ (d i).circle, 0 < pur d n F' i p) ⟨h', hg⟩ (by
      rintro i F' ⟨h1, h2⟩
      obtain ⟨F'', g1, g2, g3, g4, g5⟩ := band_step h h1 h2 hC hCO i (u1 i) (u2 i)
      refine ⟨F'', ⟨g1, g2⟩, g3, g4, fun j hj p hp => ?_⟩
      by_cases hji : j = i
      · subst hji
        exact g3 p hp
      · rw [pur_congr (g5 j hji p hp)]
        exact hj p hp)
  refine ⟨F₂, Ok.of_local fun p => ?_, fun p => ⟨fun i hi => ?_, fun i j hij hi hj => ?_⟩⟩
  · obtain ⟨F'', h1, -, h2⟩ := hF₂ p ∅
    exact ⟨F'', h1.1, h2⟩
  · obtain ⟨F'', -, h1, h2⟩ := hF₂ p {i}
    rw [pur_congr h2]
    exact h1 i (Finset.mem_singleton_self i) p hi
  · obtain ⟨F'', h1, -, h2⟩ := hF₂ p ∅
    exact ((h1.2 p (crossing_mem_marked hij hi hj)).congr h2).2 i j hij hi hj

end SurfaceEmbedding.Jets
