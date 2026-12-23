-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.EulerEven.Generic

@[expose] public section

/-!
# The number of tangent points of a generic immersion is even

Let `F` be generic for `w`. The number of pairs `(p, q)` with `F p - F q = t w` is constant modulo two
for `t > 0`, and it is zero for large `t`. For small `t` it is the number of points where `w` is tangent,
plus the contribution of the double points. These come in pairs `(p, q)`, `(q, p)` with equal
contributions.
-/

namespace SurfaceEmbedding.EulerEven

open Set Topology Filter Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F : M → E 4} {w : E 4}

/-- The pairs with difference `t w`. -/
def Sol (F : M → E 4) (w : E 4) (t : ℝ) : Set (M × M) := {x | F x.1 - F x.2 = t • w}

/-- The limits of the solutions as `t` tends to zero from above. -/
def Lim (F : M → E 4) (w : E 4) : Set (M × M) :=
  {x | (x.1 ≠ x.2 ∧ F x.1 = F x.2) ∨ (x.1 = x.2 ∧ w ∈ range (dmap F x.1))}

section Charts

variable {φ ψ : OpenPartialHomeomorph M (E 2)}

theorem mem_range_iff (hF : Smooth F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M}
    (hp : p ∈ φ.source) :
    w ∈ range (dmap F p) ↔ w ∈ range (fderiv ℝ (F ∘ φ.symm) (φ p)) := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨mfderiv (𝓡 2) (𝓡 2) φ p v, (dmap_eq_fderiv_read hF hφ hp v).symm⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨u, rfl⟩ := (chart_mdifferentiable hφ).mfderiv_surjective hp v
    exact ⟨u, dmap_eq_fderiv_read hF hφ hp u⟩

omit [ChartedSpace (E 2) M] in
theorem mem_sol_iff {x : M × M} (h1 : x.1 ∈ φ.source) (h2 : x.2 ∈ ψ.source) (t : ℝ) :
    x ∈ Sol F w t ↔ dif F φ ψ (φ x.1, ψ x.2) = t • w := by
  simp only [Sol, dif, mem_ofPred_eq, φ.left_inv h1, ψ.left_inv h2]

theorem mem_limSet (hF : Smooth F) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {y : M × M}
    (hy1 : y.1 ∈ φ.source) (hy2 : y.2 ∈ φ.source) (h : y ∈ Lim F w) :
    (φ y.1, φ y.2) ∈ LimSet (F ∘ φ.symm) w := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨fun h3 => h1 (φ.injOn hy1 hy2 h3), ?_⟩
    change F (φ.symm (φ y.1)) = F (φ.symm (φ y.2))
    rw [φ.left_inv hy1, φ.left_inv hy2, h2]
  · refine Or.inr ⟨?_, (mem_range_iff hF hφ hy1).1 h2⟩
    change φ y.1 = φ y.2
    rw [h1]

/-- A solution off the diagonal has a local parity. -/
theorem exists_locPar (hF : Smooth F) (hG : Good F w) {x : M × M} (hx : x.1 ≠ x.2) {t₀ : ℝ}
    (h0 : x ∈ Sol F w t₀) : ∃ z, LocPar (Sol F w) (𝓝[≠] t₀) (Sol F w t₀) x z := by
  obtain ⟨φ, hφ, ψ, hψ, hp, hq, h⟩ := hG.pair x.1 x.2 hx
  have hx' : x ∈ (φ.prod ψ).source := ⟨hp, hq⟩
  have hD : ContDiffAt ℝ ∞ (dif F φ ψ) (φ x.1, ψ x.2) :=
    (contDiffOn_dif hF hφ hψ).contDiffAt ((φ.open_target.prod ψ.open_target).mem_nhds
      ⟨φ.map_source hp, ψ.map_source hq⟩)
  have h1 : dif F φ ψ (φ x.1, ψ x.2) = t₀ • w := (mem_sol_iff hp hq t₀).1 h0
  have hdim : Module.finrank ℝ (E 2 × E 2) = Module.finrank ℝ (E 4) := by simp
  have key : ∀ z, LocPar (fun t : ℝ => {y | dif F φ ψ y = t • w}) (𝓝[≠] t₀)
      {y | dif F φ ψ y = t₀ • w} (φ x.1, ψ x.2) z →
      LocPar (Sol F w) (𝓝[≠] t₀) (Sol F w t₀) x z := fun z hz =>
    LocPar.of_chart (φ.prod ψ) hx' (fun t y hy => mem_sol_iff hy.1 hy.2 t)
      (fun y hy => (mem_sol_iff hy.1 hy.2 t₀).1) hz
  rcases h t₀ h0 with h2 | ⟨v, ℓ, h2, h3, h4⟩
  · exact ⟨1, key 1 (locPar_regular hdim hD h1 h2)⟩
  · exact ⟨0, key 0 (locPar_fold h4 hdim hD h1 h2 h3)⟩

/-- The local parity at a point where `w` is tangent. -/
theorem locPar_tangent (hF : Imm F) (hG : Good F w) {p : M} (h0 : w ∈ range (dmap F p)) :
    LocPar (Sol F w) (𝓝[>] 0) (Lim F w) (p, p) 1 := by
  obtain ⟨φ, hφ, hp, h⟩ := hG.tangent p
  obtain ⟨δ, hδ⟩ := (mem_range_iff hF.1 hφ hp).1 h0
  have hGr := CrossingControl.contDiffAt_read hF.1 hφ (φ.map_source hp)
  refine LocPar.of_chart (φ.prod φ) (Sol := fun t : ℝ =>
    {y : E 2 × E 2 | (F ∘ φ.symm) y.1 - (F ∘ φ.symm) y.2 = t • w}) (N := LimSet (F ∘ φ.symm) w)
    ⟨hp, hp⟩ (fun t y hy => mem_sol_iff hy.1 hy.2 t) ?_
    (locPar_diag (by simp) hGr
      (CrossingControl.injective_fderiv_read_imm hF hφ (φ.map_source hp)) hδ (h δ hδ))
  exact fun y hy => mem_limSet hF.1 hφ hy.1 hy.2

end Charts

section Away

omit [ChartedSpace (E 2) M] in
/-- Away from the solutions for `t₀` there are none for nearby `t`. -/
theorem no_sol (hF : Continuous F) {x : M × M} {t₀ : ℝ} (hx : x ∉ Sol F w t₀) :
    ∃ U ∈ 𝓝 x, ∀ᶠ t in 𝓝 t₀, Sol F w t ∩ U = ∅ := by
  have h1 : Continuous fun z : ℝ × (M × M) => F z.2.1 - F z.2.2 - z.1 • w := by fun_prop
  have h2 : ∀ᶠ z : ℝ × (M × M) in 𝓝 t₀ ×ˢ 𝓝 x, F z.2.1 - F z.2.2 - z.1 • w ≠ 0 := by
    rw [← nhds_prod_eq]
    exact h1.continuousAt.eventually_ne (x := (t₀, x)) (sub_ne_zero.2 hx)
  obtain ⟨P, hP, U, hU, h3⟩ := Filter.mem_prod_iff.1 h2
  refine ⟨U, hU, ?_⟩
  filter_upwards [hP] with t ht
  exact eq_empty_of_forall_notMem fun y hy =>
    h3 (mk_mem_prod ht hy.2) (sub_eq_zero.2 hy.1)

/-- Away from the limits there are no solutions for small `t`. -/
theorem no_sol_zero [IsManifold (𝓡 2) ∞ M] (hF : Imm F) {x : M × M} (hx : x ∉ Lim F w) :
    ∃ U ∈ 𝓝 x, Lim F w ∩ U = ∅ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), Sol F w t ∩ U = ∅ := by
  have hc : Continuous F := hF.1.continuous
  by_cases h1 : F x.1 = F x.2
  · have h2 : x.1 = x.2 := by
      by_contra h
      exact hx (Or.inl ⟨h, h1⟩)
    have h3 : w ∉ range (dmap F x.1) := fun h => hx (Or.inr ⟨h2, h⟩)
    have hφ : chartAt (E 2) x.1 ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
      IsManifold.chart_mem_maximalAtlas _
    have hp : x.1 ∈ (chartAt (E 2) x.1).source := mem_chart_source _ _
    set φ := chartAt (E 2) x.1
    obtain ⟨U, hU, h4, h5⟩ := no_solution
      (CrossingControl.contDiffAt_read hF.1 hφ (φ.map_source hp))
      (CrossingControl.injective_fderiv_read_imm hF hφ (φ.map_source hp))
      (fun h => h3 ((mem_range_iff hF.1 hφ hp).2 h))
    have hx' : x ∈ (φ.prod φ).source := ⟨hp, h2 ▸ hp⟩
    have hU' : U ∈ 𝓝 ((φ.prod φ) x) := by
      have h6 : (φ.prod φ) x = (φ x.1, φ x.1) := Prod.ext rfl (congrArg φ h2.symm)
      rwa [h6]
    refine ⟨(φ.prod φ).source ∩ (φ.prod φ) ⁻¹' U, inter_mem ((φ.prod φ).open_source.mem_nhds hx')
      ((φ.prod φ).continuousAt hx' hU'), eq_empty_of_forall_notMem fun y hy => ?_, ?_⟩
    · have h6 : (φ y.1, φ y.2) ∈ LimSet (F ∘ φ.symm) w ∩ U :=
        ⟨mem_limSet hF.1 hφ hy.2.1.1 hy.2.1.2 hy.1, hy.2.2⟩
      rw [h4] at h6
      exact h6
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have h6 : (φ y.1, φ y.2) ∈ {y : E 2 × E 2 | (F ∘ φ.symm) y.1 - (F ∘ φ.symm) y.2 = t • w} ∩ U :=
        ⟨(mem_sol_iff hy.2.1.1 hy.2.1.2 t).1 hy.1, hy.2.2⟩
      rw [h5 t ht] at h6
      exact h6
  · obtain ⟨U, hU, h2⟩ := no_sol (w := w) hc (t₀ := 0) (x := x)
      (fun h => h1 (sub_eq_zero.1 (by simpa [Sol] using h)))
    refine ⟨U ∩ {y | F y.1 ≠ F y.2}, inter_mem hU ?_, ?_, ?_⟩
    · exact (isOpen_ne_fun (hc.comp continuous_fst) (hc.comp continuous_snd)).mem_nhds h1
    · refine eq_empty_of_forall_notMem ?_
      rintro y ⟨h3 | h3, -, h4⟩
      · exact h4 h3.2
      · exact h4 (by rw [h3.1])
    · filter_upwards [nhdsWithin_le_nhds h2] with t ht
      rw [← inter_assoc, ht, empty_inter]

end Away

section Swap

omit [TopologicalSpace M] [ChartedSpace (E 2) M] in
theorem swap_mem_sol {x : M × M} {t : ℝ} : x.swap ∈ Sol F w t ↔ x ∈ Sol F w (-t) := by
  simp only [Sol, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap, neg_smul]
  rw [← neg_sub, neg_eq_iff_eq_neg]

omit [ChartedSpace (E 2) M] in
/-- The local parity at `t = 0` is the same at `(p, q)` and `(q, p)`. -/
theorem LocPar.swap {x : M × M} {z : ZMod 2}
    (h : LocPar (Sol F w) (𝓝[≠] 0) (Sol F w 0) x z) :
    LocPar (Sol F w) (𝓝[≠] 0) (Sol F w 0) x.swap z := by
  have h1 : LocPar (fun t => Sol F w (-t)) (𝓝[≠] 0) (Sol F w 0) x.swap z := by
    refine LocPar.of_chart (Homeomorph.prodComm M M).toOpenPartialHomeomorph (mem_univ _)
      (fun t y _ => swap_mem_sol.symm) (fun y _ hy => ?_) (by simpa using h)
    refine swap_mem_sol.2 ?_
    rwa [neg_zero]
  intro V hV
  obtain ⟨U, hU, hUV, hUN, hP⟩ := h1 V hV
  refine ⟨U, hU, hUV, hUN, ?_⟩
  have h2 : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 := (continuous_neg (G := ℝ)).tendsto 0
      rw [neg_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_ne_zero.2 ht
  filter_upwards [h2.eventually hP] with t ht
  simpa using ht

omit [ChartedSpace (E 2) M] in
theorem locPar_unique_choice {l : Filter ℝ} {N : Set (M × M)} {x : M × M}
    (h : ∃ z, LocPar (Sol F w) l N x z) (h1 : ¬ LocPar (Sol F w) l N x 1) :
    LocPar (Sol F w) l N x 0 := by
  obtain ⟨z, hz⟩ := h
  fin_cases z
  · exact hz
  · exact absurd hz h1

/-- Off the diagonal the limits of the solutions are the double points. -/
theorem LocPar.lim [T2Space M] {x : M × M} (hx : x.1 ≠ x.2) {z : ZMod 2}
    (h : LocPar (Sol F w) (𝓝[≠] 0) (Sol F w 0) x z) :
    LocPar (Sol F w) (𝓝[>] 0) (Lim F w) x z := by
  intro V hV
  obtain ⟨U, hU, hUV, hUN, hP⟩ := h (V ∩ {y | y.1 ≠ y.2})
    (inter_mem hV ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hx))
  refine ⟨U, hU, fun y hy => (hUV hy).1, fun y hy => hUN ⟨?_, hy.2⟩,
    nhdsWithin_mono 0 (fun t ht => ne_of_gt ht) hP⟩
  rcases hy.1 with h1 | h1
  · simp [Sol, h1.2]
  · exact absurd h1.1 (hUV hy.2).2

end Swap

section Parity

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M]

omit [IsManifold (𝓡 2) ∞ M] in
/-- For `t ≠ t₀` near `t₀ ≠ 0` the number of solutions is constant modulo two. -/
theorem exists_par (hF : Smooth F) (hG : Good F w) (hw : w ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    ∃ z, ∀ᶠ t in 𝓝[≠] t₀, Par (Sol F w t) z := by
  have hc : Continuous F := hF.continuous
  have hne : ∀ x ∈ Sol F w t₀, x.1 ≠ x.2 := by
    intro x hx h
    have h1 : F x.1 - F x.2 = t₀ • w := hx
    rw [h, sub_self] at h1
    exact smul_ne_zero ht₀ hw h1.symm
  choose! z hz using fun x (hx : x ∈ Sol F w t₀) => exists_locPar hF hG (hne x hx) hx
  have hcl : IsClosed (Sol F w t₀) := isClosed_eq (by fun_prop) continuous_const
  have hfin : (Sol F w t₀).Finite := finite_of_isolated fun x => by
    by_cases hx : x ∈ Sol F w t₀
    · obtain ⟨U, hU, -, hUN, -⟩ := hz x hx univ univ_mem
      exact ⟨U, hU, hUN⟩
    · refine ⟨(Sol F w t₀)ᶜ, hcl.isOpen_compl.mem_nhds hx, ?_⟩
      rw [inter_compl_self]
      exact empty_subset _
  refine ⟨_, eventually_par hfin z (fun x hx => ?_) fun x hx V hV => ?_⟩
  · obtain ⟨U, hU, h1⟩ := no_sol hc hx
    exact ⟨U, hU, nhdsWithin_le_nhds h1⟩
  · obtain ⟨U, hU, hUV, -, h1⟩ := hz x hx V hV
    exact ⟨U, hU, hUV, h1⟩

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
/-- For large `t` there are no solutions. -/
theorem eventually_empty (hF : Smooth F) (hw : w ≠ 0) :
    ∀ᶠ t : ℝ in atTop, Par (Sol F w t) 0 := by
  obtain ⟨C, hC⟩ := (isCompact_range hF.continuous).isBounded.exists_norm_le
  filter_upwards [eventually_gt_atTop (2 * C / ‖w‖), eventually_gt_atTop 0] with t ht ht0
  have h1 : Sol F w t = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have h2 : F x.1 - F x.2 = t • w := hx
    have h3 := norm_sub_le (F x.1) (F x.2)
    rw [h2, norm_smul, Real.norm_of_nonneg ht0.le] at h3
    rw [div_lt_iff₀ (norm_pos_iff.2 hw)] at ht
    linarith [hC _ (mem_range_self x.1), hC _ (mem_range_self x.2)]
  rw [h1]
  exact par_empty

/-- The number of points where `w` is tangent is even. -/
theorem par_tangent (hF : Imm F) (hG : Good F w) (hw : w ≠ 0) :
    Par {p | w ∈ range (dmap F p)} 0 := by
  classical
  -- the limits are isolated
  have hd0 : ∀ x ∈ Lim F w, x.1 ≠ x.2 → x ∈ Sol F w 0 := by
    rintro x (h1 | h1) h2
    · simp [Sol, h1.2]
    · exact absurd h1.1 h2
  let z : M × M → ZMod 2 := fun x => if x.1 = x.2 then 1 else
    if LocPar (Sol F w) (𝓝[≠] 0) (Sol F w 0) x 1 then 1 else 0
  have hz : ∀ x ∈ Lim F w, LocPar (Sol F w) (𝓝[>] 0) (Lim F w) x (z x) := by
    intro x hx
    by_cases h1 : x.1 = x.2
    · have h2 : w ∈ range (dmap F x.1) := by
        rcases hx with h3 | h3
        · exact absurd h1 h3.1
        · exact h3.2
      have h3 : x = (x.1, x.1) := Prod.ext rfl h1.symm
      have h4 : z x = 1 := by simp [z, h1]
      rw [h4, h3]
      exact locPar_tangent hF hG h2
    · refine LocPar.lim h1 ?_
      by_cases h2 : LocPar (Sol F w) (𝓝[≠] 0) (Sol F w 0) x 1
      · simp [z, h1, h2]
      · have h3 := locPar_unique_choice (exists_locPar hF.1 hG h1 (hd0 x hx h1)) h2
        simpa [z, h1, h2] using h3
  have hfin : (Lim F w).Finite := finite_of_isolated fun x => by
    by_cases hx : x ∈ Lim F w
    · obtain ⟨U, hU, -, hUN, -⟩ := hz x hx univ univ_mem
      exact ⟨U, hU, hUN⟩
    · obtain ⟨U, hU, h1, -⟩ := no_sol_zero hF hx
      exact ⟨U, hU, by rw [h1]; exact empty_subset _⟩
  have h0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Par (Sol F w t) (∑ x ∈ hfin.toFinset, z x) := by
    refine eventually_par hfin z (fun x hx => ?_) fun x hx V hV => ?_
    · obtain ⟨U, hU, -, h1⟩ := no_sol_zero hF hx
      exact ⟨U, hU, h1⟩
    · obtain ⟨U, hU, hUV, -, h1⟩ := hz x hx V hV
      exact ⟨U, hU, hUV, h1⟩
  have hsum : ∑ x ∈ hfin.toFinset, z x = 0 :=
    eq_of_punctured (fun t ht => exists_par hF.1 hG hw (ne_of_gt ht)) h0 (eventually_empty hF.1 hw)
  -- the double points come in pairs
  have hdouble : ∑ x ∈ hfin.toFinset with ¬ x.1 = x.2, z x = 0 := by
    refine Finset.sum_involution (fun x _ => x.swap) (fun x hx => ?_) (fun x hx _ h1 => ?_)
      (fun x hx => ?_) fun x _ => Prod.swap_swap x
    · have h1 : ¬ x.1 = x.2 := (Finset.mem_filter.1 hx).2
      have h2 : z x.swap = z x := by
        have h3 : LocPar (Sol F w) (𝓝[≠] 0) (Sol F w 0) x.swap 1 ↔
            LocPar (Sol F w) (𝓝[≠] 0) (Sol F w 0) x 1 :=
          ⟨fun h => by simpa using h.swap, fun h => h.swap⟩
        simp only [z, Prod.fst_swap, Prod.snd_swap, h1, Ne.symm h1, h3, ite_false]
      rw [h2]
      exact CharTwo.add_self_eq_zero _
    · exact (Finset.mem_filter.1 hx).2 (congrArg Prod.snd h1)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 ?_, fun h => h2 h.symm⟩
      rcases hfin.mem_toFinset.1 h1 with h3 | h3
      · exact Or.inl ⟨h3.1.symm, h3.2.symm⟩
      · exact absurd h3.1 h2
  have hdiag : ∑ x ∈ hfin.toFinset with x.1 = x.2, z x = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun x : M × M => x.1 = x.2), hdouble,
      add_zero] at hsum
    exact hsum
  have hset : (fun p : M => (p, p)) '' {p | w ∈ range (dmap F p)} =
      ((hfin.toFinset.filter fun x => x.1 = x.2 : Finset (M × M)) : Set (M × M)) := by
    ext x
    simp only [Finset.coe_filter, hfin.mem_toFinset, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Or.inr ⟨rfl, hp⟩, rfl⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h2 h1.1
      · exact ⟨x.1, h1.2, Prod.ext rfl h2⟩
  have hinj : Function.Injective fun p : M => (p, p) := fun p q h => congrArg Prod.fst h
  refine ⟨Set.Finite.of_finite_image (f := fun p : M => (p, p)) ?_ hinj.injOn, ?_⟩
  · rw [hset]
    exact Finset.finite_toSet _
  · rw [← InjOn.ncard_image hinj.injOn, hset, ncard_coe_finset, ← hdiag,
      Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2)) fun x hx => ?_]
    · simp
    · simp [z, (Finset.mem_filter.1 hx).2]

end Parity

end SurfaceEmbedding.EulerEven
