-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.RealizationCq.Normal
public import SurfaceEmbedding.Proofs.RealizationCq.Bounds

@[expose] public section

/-!
# The lower bound of the second fundamental form

If a family has the first and second derivatives of a velocity loop on the disk and converges to `F` with
two derivatives off the disk, then its second fundamental form has a uniform positive lower bound. The
proof takes limits along ultrafilters of pairs of a parameter and a point.
-/

namespace SurfaceEmbedding.RealizationCq

open Set Topology Manifold Filter
open scoped Manifold ContDiff

section Ultrafilters

/-- A uniform constant from constants along ultrafilters. -/
theorem exists_uniform {α : Type*} {L : Filter α} {Q : ℝ → α → Prop}
    (hQ : ∀ c c' a, c' ≤ c → Q c a → Q c' a)
    (h : ∀ 𝒰 : Ultrafilter α, (𝒰 : Filter α) ≤ L → ∃ c > 0, ∀ᶠ a in (𝒰 : Filter α), Q c a) :
    ∃ c > 0, ∀ᶠ a in L, Q c a := by
  by_contra hcon
  push Not at hcon
  let B : ℕ → Filter α := fun n => L ⊓ 𝓟 {a | ¬ Q (1 / ((n : ℝ) + 1)) a}
  have hB : ∀ n, (B n).NeBot := fun n => by
    rw [← frequently_iff_neBot]
    exact hcon _ (by positivity)
  have hanti : Antitone B := by
    intro i j hij
    refine inf_le_inf_left _ (principal_mono.2 fun a ha h1 => ha (hQ _ _ a ?_ h1))
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hne : (⨅ n, B n).NeBot := iInf_neBot_of_directed' hanti.directed_ge hB
  obtain ⟨c, hc, h1⟩ := h (Ultrafilter.of (⨅ n, B n))
    ((Ultrafilter.of_le _).trans ((iInf_le B 0).trans inf_le_left))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
  have h2 : ∀ᶠ a in (Ultrafilter.of (⨅ n, B n) : Filter α), ¬ Q (1 / ((n : ℝ) + 1)) a :=
    ((Ultrafilter.of_le _).trans ((iInf_le B n).trans inf_le_right)) (mem_principal_self _)
  obtain ⟨a, h3, h4⟩ := (h1.and h2).exists
  exact h4 (hQ _ _ a hn.le h3)

variable {M : Type*} [TopologicalSpace M]

theorem exists_limit [CompactSpace M] (𝒰 : Ultrafilter (ℝ × M)) :
    ∃ p₀, Tendsto Prod.snd (𝒰 : Filter (ℝ × M)) (𝓝 p₀) := by
  obtain ⟨p₀, -, h⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map Prod.snd) (by simp)
  exact ⟨p₀, h⟩

omit [TopologicalSpace M] in
/-- A uniform limit along points that converge. -/
theorem tendsto_of_unif {V X : Type*} [NormedAddCommGroup X] {f : ℝ → V → X} {K : Set V}
    (h : TendstoUniformlyOn f 0 (𝓝[>] 0) K) {l : Filter (ℝ × M)} (hl : Tendsto Prod.fst l (𝓝[>] 0))
    {x : M → V} (hx : ∀ᶠ s in l, x s.2 ∈ K) : Tendsto (fun s => f s.1 (x s.2)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hl.eventually (Metric.tendstoUniformlyOn_iff.1 h ε hε), hx] with s h1 h2
  rw [dist_comm]
  exact h1 _ h2

theorem tendsto_of_sub {τ X : Type*} [NormedAddCommGroup X] {l : Filter τ} {u v : τ → X} {w : X}
    {r : τ → ℝ} (hr : Tendsto r l (𝓝 0)) (h : ∀ᶠ s in l, ‖u s - v s‖ ≤ r s) (hv : Tendsto v l (𝓝 w)) :
    Tendsto u l (𝓝 w) := by
  have h1 : Tendsto (fun s => u s - v s) l (𝓝 0) := squeeze_zero_norm' h hr
  simpa using h1.add hv

theorem tendsto_apply2 {τ : Type*} {n : ℕ} {l : Filter τ} {u : τ → E 2 →L[ℝ] E 2 →L[ℝ] E n}
    {w : E 2 →L[ℝ] E 2 →L[ℝ] E n} (h : Tendsto u l (𝓝 w)) (v v' : E 2) :
    Tendsto (fun s => u s v v') l (𝓝 (w v v')) :=
  (((ContinuousLinearMap.apply ℝ (E n) v').comp
    (ContinuousLinearMap.apply ℝ (E 2 →L[ℝ] E n) v)).continuous.tendsto w).comp h

end Ultrafilters

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

theorem contDiffAt_fderiv2 {n : ℕ} {G : E 2 → E n} {x : E 2} (h : ContDiffAt ℝ ∞ G x) :
    ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ G)) x := (contDiffAt_fderiv h).fderiv_right (by simp)

section Local

/-- A vector that is a unit vector for `g₀` with a lower bound of the second form, from the second form in a
chart. -/
theorem exists_unit {F : M → E 4} (hF : Imm F) {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (g₀ : Met M) {x v₀ : E 2} (hx : x ∈ φ.target)
    (hv₀ : v₀ ≠ 0) {Λ m : ℝ} (hΛ : tenForm (fun p => g₀.inner p : Ten M) φ x v₀ v₀ ≤ Λ) (hm : 0 ≤ m)
    (h : m ≤ ‖sform (F ∘ φ.symm) x v₀ v₀‖) : ∃ v : TangentSpace (𝓡 2) (φ.symm x),
      g₀.inner (φ.symm x) v v = 1 ∧ m / Λ ≤ ‖secondForm F (φ.symm x) v v‖ := by
  set u : TangentSpace (𝓡 2) (φ.symm x) := mfderiv (𝓡 2) (𝓡 2) φ.symm x v₀ with hu
  have hu0 : u ≠ 0 := mfderiv_symm_ne_zero hφ hx hv₀
  have hg : 0 < g₀.inner (φ.symm x) u u := g₀.pos _ u hu0
  have hgΛ : g₀.inner (φ.symm x) u u ≤ Λ := hΛ
  set t := (√(g₀.inner (φ.symm x) u u))⁻¹ with ht
  have ht2 : t * t = (g₀.inner (φ.symm x) u u)⁻¹ := by
    rw [ht, ← mul_inv, Real.mul_self_sqrt hg.le]
  have hp : φ.symm x ∈ φ.source := φ.map_target hx
  have h1 : dch φ (φ.symm x) u = v₀ := by
    have h2 := (mdifferentiable_of_mem hφ).comp_symm_deriv hx
    exact congrArg (fun L => L v₀) h2
  refine ⟨t • u, ?_, ?_⟩
  · have h3 : g₀.inner (φ.symm x) (t • u) (t • u) = t * (t * g₀.inner (φ.symm x) u u) := by
      simp [map_smul, smul_eq_mul]
    rw [h3, ← mul_assoc, ht2, inv_mul_cancel₀ hg.ne']
  · have h3 : dch φ (φ.symm x) (t • u) = t • v₀ := by
      rw [← h1]
      exact map_smul (dch φ (φ.symm x)) t u
    have h4 : sform (F ∘ φ.symm) x (t • v₀) (t • v₀) = (t * t) • sform (F ∘ φ.symm) x v₀ v₀ := by
      have h5 : Function.Injective (fderiv ℝ (F ∘ φ.symm) x) := by
        have h6 := injective_read hF hφ hp
        rwa [φ.right_inv hx] at h6
      simp only [sform, ← nproj_eq h5, map_smul, smul_apply, smul_smul]
    have h5 : secondForm F (φ.symm x) (t • u) (t • u) = (t * t) • sform (F ∘ φ.symm) x v₀ v₀ := by
      rw [← h4]
      refine (secondForm_eq hF hφ hp _ _).trans ?_
      rw [φ.right_inv hx]
      exact congrArg₂ (sform (F ∘ φ.symm) x) h3 h3
    rw [h5, norm_smul, ht2, Real.norm_of_nonneg (inv_nonneg.2 hg.le), div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hg hgΛ) h hm (inv_nonneg.2 hg.le)

/-- The lower bound along an ultrafilter, from the limits of the derivatives in a chart. -/
theorem form_lower {f : ℝ → M → E 4} (g₀ : Met M) {𝒰 : Ultrafilter (ℝ × M)}
    {φ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p₀ : M}
    (hp₀ : p₀ ∈ φ.source) (hp : Tendsto Prod.snd (𝒰 : Filter (ℝ × M)) (𝓝 p₀))
    (hf : ∀ᶠ s in (𝒰 : Filter (ℝ × M)), Imm (f s.1)) {v₀ : E 2} (hv₀ : v₀ ≠ 0) {A : E 2 →L[ℝ] E 4}
    (hA : Function.Injective A) {w : E 4}
    (h1 : Tendsto (fun s : ℝ × M => fderiv ℝ (f s.1 ∘ φ.symm) (φ s.2)) 𝒰 (𝓝 A))
    (h2 : Tendsto (fun s : ℝ × M => fderiv ℝ (fderiv ℝ (f s.1 ∘ φ.symm)) (φ s.2) v₀ v₀) 𝒰 (𝓝 w))
    (hw : nproj A w ≠ 0) : ∃ c > 0, ∀ᶠ s in (𝒰 : Filter (ℝ × M)), ∃ v : TangentSpace (𝓡 2) s.2,
      g₀.inner s.2 v v = 1 ∧ c ≤ ‖secondForm (f s.1) s.2 v v‖ := by
  have h3 : Tendsto (fun s : ℝ × M => ‖sform (f s.1 ∘ φ.symm) (φ s.2) v₀ v₀‖) 𝒰 (𝓝 ‖nproj A w‖) :=
    (tendsto_nproj hA h1 h2).norm
  have hm : 0 < ‖nproj A w‖ := norm_pos_iff.2 hw
  have h4 : ContinuousAt (fun p => tenForm (fun p => g₀.inner p : Ten M) φ (φ p) v₀ v₀) p₀ := by
    have h5 := (((isSmoothSym_met g₀).contDiffOn_tenForm hφ).continuousOn.continuousAt
      (φ.open_target.mem_nhds (φ.map_source hp₀))).comp (φ.continuousAt hp₀)
    exact (h5.clm_apply continuousAt_const).clm_apply continuousAt_const
  set Λ := |tenForm (fun p => g₀.inner p : Ten M) φ (φ p₀) v₀ v₀| + 1 with hΛ
  have hΛ0 : 0 < Λ := by positivity
  refine ⟨‖nproj A w‖ / 2 / Λ, by positivity, ?_⟩
  filter_upwards [hf, h3.eventually_const_lt (half_lt_self hm), hp (φ.open_source.mem_nhds hp₀),
    hp (h4.eventually_lt continuousAt_const (show tenForm (fun p => g₀.inner p : Ten M) φ (φ p₀) v₀ v₀ <
      Λ from (le_abs_self _).trans_lt (lt_add_one _)))] with s h5 h6 h7 h8
  have h9 := exists_unit h5 hφ g₀ (φ.map_source h7) hv₀ (le_of_lt h8) (by positivity) h6.le
  rwa [φ.left_inv h7] at h9

end Local

section Global

variable {F : M → E 4} {d : CoordDisk M} {a : M → ℝ} {f : ℝ → M → E 4}

omit [IsManifold (𝓡 2) ∞ M] in
/-- The limits on the open disk. -/
theorem disk_limits [T2Space M] (hF : Imm F) (V : VelocityLoop F d a)
    (hf : ∀ᶠ z in 𝓝[>] (0 : ℝ), Imm (f z))
    (hx : TendstoUniformlyOn (fun z x => pdv 0 (d.read (f z)) x - V.lead x (x 0 / z)) 0 (𝓝[>] 0)
      (d.coord '' d.carrier))
    (hy : TendstoUniformlyOn (fun z x => pdv 1 (d.read (f z)) x - pdv 1 (d.read F) x) 0 (𝓝[>] 0)
      (d.coord '' d.carrier))
    (hyy : TendstoUniformlyOn
      (fun z x => pdv 1 (pdv 1 (d.read (f z))) x - pdv 1 (pdv 1 (d.read F)) x) 0 (𝓝[>] 0)
      (d.coord '' d.carrier)) {𝒰 : Ultrafilter (ℝ × M)}
    (hz : Tendsto Prod.fst (𝒰 : Filter (ℝ × M)) (𝓝[>] 0))
    (hd : ∀ᶠ s in (𝒰 : Filter (ℝ × M)), s.2 ∈ d.carrier) {p₀ : M}
    (hp : Tendsto Prod.snd (𝒰 : Filter (ℝ × M)) (𝓝 p₀)) :
    p₀ ∈ d.closedDisk ∧ ∃ θ₀ : ℝ,
      Tendsto (fun s : ℝ × M => fderiv ℝ (f s.1 ∘ d.coord.symm) (d.coord s.2)) 𝒰
        (𝓝 (cols (V.lead (d.coord p₀) θ₀) (pdv 1 (d.read F) (d.coord p₀)))) ∧
      Tendsto (fun s : ℝ × M => fderiv ℝ (fderiv ℝ (f s.1 ∘ d.coord.symm)) (d.coord s.2) (e 1) (e 1)) 𝒰
        (𝓝 (pdv 1 (pdv 1 (d.read F)) (d.coord p₀))) := by
  have hp₀ : p₀ ∈ d.closedDisk := (Oblique.isCompact_closedDisk d).isClosed.mem_of_tendsto hp
    (hd.mono fun s hs => Oblique.carrier_subset d hs)
  have hs₀ := d.image_subset hp₀
  have ht₀ := d.coord.map_source hs₀
  have hc : Tendsto (fun s : ℝ × M => d.coord s.2) 𝒰 (𝓝 (d.coord p₀)) :=
    (d.coord.continuousAt hs₀).tendsto.comp hp
  have hm : ∀ᶠ s in (𝒰 : Filter (ℝ × M)), d.coord s.2 ∈ d.coord '' d.carrier :=
    hd.mono fun s hs => mem_image_of_mem _ hs
  have hG : ContDiffOn ℝ ∞ (d.read F) d.coord.target := Oblique.contDiffOn_read hF.1 d.coord_mem
  have hG1 := fun i => Oblique.contDiffOn_pdv d.coord.open_target hG i
  have lim : ∀ {H : E 2 → E 4}, ContDiffOn ℝ ∞ H d.coord.target →
      Tendsto (fun s : ℝ × M => H (d.coord s.2)) 𝒰 (𝓝 (H (d.coord p₀))) := fun hH =>
    (hH.continuousOn.continuousAt (d.coord.open_target.mem_nhds ht₀)).tendsto.comp hc
  -- the phase modulo the period
  set ϑ : ℝ × M → ℝ := fun s => toIcoMod Real.two_pi_pos 0 (d.coord s.2 0 / s.1) with hϑ
  obtain ⟨θ₀, -, hθ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).ultrafilter_le_nhds
    (𝒰.map ϑ) (by
      have h2 : ∀ᶠ s in (𝒰 : Filter (ℝ × M)), ϑ s ∈ Icc (0 : ℝ) (2 * Real.pi) :=
        .of_forall fun s => by
          have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 (d.coord s.2 0 / s.1)
          exact ⟨h1.1, by simpa using h1.2.le⟩
      exact le_principal_iff.2 (mem_map.2 h2))
  have hθ' : Tendsto ϑ 𝒰 (𝓝 θ₀) := hθ
  have hj₀ := V.jet_mem p₀ hp₀
  -- the leading derivative
  have hjc : ContinuousAt (fun x => ((x, jet (d.read F) x) : PosJet)) (d.coord p₀) :=
    continuousAt_id.prodMk ((Oblique.continuousOn_jet d.coord.open_target hG).continuousAt
      (d.coord.open_target.mem_nhds ht₀))
  have hosc : Tendsto (fun s : ℝ × M => osc V (d.coord s.2, jet (d.read F) (d.coord s.2)) (ϑ s)) 𝒰
      (𝓝 (osc V (d.coord p₀, jet (d.read F) (d.coord p₀)) θ₀)) := by
    have h1 : ContinuousAt (fun w : PosJet × ℝ => osc V w.1 w.2)
        ((d.coord p₀, jet (d.read F) (d.coord p₀)), θ₀) :=
      (contDiffOn_osc V).continuousOn.continuousAt
        ((V.isOpen_N.prod isOpen_univ).mem_nhds ⟨hj₀, mem_univ _⟩)
    exact h1.tendsto.comp ((hjc.tendsto.comp hc).prodMk_nhds hθ')
  have hlead : Tendsto (fun s : ℝ × M => V.lead (d.coord s.2) (d.coord s.2 0 / s.1)) 𝒰
      (𝓝 (V.lead (d.coord p₀) θ₀)) := by
    rw [lead_eq]
    refine ((lim (hG1 0)).add hosc).congr' ?_
    filter_upwards [hd] with s hs
    have hj := V.jet_mem s.2 (Oblique.carrier_subset d hs)
    rw [lead_eq, hϑ]
    congr 1
    exact (osc_periodic V _ hj).sub_zsmul_eq _
  have hX : Tendsto (fun s : ℝ × M => pdv 0 (d.read (f s.1)) (d.coord s.2)) 𝒰
      (𝓝 (V.lead (d.coord p₀) θ₀)) := by
    simpa using (tendsto_of_unif hx hz (x := d.coord) hm).add hlead
  have hY : Tendsto (fun s : ℝ × M => pdv 1 (d.read (f s.1)) (d.coord s.2)) 𝒰
      (𝓝 (pdv 1 (d.read F) (d.coord p₀))) := by
    simpa using (tendsto_of_unif hy hz (x := d.coord) hm).add (lim (hG1 1))
  have hC : Tendsto (fun s : ℝ × M => pdv 1 (pdv 1 (d.read (f s.1))) (d.coord s.2)) 𝒰
      (𝓝 (pdv 1 (pdv 1 (d.read F)) (d.coord p₀))) := by
    simpa using (tendsto_of_unif hyy hz (x := d.coord) hm).add
      (lim (Oblique.contDiffOn_pdv d.coord.open_target (hG1 1) 1))
  refine ⟨hp₀, θ₀, ?_, ?_⟩
  · refine ((contDiff_cols (n := 4)).continuous.continuousAt.tendsto.comp
      (hX.prodMk_nhds hY)).congr fun s => ?_
    exact (eq_cols (fderiv ℝ (f s.1 ∘ d.coord.symm) (d.coord s.2))).symm
  · refine hC.congr' ?_
    filter_upwards [hz.eventually hf, hd] with s h1 h2
    exact pdv_pdv ((Oblique.contDiffOn_read h1.1 d.coord_mem).contDiffAt (d.coord.open_target.mem_nhds
      (d.coord.map_source (d.image_subset (Oblique.carrier_subset d h2))))) 1 1

omit [IsManifold (𝓡 2) ∞ M] in
/-- The limits off the open disk. -/
theorem exterior_limits (hF : Smooth F) (hf : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (f z)) {S : Set M}
    (hext : TendstoCq 2 f F S) {𝒰 : Ultrafilter (ℝ × M)}
    (hz : Tendsto Prod.fst (𝒰 : Filter (ℝ × M)) (𝓝[>] 0))
    (hd : ∀ᶠ s in (𝒰 : Filter (ℝ × M)), s.2 ∈ S) {p₀ : M}
    (hp : Tendsto Prod.snd (𝒰 : Filter (ℝ × M)) (𝓝 p₀)) {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp₀ : p₀ ∈ φ.source) :
    Tendsto (fun s : ℝ × M => fderiv ℝ (f s.1 ∘ φ.symm) (φ s.2)) 𝒰
        (𝓝 (fderiv ℝ (F ∘ φ.symm) (φ p₀))) ∧
      ∀ v w, Tendsto (fun s : ℝ × M => fderiv ℝ (fderiv ℝ (f s.1 ∘ φ.symm)) (φ s.2) v w) 𝒰
        (𝓝 (fderiv ℝ (fderiv ℝ (F ∘ φ.symm)) (φ p₀) v w)) := by
  have ht₀ := φ.map_source hp₀
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (φ.open_target.mem_nhds ht₀)
  have hc : Tendsto (fun s : ℝ × M => φ s.2) 𝒰 (𝓝 (φ p₀)) := (φ.continuousAt hp₀).tendsto.comp hp
  have hm : ∀ᶠ s in (𝒰 : Filter (ℝ × M)), φ s.2 ∈ Metric.closedBall (φ p₀) r ∩ φ.symm ⁻¹' S := by
    filter_upwards [hc (Metric.closedBall_mem_nhds _ hr), hd, hp (φ.open_source.mem_nhds hp₀)]
      with s h1 h2 h3
    exact ⟨h1, by rw [mem_preimage, φ.left_inv h3]; exact h2⟩
  have hG := (Oblique.contDiffOn_read hF hφ).contDiffAt (φ.open_target.mem_nhds ht₀)
  have hu : ∀ᶠ s in (𝒰 : Filter (ℝ × M)),
      ContDiffAt ℝ ∞ (f s.1 ∘ φ.symm) (φ s.2) ∧ ContDiffAt ℝ ∞ (F ∘ φ.symm) (φ s.2) := by
    filter_upwards [hz.eventually hf, hm] with s h1 h2
    exact ⟨(Oblique.contDiffOn_read h1 hφ).contDiffAt (φ.open_target.mem_nhds (hrt h2.1)),
      (Oblique.contDiffOn_read hF hφ).contDiffAt (φ.open_target.mem_nhds (hrt h2.1))⟩
  have h1 := tendsto_of_unif (hext φ hφ _ hrt (isCompact_closedBall _ _) 1 one_le_two) hz (x := φ) hm
  have h2 := tendsto_of_unif (hext φ hφ _ hrt (isCompact_closedBall _ _) 2 le_rfl) hz (x := φ) hm
  have key : ∀ s : ℝ × M, ContDiffAt ℝ ∞ (f s.1 ∘ φ.symm) (φ s.2) ∧
      ContDiffAt ℝ ∞ (F ∘ φ.symm) (φ s.2) →
      fderiv ℝ (fun y => f s.1 (φ.symm y) - F (φ.symm y)) =ᶠ[𝓝 (φ s.2)]
        fun y => fderiv ℝ (f s.1 ∘ φ.symm) y - fderiv ℝ (F ∘ φ.symm) y := by
    intro s hs
    obtain ⟨t, hto, hxt, ht⟩ := exists_open_contDiffOn hs.1 1
    obtain ⟨t', hto', hxt', ht'⟩ := exists_open_contDiffOn hs.2 1
    filter_upwards [hto.mem_nhds hxt, hto'.mem_nhds hxt'] with y hy hy'
    exact fderiv_fun_sub ((ht.contDiffAt (hto.mem_nhds hy)).differentiableAt (by simp))
      ((ht'.contDiffAt (hto'.mem_nhds hy')).differentiableAt (by simp))
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero] at h1
    refine tendsto_of_sub h1 (hu.mono fun s hs => ?_)
      ((contDiffAt_fderiv hG).continuousAt.tendsto.comp hc)
    rw [norm_iteratedFDeriv_one, (key s hs).eq_of_nhds]
    rfl
  · intro v w
    rw [tendsto_zero_iff_norm_tendsto_zero] at h2
    refine tendsto_apply2 (tendsto_of_sub (X := E 2 →L[ℝ] E 2 →L[ℝ] E 4) h2 (hu.mono fun s hs => ?_)
      ((contDiffAt_fderiv2 hG).continuousAt.tendsto.comp hc)) v w
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, (key s hs).fderiv_eq]
    refine le_of_eq (congrArg norm ?_)
    exact (fderiv_fun_sub ((contDiffAt_fderiv hs.1).differentiableAt (by simp))
      ((contDiffAt_fderiv hs.2).differentiableAt (by simp))).symm

/-- A bilinear symmetric map that is not zero is not zero on the diagonal. -/
theorem exists_diagonal {F : M → E 4} (hF : Imm F) {p : M} (h : ∃ v w, secondForm F p v w ≠ 0) :
    ∃ v₀ : E 2, v₀ ≠ 0 ∧ secondForm F p v₀ v₀ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ v, secondForm F p v v = 0 := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp [secondForm, secondFormIn]
    · exact hcon v hv
  obtain ⟨v, w, hvw⟩ := h
  have hφ : chartAt (E 2) p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hs : secondForm F p v w = secondForm F p w v := by
    have h1 : ContDiffAt ℝ ∞ (F ∘ (chartAt (E 2) p).symm) (chartAt (E 2) p p) :=
      (Oblique.contDiffOn_read hF.1 hφ).contDiffAt
        ((chartAt (E 2) p).open_target.mem_nhds (mem_chart_target _ p))
    rw [secondForm, secondForm, secondFormIn, secondFormIn, h1.isSymmSndFDerivAt (by simp) v w]
  have h2 : secondForm F p (v + w) (v + w) = secondForm F p v v + secondForm F p w w +
      (secondForm F p v w + secondForm F p w v) := by
    simp only [secondForm, secondFormIn, map_add, add_apply]
    abel
  rw [h0, h0, h0, zero_add, zero_add, ← hs, ← two_smul ℝ] at h2
  exact hvw ((smul_eq_zero.1 h2.symm).resolve_left two_ne_zero)

theorem injective_of_gramDet {n : ℕ} {A : E 2 →L[ℝ] E n} (h : 0 < gramDet A) : Function.Injective A := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [eq_e_add_e v, map_add, map_smul, map_smul] at hv
  have h0 := congrArg (fun w => inner ℝ w (A (e 0))) hv
  have h1 := congrArg (fun w => inner ℝ w (A (e 1))) hv
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h0 h1
  rw [real_inner_comm (A (e 0)) (A (e 1))] at h0
  rw [gramDet] at h
  have h2 : v 0 = 0 := by
    refine (mul_eq_zero.1 (?_ : v 0 * _ = 0)).resolve_right h.ne'
    linear_combination inner ℝ (A (e 1)) (A (e 1)) * h0 - inner ℝ (A (e 0)) (A (e 1)) * h1
  have h3 : v 1 = 0 := by
    refine (mul_eq_zero.1 (?_ : v 1 * _ = 0)).resolve_right h.ne'
    linear_combination inner ℝ (A (e 0)) (A (e 0)) * h1 - inner ℝ (A (e 0)) (A (e 1)) * h0
  rw [eq_e_add_e v, h2, h3, zero_smul, zero_smul, add_zero]

/-- Smooth maps whose metrics converge to a positive definite tensor are immersions. -/
theorem eventually_imm [CompactSpace M] {h : Ten M} (hs : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (f z))
    (hh : IsSmoothSym h) (hpos : IsPos h) (ht : TenTendsto (fun z => gam (f z)) h) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), Imm (f z) := by
  have key : ∀ᶠ s in 𝓝[>] (0 : ℝ) ×ˢ (⊤ : Filter M), Function.Injective (dmap (f s.1) s.2) := by
    refine mem_iff_ultrafilter.2 fun 𝒰 hle => ?_
    have hz : Tendsto Prod.fst (𝒰 : Filter (ℝ × M)) (𝓝[>] 0) := tendsto_fst.mono_left hle
    obtain ⟨p₀, hp⟩ := exists_limit 𝒰
    have hφ : chartAt (E 2) p₀ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
      IsManifold.chart_mem_maximalAtlas p₀
    have hs₀ := mem_chart_source (E 2) p₀
    set φ := chartAt (E 2) p₀
    have ht₀ := φ.map_source hs₀
    obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (φ.open_target.mem_nhds ht₀)
    have hc : Tendsto (fun s : ℝ × M => φ s.2) 𝒰 (𝓝 (φ p₀)) := (φ.continuousAt hs₀).tendsto.comp hp
    have h1 : ∀ i j, Tendsto (fun s : ℝ × M => tenMat (gam (f s.1)) φ (φ s.2) i j) 𝒰
        (𝓝 (tenMat h φ (φ p₀) i j)) := by
      intro i j
      have h2 := (tendsto_of_unif (ht φ hφ _ hrt (isCompact_closedBall _ _) i j) hz (x := φ)
        (hc (Metric.closedBall_mem_nhds _ hr))).add (((hh.2 φ hφ i j).continuousOn.continuousAt
          (φ.open_target.mem_nhds ht₀)).tendsto.comp hc)
      simpa using h2
    have h3 : 0 < tenMat h φ (φ p₀) 0 0 * tenMat h φ (φ p₀) 1 1 - tenMat h φ (φ p₀) 0 1 ^ 2 := by
      have h4 := (hpos.posDef_tenMat hh.1 hφ ht₀).det_pos
      rw [Matrix.det_fin_two] at h4
      have h5 : tenMat h φ (φ p₀) 1 0 = tenMat h φ (φ p₀) 0 1 := hh.1 _ _ _
      rw [h5] at h4
      rw [sq]
      exact h4
    have h6 := (((h1 0 0).mul (h1 1 1)).sub ((h1 0 1).pow 2)).eventually_const_lt h3
    filter_upwards [hz.eventually hs, h6, hp (φ.open_source.mem_nhds hs₀)] with s h7 h8 h9
    refine Oblique.injective_dmap h7 hφ h9 (injective_of_gramDet ?_)
    rw [tenMat_gam h7 hφ (φ.map_source h9), tenMat_gam h7 hφ (φ.map_source h9),
      tenMat_gam h7 hφ (φ.map_source h9)] at h8
    exact h8
  filter_upwards [hs, key.curry] with z h1 h2 using ⟨h1, fun p => (eventually_top.1 h2) p⟩

/-- **The lower bound** from the asymptotics on the disk and the convergence off the disk. -/
theorem secondLower_of_asymptotics [T2Space M] [CompactSpace M] (hF : Imm F) (hnz : NonzeroOn F univ)
    (V : VelocityLoop F d a) (hf : ∀ᶠ z in 𝓝[>] (0 : ℝ), Imm (f z))
    (hx : TendstoUniformlyOn (fun z x => pdv 0 (d.read (f z)) x - V.lead x (x 0 / z)) 0 (𝓝[>] 0)
      (d.coord '' d.carrier))
    (hy : TendstoUniformlyOn (fun z x => pdv 1 (d.read (f z)) x - pdv 1 (d.read F) x) 0 (𝓝[>] 0)
      (d.coord '' d.carrier))
    (hyy : TendstoUniformlyOn
      (fun z x => pdv 1 (pdv 1 (d.read (f z))) x - pdv 1 (pdv 1 (d.read F)) x) 0 (𝓝[>] 0)
      (d.coord '' d.carrier)) (hext : TendstoCq 2 f F d.carrierᶜ) : SecondLower f := by
  intro g₀
  have key := exists_uniform (L := 𝓝[>] (0 : ℝ) ×ˢ (⊤ : Filter M))
    (Q := fun c (s : ℝ × M) => ∃ v : TangentSpace (𝓡 2) s.2,
      g₀.inner s.2 v v = 1 ∧ c ≤ ‖secondForm (f s.1) s.2 v v‖)
    (fun c c' s hc ⟨v, h1, h2⟩ => ⟨v, h1, hc.trans h2⟩) fun 𝒰 hle => by
      have hz : Tendsto Prod.fst (𝒰 : Filter (ℝ × M)) (𝓝[>] 0) := tendsto_fst.mono_left hle
      have hfu := hz.eventually hf
      obtain ⟨p₀, hp⟩ := exists_limit 𝒰
      by_cases hd : ∀ᶠ s in (𝒰 : Filter (ℝ × M)), s.2 ∈ d.carrier
      · obtain ⟨hp₀, θ₀, h1, h2⟩ := disk_limits hF V hf hx hy hyy hz hd hp
        obtain ⟨h3, h4⟩ := lead_independent V (V.jet_mem p₀ hp₀) θ₀
        exact form_lower g₀ d.coord_mem (d.image_subset hp₀) hp hfu
          (by rw [← norm_ne_zero_iff, Oblique.norm_e]; exact one_ne_zero) h3 h1 h2 h4
      · have hd' : ∀ᶠ s in (𝒰 : Filter (ℝ × M)), s.2 ∈ d.carrierᶜ := Ultrafilter.eventually_not.2 hd
        have hφ : chartAt (E 2) p₀ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
          IsManifold.chart_mem_maximalAtlas p₀
        have hs₀ := mem_chart_source (E 2) p₀
        obtain ⟨h1, h2⟩ := exterior_limits hF.1 (hf.mono fun _ h => h.1) hext hz hd' hp hφ hs₀
        obtain ⟨v₀, hv₀, h3⟩ := exists_diagonal hF (hnz p₀ (mem_univ _))
        refine form_lower g₀ hφ hs₀ hp hfu hv₀ (injective_read hF hφ hs₀) h1
          (h2 v₀ v₀) ?_
        rwa [← normalProj_eq hF hφ hs₀]
  obtain ⟨c, hc, h⟩ := key
  refine ⟨c, hc, ?_⟩
  have h1 := h.curry
  filter_upwards [h1] with z hz p using (eventually_top.1 hz) p

end Global

end SurfaceEmbedding.RealizationCq
