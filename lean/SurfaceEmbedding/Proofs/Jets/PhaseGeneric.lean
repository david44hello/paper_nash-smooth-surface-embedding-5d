-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Jets.PhaseMarked
public import SurfaceEmbedding.Proofs.Jets.BadSet

@[expose] public section

/-!
# A second fundamental form without zeros

In each set of a locally finite cover we add a small generic quadratic function, cut off in a chart.
The change is small with its second derivatives, so all conditions that hold before persist.
-/

namespace SurfaceEmbedding.Jets

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

section Linear

/-- The parameters of the quadratic functions. -/
abbrev Par := Fin 4 → E 4

/-- A function that depends linearly on the parameters. -/
noncomputable def linFun (q : Fin 4 → E 2 → ℝ) (t : Par) (x : E 2) : E 4 := ∑ k, q k x • t k

variable {q : Fin 4 → E 2 → ℝ}

theorem contDiff_linFun (hq : ∀ k, ContDiff ℝ ∞ (q k)) (t : Par) : ContDiff ℝ ∞ (linFun q t) :=
  ContDiff.sum fun k _ => (hq k).smul contDiff_const

theorem fderiv_linFun (hq : ∀ k, ContDiff ℝ ∞ (q k)) (t : Par) (x : E 2) :
    fderiv ℝ (linFun q t) x = ∑ k, (fderiv ℝ (q k) x).smulRight (t k) := by
  have hd : ∀ k, HasFDerivAt (fun x => q k x • t k) ((fderiv ℝ (q k) x).smulRight (t k)) x :=
    fun k => ((hq k).differentiable (by simp) x).hasFDerivAt.smul_const (t k)
  exact (HasFDerivAt.fun_sum fun k _ => hd k).fderiv

theorem second_linFun (hq : ∀ k, ContDiff ℝ ∞ (q k)) (t : Par) (x v w : E 2) :
    fderiv ℝ (fderiv ℝ (linFun q t)) x v w = ∑ k, fderiv ℝ (fderiv ℝ (q k)) x v w • t k := by
  have hd : ∀ k, HasFDerivAt (fun x => fderiv ℝ (q k) x w • t k)
      ((fderiv ℝ (fun x => fderiv ℝ (q k) x w) x).smulRight (t k)) x := fun k =>
    ((differentiableAt_fderiv (hq k).contDiffAt).clm_apply
      (differentiableAt_const w)).hasFDerivAt.smul_const (t k)
  rw [second_apply (contDiff_linFun hq t).contDiffAt]
  have h1 : (fun y => fderiv ℝ (linFun q t) y w) = fun y => ∑ k, fderiv ℝ (q k) y w • t k := by
    funext y
    rw [fderiv_linFun hq]
    simp
  rw [h1, (HasFDerivAt.fun_sum fun k _ => hd k).fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, second_apply (hq _).contDiffAt]

theorem tendsto_par {X : Type*} {l : Filter X} (k : Fin 4) :
    Tendsto (fun z : Par × X => z.1 k) (𝓝 0 ×ˢ l) (𝓝 0) :=
  ((continuous_apply k).tendsto (0 : Par)).comp tendsto_fst

theorem tendsto_linFun (hq : ∀ k, ContDiff ℝ ∞ (q k)) (x₀ : E 2) :
    Tendsto (fun z : Par × E 2 => linFun q z.1 z.2) (𝓝 0 ×ˢ 𝓝 x₀) (𝓝 0) := by
  have h1 := tendsto_finsetSum Finset.univ fun k _ =>
    (((hq k).continuous.tendsto x₀).comp (tendsto_snd (f := 𝓝 (0 : Par)))).smul
      (tendsto_par (l := 𝓝 x₀) k)
  simp only [smul_zero, Finset.sum_const_zero] at h1
  exact h1

theorem tendsto_fderiv_linFun (hq : ∀ k, ContDiff ℝ ∞ (q k)) (x₀ : E 2) :
    Tendsto (fun z : Par × E 2 => fderiv ℝ (linFun q z.1) z.2) (𝓝 0 ×ˢ 𝓝 x₀) (𝓝 0) := by
  refine tendsto_clm_of_basis fun i => ?_
  have h1 := tendsto_finsetSum Finset.univ fun k _ =>
    (tendsto_apply (((((hq k).continuous_fderiv (by simp)).tendsto x₀).comp
      (tendsto_snd (f := 𝓝 (0 : Par))))) (tendsto_const_nhds (x := e i))).smul
      (tendsto_par (l := 𝓝 x₀) k)
  simp only [smul_zero, Finset.sum_const_zero] at h1
  refine h1.congr fun z => ?_
  rw [fderiv_linFun hq]
  simp

theorem tendsto_second_linFun (hq : ∀ k, ContDiff ℝ ∞ (q k)) {X : Type*} {l : Filter X} {x₀ : E 2}
    {x v w : X → E 2} {v₀ w₀ : E 2} (hx : Tendsto x l (𝓝 x₀)) (hv : Tendsto v l (𝓝 v₀))
    (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun z : Par × X => fderiv ℝ (fderiv ℝ (linFun q z.1)) (x z.2) (v z.2) (w z.2))
      (𝓝 0 ×ˢ l) (𝓝 0) := by
  have h2 : ∀ k, Continuous (fderiv ℝ (fderiv ℝ (q k))) := fun k =>
    ((hq k).fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  have h1 := tendsto_finsetSum Finset.univ fun k _ =>
    (tendsto_apply (tendsto_apply (((h2 k).tendsto x₀).comp (hx.comp
      (tendsto_snd (f := 𝓝 (0 : Par))))) (hv.comp tendsto_snd)) (hw.comp tendsto_snd)).smul
      (tendsto_par (l := l) k)
  simp only [smul_zero, Finset.sum_const_zero] at h1
  refine h1.congr fun z => ?_
  rw [second_linFun hq]
  rfl

end Linear

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {κ ι : Type*} [LinearOrder ι] {N : Net M κ} {F n F' : M → E 4} {d : ι → CoordDisk M} {P O C : Set M}
  {β : FineBound M} {ψ : OpenPartialHomeomorph M (E 2)} {K : Set (E 2)} {q : Fin 4 → E 2 → ℝ}

omit [IsManifold (𝓡 2) ∞ M] in
/-- The changes that depend linearly on small parameters are a family of small changes. -/
theorem fam_linFun [T2Space M] (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hK : IsCompact K)
    (hKs : K ⊆ ψ.target) (hF : Smooth F') (hq : ∀ k, ContDiff ℝ ∞ (q k)) (h0 : ∀ k, ∀ x ∉ K, q k x = 0) :
    Fam (𝓝 (0 : Par)) F' ψ K fun t => addChart F' ψ (linFun q t) := by
  refine fam_addChart hψ hK hKs hF (fun t x _ => (contDiff_linFun hq t).contDiffAt)
    (fun t x hx => ?_) (fun x₀ _ => tendsto_linFun hq x₀) (fun x₀ _ => tendsto_fderiv_linFun hq x₀)
    (fun x₀ _ v w => ?_) fun x₀ hx u v w => ?_
  · simp [linFun, h0 _ x hx]
  · exact (tendsto_second_linFun hq tendsto_id (tendsto_const_nhds (x := v))
      (tendsto_const_nhds (x := w))).norm.isBoundedUnder_le
  · have hc := (contDiffAt_fderiv ((contDiffOn_read hF hψ).contDiffAt
      (ψ.open_target.mem_nhds (hKs hx)))).continuousAt.tendsto.comp (tendsto_snd (f := 𝓝 (0 : Par)))
    have h1 := (tendsto_apply hc (tendsto_const_nhds (x := u))).inner (𝕜 := ℝ)
      (tendsto_second_linFun hq tendsto_id (tendsto_const_nhds (x := v)) (tendsto_const_nhds (x := w)))
    rwa [inner_zero_right] at h1

omit [IsManifold (𝓡 2) ∞ M] in
/-- The second fundamental form converges with the parameters. -/
theorem tendsto_sform_linFun [T2Space M] (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hK : IsCompact K) (hKs : K ⊆ ψ.target) (hF : Imm F') (hq : ∀ k, ContDiff ℝ ∞ (q k))
    (h0 : ∀ k, ∀ x ∉ K, q k x = 0) {p : M} (hp : p ∈ ψ.source) {v w : M → E 2}
    (hv : ContinuousAt v p) (hw : ContinuousAt w p) :
    Tendsto (fun z : Par × M => sform (addChart F' ψ (linFun q z.1) ∘ ψ.symm) (ψ z.2) (v z.2) (w z.2))
      (𝓝 0 ×ˢ 𝓝 p) (𝓝 (sform (F' ∘ ψ.symm) (ψ p) (v p) (w p))) := by
  have hx : ψ p ∈ ψ.target := ψ.map_source hp
  have hG := (contDiffOn_read hF.1 hψ).contDiffAt (ψ.open_target.mem_nhds hx)
  have hψc := (ψ.continuousAt hp).tendsto
  have hmap : Tendsto (fun z : Par × M => (z.1, ψ z.2)) (𝓝 0 ×ˢ 𝓝 p) (𝓝 0 ×ˢ 𝓝 (ψ p)) :=
    tendsto_fst.prodMk (hψc.comp tendsto_snd)
  have h1 := ((fam_linFun hψ hK hKs hF.1 hq h0).tendsto_one _ hx).comp hmap
  have h2 := (tendsto_apply (tendsto_apply ((tendsto_second hG).comp hmap)
    (hv.tendsto.comp tendsto_snd)) (hw.tendsto.comp tendsto_snd)).add
    (tendsto_second_linFun hq hψc hv.tendsto hw.tendsto)
  rw [add_zero] at h2
  refine (tendsto_nproj (injective_read hF hψ hp) h1 h2).congr' ?_
  filter_upwards [tendsto_snd.eventually (ψ.open_source.mem_nhds hp)] with z hz
  rw [sform, (addChart_derivs (H := linFun q z.1) hψ hF.1
    (fun x _ => (contDiff_linFun hq z.1).contDiffAt) (ψ.map_source hz)).2]
  rfl

/-- The conditions along the circles persist for small parameters. -/
theorem eventually_good [T2Space M] (h : Ctx N F n d P O) (h' : Ok N β C F F')
    (hg : ∀ p, Good d n F' p) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hK : IsCompact K)
    (hKs : K ⊆ ψ.target) (hq : ∀ k, ContDiff ℝ ∞ (q k)) (h0 : ∀ k, ∀ x ∉ K, q k x = 0)
    (hok : ∀ᶠ t in 𝓝 (0 : Par), Ok N β C F (addChart F' ψ (linFun q t))) :
    ∀ᶠ t in 𝓝 (0 : Par), ∀ p, Good d n (addChart F' ψ (linFun q t)) p := by
  have hF' := h.imm' h'
  have hfam := fam_linFun hψ hK hKs hF'.1 hq h0
  have hI := hfam.isCompact_image
  have hIs := hfam.image_subset
  set J : Set ι := {i | ((d i).circle ∩ ψ.symm '' K).Nonempty} with hJ
  have hJf : J.Finite := (locallyFinite_circle h.position).finite_nonempty_inter_compact hI
  have hY : ∀ i, ∀ p ∈ (d i).circle, p ∈ ψ.source → ContinuousAt (fun q => dch ψ q ((d i).Y q)) p :=
    fun i p hp hps => continuousAt_dch_Y hψ
      (closedDisk_subset_coord _ (circle_subset_closedDisk _ hp)) hps
  have e1 : ∀ᶠ t in 𝓝 (0 : Par), ∀ i ∈ J, ∀ p ∈ (d i).circle ∩ ψ.symm '' K,
      0 < pur d n (addChart F' ψ (linFun q t)) i p := by
    refine (eventually_all_finite hJf).2 fun i _ =>
      eventually_forall_compact ((isCompact_circle (d i)).inter hI) fun p hp => ?_
    have hps := hIs hp.2
    have h1 := (tendsto_sform_linFun hψ hK hKs hF' hq h0 hps (hY i p hp.1 hps)
      (hY i p hp.1 hps)).inner (𝕜 := ℝ)
      ((h.continuousAt_n (h.circle_notMem hp.1)).tendsto.comp (tendsto_snd (f := 𝓝 (0 : Par))))
    have h2 := (hg p).1 i hp.1
    rw [pur_eq hF' hψ hps] at h2
    filter_upwards [h1.eventually_const_lt h2, tendsto_fst.eventually hok,
      tendsto_snd.eventually (ψ.open_source.mem_nhds hps)] with z hz hz1 hz2
    rw [pur_eq (h.imm' hz1) hψ hz2]
    exact hz
  have e2 : ∀ᶠ t in 𝓝 (0 : Par), ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ∀ p ∈ (d i).circle ∩ ((d j).circle ∩ ψ.symm '' K),
        0 < crossTest (addChart F' ψ (linFun q t)) p ((d i).Y p) ((d j).Y p) := by
    refine (eventually_all_finite hJf).2 fun i _ => (eventually_all_finite hJf).2 fun j _ => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun t h1 => absurd hij h1
    suffices h1 : ∀ᶠ t in 𝓝 (0 : Par), ∀ p ∈ (d i).circle ∩ ((d j).circle ∩ ψ.symm '' K),
        0 < crossTest (addChart F' ψ (linFun q t)) p ((d i).Y p) ((d j).Y p) from
      h1.mono fun t ht _ => ht
    refine eventually_forall_compact ((isCompact_circle (d i)).inter
      ((isCompact_circle (d j)).inter hI)) fun p hp => ?_
    have hps := hIs hp.2.2
    have y1 := hY i p hp.1 hps
    have y2 := hY j p hp.2.1 hps
    have hne : secondForm F' p ((d i).Y p) ((d i).Y p) ≠ 0 := fun h2 => by
      have h3 := (hg p).1 i hp.1
      rw [pur, h2, inner_zero_left] at h3
      exact lt_irrefl _ h3
    have h2 := (hg p).2 i j hij hp.1 hp.2.1
    rw [crossTest_eq, secondForm_eq hF' hψ hps, secondForm_eq hF' hψ hps, secondForm_eq hF' hψ hps]
      at h2
    rw [secondForm_eq hF' hψ hps] at hne
    have h3 := tendsto_cross3 hne (tendsto_sform_linFun hψ hK hKs hF' hq h0 hps y1 y1)
      (tendsto_sform_linFun hψ hK hKs hF' hq h0 hps y2 y2)
      (tendsto_sform_linFun hψ hK hKs hF' hq h0 hps y1 y2)
    filter_upwards [h3.eventually_const_lt h2, tendsto_fst.eventually hok,
      tendsto_snd.eventually (ψ.open_source.mem_nhds hps)] with z hz hz1 hz2
    have hi := h.imm' hz1
    rw [crossTest_eq, secondForm_eq hi hψ hz2, secondForm_eq hi hψ hz2, secondForm_eq hi hψ hz2]
    exact hz
  filter_upwards [e1, e2] with t h1 h2 p
  by_cases hp : p ∈ ψ.symm '' K
  · exact ⟨fun i hi => h1 i ⟨p, hi, hp⟩ p ⟨hi, hp⟩, fun i j hij hi hj =>
      h2 i ⟨p, hi, hp⟩ j ⟨p, hj, hp⟩ hij p ⟨hi, hj, hp⟩⟩
  · exact (hg p).congr (hfam.eventuallyEq hp t)

/-- A nonzero second fundamental form on a closed set stays nonzero for small parameters. -/
theorem eventually_nonzero [T2Space M] (h : Ctx N F n d P O) (h' : Ok N β C F F') {D : Set M}
    (hD : IsClosed D) (hn : NonzeroOn F' D) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hK : IsCompact K) (hKs : K ⊆ ψ.target) (hq : ∀ k, ContDiff ℝ ∞ (q k))
    (h0 : ∀ k, ∀ x ∉ K, q k x = 0)
    (hok : ∀ᶠ t in 𝓝 (0 : Par), Ok N β C F (addChart F' ψ (linFun q t))) :
    ∀ᶠ t in 𝓝 (0 : Par), NonzeroOn (addChart F' ψ (linFun q t)) D := by
  have hF' := h.imm' h'
  have hfam := fam_linFun hψ hK hKs hF'.1 hq h0
  have h1 : ∀ᶠ t in 𝓝 (0 : Par), ∀ p ∈ D ∩ ψ.symm '' K,
      ∃ v w, secondForm (addChart F' ψ (linFun q t)) p v w ≠ 0 := by
    refine eventually_forall_compact (hfam.isCompact_image.inter_left hD) fun p hp => ?_
    have hps := hfam.image_subset hp.2
    obtain ⟨v, w, hvw⟩ := (exists_secondForm_ne_zero hF' hψ hps).1 (hn p hp.1)
    have h2 := tendsto_sform_linFun hψ hK hKs hF' hq h0 hps (continuousAt_const (y := v))
      (continuousAt_const (y := w))
    filter_upwards [h2.eventually_ne hvw, tendsto_fst.eventually hok,
      tendsto_snd.eventually (ψ.open_source.mem_nhds hps)] with z hz hz1 hz2
    exact (exists_secondForm_ne_zero (h.imm' hz1) hψ hz2).2 ⟨v, w, hz⟩
  filter_upwards [h1] with t ht p hp
  by_cases hpK : p ∈ ψ.symm '' K
  · exact ht p ⟨hp, hpK⟩
  · obtain ⟨v, w, hvw⟩ := hn p hp
    exact ⟨v, w, by rwa [secondForm_congr (hfam.eventuallyEq hpK t)]⟩

/-- The step for one compact set in a chart. -/
theorem generic_step [T2Space M] (h : Ctx N F n d P O) (h' : Ok N β C F F')
    (hg : ∀ p, Good d n F' p) {D : Set M} (hD : IsClosed D) (hn : NonzeroOn F' D)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {S U : Set M} (hS : IsCompact S) (hU : IsOpen U)
    (hSU : S ⊆ U) (hUψ : U ⊆ ψ.source) (hUC : Disjoint U C) :
    ∃ F'', Ok N β C F F'' ∧ (∀ p, Good d n F'' p) ∧ NonzeroOn F'' D ∧ NonzeroOn F'' S ∧
      ∀ p ∉ U, F'' p = F' p := by
  have hF' := h.imm' h'
  obtain ⟨ζ, K, z1, z2, z3, z4, z5, z6, z7⟩ := exists_chart_cutoff hS (hSU.trans hUψ) hU hSU
  set q : Fin 4 → E 2 → ℝ := fun k x => ζ x * coef k x with hqd
  have hq : ∀ k, ContDiff ℝ ∞ (q k) := fun k => z1.mul (contDiff_coef k)
  have h0 : ∀ k, ∀ x ∉ K, q k x = 0 := fun k x hx => by simp only [hqd, z5 x hx, zero_mul]
  have hfam := fam_linFun hψ z2 z3 hF'.1 hq h0
  have hoff : ∀ p ∉ U, p ∉ ψ.symm '' K := by
    rintro _ hp ⟨x, hx, rfl⟩
    exact hp (z4 x hx)
  have hok := h'.eventually h.imm.1 hfam (disjoint_left.2 fun p hp hpC =>
    hoff p (disjoint_right.1 hUC hpC) hp)
  have hev := (hok.and (eventually_good h h' hg hψ z2 z3 hq h0 hok)).and
    (eventually_nonzero h h' hD hn hψ z2 z3 hq h0 hok)
  obtain ⟨t, t4, ⟨t1, t2⟩, t3⟩ := (dense_compl_bad ψ.open_target
    (contDiffOn_read hF'.1 hψ)).inter_nhds_nonempty hev
  refine ⟨_, t1, t2, t3, fun p hp => ?_, fun p hp => hfam.off t p (hoff p hp)⟩
  have hps := hUψ (hSU hp)
  have hx := ψ.map_source hps
  refine (exists_secondForm_ne_zero (h.imm' t1) hψ hps).2 ?_
  by_contra hne
  push Not at hne
  refine t4 (mem_bad hx ((contDiffOn_read hF'.1 hψ).contDiffAt (ψ.open_target.mem_nhds hx)) ?_
    (injective_read (h.imm' t1) hψ hps) (hne _ _) (hne _ _))
  filter_upwards [z7 p hp, ψ.open_target.mem_nhds hx] with y hy hy'
  rw [addChart_read hy', linFun]
  simp only [hqd, hy, Pi.one_apply, one_mul]

/-- After locally finitely many generic changes the second fundamental form has no zeros. -/
theorem exists_nonzero [T2Space M] [SecondCountableTopology M] (h : Ctx N F n d P O)
    (h' : Ok N β C F F') (hg : ∀ p, Good d n F' p) {D : Set M} (hD : IsClosed D)
    (hn : NonzeroOn F' D) (hC : IsClosed C) (hCD : C ⊆ interior D) :
    ∃ F₃, Ok N β C F F₃ ∧ (∀ p, Good d n F₃ p) ∧ NonzeroOn F₃ univ := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 2)
  classical
  obtain ⟨α, _, c, U, K, u1, u2, k1, k2, k3, k4⟩ := exists_cover
    (fun p : M => (chartAt (E 2) p).source ∩ if p ∈ C then interior D else Cᶜ) (by
      intro p
      refine inter_mem ((chartAt (E 2) p).open_source.mem_nhds (mem_chart_source _ p)) ?_
      split_ifs with hp
      · exact isOpen_interior.mem_nhds (hCD hp)
      · exact hC.isOpen_compl.mem_nhds hp)
  have hKf : LocallyFinite K := u2.subset k2
  obtain ⟨F₃, hF₃⟩ := exists_limit u2
    (fun F' => Ok N β C F F' ∧ (∀ p, Good d n F' p) ∧ NonzeroOn F' D)
    (fun a F' => NonzeroOn F' (K a)) ⟨h', hg, hn⟩ (by
      rintro a F' ⟨h1, h2, h3⟩
      by_cases ha : c a ∈ C
      · refine ⟨F', ⟨h1, h2, h3⟩, fun p hp => h3 p ?_, fun _ _ => rfl, fun _ h4 => h4⟩
        have h4 := (k3 a (k2 a hp)).2
        rw [ite_eq_left ha] at h4
        exact interior_subset h4
      · set T : Set M := ⋃ b : {b // NonzeroOn F' (K b)}, K b with hT
        have hTc : IsClosed T := (hKf.comp_injective Subtype.val_injective).isClosed_iUnion
          fun b => (k1 b).isClosed
        have hTn : NonzeroOn F' (D ∪ T) := by
          rintro p (hp | hp)
          · exact h3 p hp
          · obtain ⟨b, hb⟩ := mem_iUnion.1 hp
            exact b.2 p hb
        obtain ⟨F'', g1, g2, g3, g4, g5⟩ := generic_step (ψ := chartAt (E 2) (c a)) h h1 h2
          (hD.union hTc) hTn (IsManifold.chart_mem_maximalAtlas _) (k1 a) (u1 a) (k2 a)
          (fun p hp => (k3 a hp).1) (disjoint_left.2 fun p hp hpC => by
            have h4 := (k3 a hp).2
            rw [ite_eq_right ha] at h4
            exact h4 hpC)
        exact ⟨F'', ⟨g1, g2, fun p hp => g3 p (Or.inl hp)⟩, g4, g5, fun b hb p hp =>
          g3 p (Or.inr (mem_iUnion.2 ⟨⟨b, hb⟩, hp⟩))⟩)
  refine ⟨F₃, Ok.of_local fun p => ?_, fun p => ?_, fun p _ => ?_⟩
  · obtain ⟨F'', h1, -, h2⟩ := hF₃ p ∅
    exact ⟨F'', h1.1, h2⟩
  · obtain ⟨F'', h1, -, h2⟩ := hF₃ p ∅
    exact (h1.2.1 p).congr h2
  · obtain ⟨a, ha⟩ := mem_iUnion.1 (k4.ge (mem_univ p))
    obtain ⟨F'', -, h1, h2⟩ := hF₃ p {a}
    obtain ⟨v, w, hvw⟩ := h1 a (Finset.mem_singleton_self a) p ha
    exact ⟨v, w, by rwa [secondForm_congr h2]⟩

end SurfaceEmbedding.Jets
