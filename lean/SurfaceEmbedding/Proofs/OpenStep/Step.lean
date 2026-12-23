-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.OpenStep.State
public import SurfaceEmbedding.Proofs.OpenStep.Lift
public import SurfaceEmbedding.Proofs.OpenStep.Auxiliary
public import SurfaceEmbedding.Proofs.PreparedList

@[expose] public section

/-!
# The step for the first disk of a sequence

The correction is made on the closed auxiliary surface with Lemma 2.2 and cut off in a compact collar.
-/

namespace SurfaceEmbedding.OpenStep

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

section Fine

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- On a compact set the induced metrics become close in the fine topology. -/
theorem eventually_fine [T2Space M] {G : ℝ → M → E 4} {F : M → E 4}
    (hG : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G z)) (hF : Smooth F) {T : Set M} (h : TendstoCq 2 G F T)
    {V : Set M} (hV : IsCompact V) (hT : ∀ p ∈ V, T ∈ 𝓝 p) (β : FineBound M) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ k, ∀ x ∈ β.K k, (β.chart k).symm x ∈ V → ∀ i l,
      |tenMat (gam (G z)) (β.chart k) x i l - tenMat (gam F) (β.chart k) x i l| < β.bound k ∧
        ‖fderiv ℝ (fun y => tenMat (gam (G z)) (β.chart k) y i l) x -
          fderiv ℝ (fun y => tenMat (gam F) (β.chart k) y i l) x‖ < β.bound k := by
  have hfin := β.locallyFinite.finite_nonempty_inter_compact hV
  have h1 : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ k ∈ {k | ((β.chart k).symm '' β.K k ∩ V).Nonempty}, ∀ x ∈ β.K k,
      (β.chart k).symm x ∈ V → ∀ i l,
      |tenMat (gam (G z)) (β.chart k) x i l - tenMat (gam F) (β.chart k) x i l| < β.bound k ∧
        ‖fderiv ℝ (fun y => tenMat (gam (G z)) (β.chart k) y i l) x -
          fderiv ℝ (fun y => tenMat (gam F) (β.chart k) y i l) x‖ < β.bound k := by
    refine (eventually_all_finite hfin).2 fun k _ => ?_
    refine eventually_forall_compact (β.isCompact_K k) fun x hx => ?_
    have hxt := β.K_subset k hx
    by_cases hxV : (β.chart k).symm x ∈ V
    · filter_upwards [eventually_metric_close hG hF h (β.chart_mem k) hxt (hT _ hxV) (β.bound_pos k)]
        with w hw _ using hw
    · have h2 := ((β.chart k).continuousAt_symm hxt).eventually (hV.isClosed.isOpen_compl.mem_nhds hxV)
      filter_upwards [tendsto_snd.eventually h2] with w hw hw' using absurd hw' hw
  filter_upwards [h1] with z hz k x hx hxV
  exact hz k ⟨_, mem_image_of_mem _ hx, hxV⟩ x hx hxV

theorem tenMat_eventuallyEq {T T' : Ten M} {ψ : OpenPartialHomeomorph M (E 2)} {x : E 2}
    (h : ∀ᶠ y in 𝓝 x, T (ψ.symm y) = T' (ψ.symm y)) (i l : Fin 2) :
    (fun y => tenMat T ψ y i l) =ᶠ[𝓝 x] fun y => tenMat T' ψ y i l := by
  filter_upwards [h] with y hy
  rw [tenMat_apply, tenMat_apply, hy]

theorem add_sq_of_zero (T : Ten M) (d : CoordDisk M) {c : M → ℝ} {p : M} (h : c p = 0) :
    (T + d.sq c) p = T p := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  change T p v w + c p * (d.dxL p v * d.dxL p w) = T p v w
  rw [h, zero_mul, add_zero]

/-- Closeness in the collar and equality elsewhere give fine closeness of the metrics. -/
theorem tenClose_of_collar [T2Space M] {F F' : M → E 4} {V : Set M} (hV : IsCompact V)
    (β : FineBound M) (d : CoordDisk M) {c : M → ℝ} (hc : ∀ p ∈ V, ∀ᶠ q in 𝓝 p, c q = 0)
    (h : ∀ k, ∀ x ∈ β.K k, (β.chart k).symm x ∈ V → ∀ i l,
      |tenMat (gam F') (β.chart k) x i l - tenMat (gam F) (β.chart k) x i l| < β.bound k ∧
        ‖fderiv ℝ (fun y => tenMat (gam F') (β.chart k) y i l) x -
          fderiv ℝ (fun y => tenMat (gam F) (β.chart k) y i l) x‖ < β.bound k)
    (hoff : ∀ p ∉ V, gam F' p = (gam F + d.sq c) p) : β.TenClose (gam F + d.sq c) (gam F') := by
  intro k x hx i l
  have hxt := β.K_subset k hx
  by_cases hxV : (β.chart k).symm x ∈ V
  · have h1 : (fun y => tenMat (gam F + d.sq c) (β.chart k) y i l) =ᶠ[𝓝 x]
        fun y => tenMat (gam F) (β.chart k) y i l := by
      refine tenMat_eventuallyEq ?_ i l
      filter_upwards [((β.chart k).continuousAt_symm hxt).eventually (hc _ hxV)] with y hy
      exact add_sq_of_zero _ _ hy
    rw [h1.fderiv_eq, h1.eq_of_nhds]
    exact h k x hx hxV i l
  · have h1 : (fun y => tenMat (gam F') (β.chart k) y i l) =ᶠ[𝓝 x]
        fun y => tenMat (gam F + d.sq c) (β.chart k) y i l := by
      refine tenMat_eventuallyEq ?_ i l
      filter_upwards [((β.chart k).continuousAt_symm hxt).eventually
        (hV.isClosed.isOpen_compl.mem_nhds hxV)] with y hy using hoff _ hy
    rw [h1.fderiv_eq, h1.eq_of_nhds, sub_self, sub_self, abs_zero, norm_zero]
    exact ⟨β.bound_pos k, β.bound_pos k⟩

end Fine

section Lists

/-- The first index followed by the successors of an increasing list. -/
def consIndex {N : ℕ} (σ : Fin N → ℕ) : Fin (N + 1) → ℕ := Fin.cases 0 fun m => σ m + 1

theorem strictMono_consIndex {N : ℕ} {σ : Fin N → ℕ} (hσ : StrictMono σ) :
    StrictMono (consIndex σ) := by
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact absurd hab (lt_irrefl _)
    | succ b => exact Nat.succ_pos _
  | succ a =>
    induction b using Fin.cases with
    | zero => exact absurd hab (Fin.not_lt_zero _)
    | succ b => exact Nat.succ_lt_succ (hσ (Fin.succ_lt_succ_iff.1 hab))

/-- A finite set of indices as an increasing list. -/
theorem exists_list {J : Set ℕ} (hJ : J.Finite) :
    ∃ (N : ℕ) (σ : Fin N → ℕ), StrictMono σ ∧ ∀ i ∈ J, ∃ m, σ m = i := by
  refine ⟨hJ.toFinset.card, hJ.toFinset.orderEmbOfFin rfl, (hJ.toFinset.orderEmbOfFin rfl).strictMono,
    fun i hi => ?_⟩
  have h1 : i ∈ Set.range (hJ.toFinset.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    simpa using hi
  exact h1

end Lists

variable {M S : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  [TopologicalSpace S] [ChartedSpace (E 2) S] [IsManifold (𝓡 2) ∞ S] {j : OpenPartialHomeomorph M S}
  {F n : M → E 4} {Φ ν : S → E 4} {χ : M → ℝ} {K₁ K₂ U₀ : Set M} {d : ℕ → CoordDisk M}

namespace Setup

variable (H : Setup j F n Φ ν χ K₁ K₂ U₀ d)

include H

omit [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) ∞ S] in
theorem eventuallyEq_source {p : M} (hp : p ∈ j.source) : F =ᶠ[𝓝 p] Φ ∘ j := by
  filter_upwards [j.open_source.mem_nhds hp] with q hq using (H.agree q hq).1.symm

omit [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) ∞ S] in
theorem carrier_compl_mem_nhds [T2Space M] {p : M} (hp : p ∉ interior K₁) : (d 0).carrierᶜ ∈ 𝓝 p := by
  have h1 : p ∉ (d 0).closedDisk := fun h => hp (H.closure_subset (subset_closure (H.disk_subset h)))
  exact mem_of_superset ((d 0).isCompact_closedDisk.isClosed.isOpen_compl.mem_nhds h1)
    (compl_subset_compl.2 (d 0).carrier_subset)

/-- The hypotheses of Lemma 2.2 on the auxiliary surface. -/
theorem primitiveData [T2Space S] (hν : IsUnitNormalOn Φ ν univ) (hΦ : NonzeroOn Φ univ)
    (hpos : Position d) {N : ℕ} {σ : Fin N → ℕ} (hσ : StrictMono σ)
    (hd : ∀ m, (d (consIndex σ m)).closedDisk ⊆ j.source) {a : M → ℝ}
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) (hapos : ∀ p ∈ (d 0).carrier, 0 < a p)
    (hzero : ∀ p ∉ (d 0).carrier, a p = 0)
    (hhess : ∀ p ∈ (d 0).closedDisk, 0 < (d 0).hess (gam F) p) :
    PrimitiveData Φ ν (fun m => push H.patch (d (consIndex σ m)) (hd m)) ∅ (extend j a) where
  imm := H.imm'
  nonzero := hΦ
  finite := finite_empty
  disjoint _ := empty_disjoint _
  normal := by rwa [compl_empty]
  position := push_position (PreparedList.position_comp hpos (strictMono_consIndex hσ)) H.patch hd
  boundary := by
    refine boundary_univ ((push_boundary H.patch hd H.imm H.imm' subset_rfl fun p hp =>
      ⟨H.eventuallyEq_source hp, (H.agree p hp).2⟩).2 (boundary_mono
        (boundary_comp H.boundary (strictMono_consIndex hσ).injective) (subset_univ _))) fun m => ?_
    rw [push_circle]
    exact image_mono ((circle_subset _).trans (hd m))
  hess_pos := by
    intro s hs
    rw [push_closedDisk] at hs
    obtain ⟨p, hp, rfl⟩ := hs
    rw [push_hess H.patch (hd 0) H.imm.1 H.imm'.1 (fun q hq => (H.agree q hq).1) hp]
    exact hhess p hp
  smooth := contMDiff_extend H.patch (d 0).isCompact_closedDisk (hd 0) ha fun p hp =>
    hzero p fun h => hp ((d 0).carrier_subset h)
  pos := by
    intro s hs
    rw [push_carrier] at hs
    obtain ⟨p, hp, rfl⟩ := hs
    rw [extend_apply a (hd 0 ((d 0).carrier_subset hp))]
    exact hapos p hp
  zero := by
    intro s hs
    rw [push_carrier] at hs
    exact extend_eq_zero hzero hs

omit [IsManifold (𝓡 2) ∞ M] in
/-- The cut-off maps converge to the old map off the disk. -/
theorem tendstoCq [T2Space M] (hd : (d 0).closedDisk ⊆ j.source) {q : ℕ} {f : ℝ → S → E 4}
    (hf : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (f z))
    (hc : TendstoCq q f Φ (push H.patch (d 0) hd).carrierᶜ) :
    TendstoCq q (fun z => blend χ j F (f z)) F (d 0).carrierᶜ := by
  rw [push_carrier] at hc
  exact tendstoCq_blend H.patch H.smooth H.isCompact H.subset_source H.zero H.imm'.1
    (fun p hp => (H.agree p hp).1) hf ((d 0).carrier_subset.trans hd) hc

omit [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) ∞ S] in
theorem eventually_dist {f : ℝ → S → E 4} (hf : TendstoUniformly f Φ (𝓝[>] 0)) :
    ∀ ε > 0, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p, dist (blend χ j F (f z) p) (F p) < ε := fun ε hε => by
  filter_upwards [Metric.tendstoUniformly_iff.1 hf ε hε] with z hz p
  exact dist_blend_lt H.zero H.subset_source H.mem_Icc (fun p hp => (H.agree p hp).1) hε hz p

/-- The new lifts are embeddings for small `z`. -/
theorem eventually_lift [T2Space M] [LocallyCompactSpace M] [T2Space S] [CompactSpace S] {k : ℕ}
    {w : M → E k} (hw : Smooth w) (hlift : LiftEmb w F) {f : ℝ → S → E 4}
    (hf : ∀ᶠ z in 𝓝[>] (0 : ℝ), Imm (f z)) (hunif : TendstoUniformly f Φ (𝓝[>] 0))
    (hc : TendstoCq 2 (fun z => blend χ j F (f z)) F (d 0).carrierᶜ)
    (hint : ∀ (k : ℕ) (u : S → E k), Smooth u → LiftEmb u Φ →
      ∀ᶠ z in 𝓝[>] 0, ∀ s ∈ Icc (0 : ℝ) 1, LiftEmb u (fun p => Φ p + s • (f z p - Φ p))) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), LiftEmb w (blend χ j F (f z)) := by
  have hGs : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (blend χ j F (f z)) :=
    hf.mono fun z hz => H.smooth_blend hz.1
  obtain ⟨m, v, hv, hvΦ, hdet⟩ := exists_detect H.patch H.imm' (fun p hp => (H.agree p hp).1) hw hlift
    H.smooth H.isCompact H.subset_source H.zero
  refine eventually_liftEmb (K₁ := K₁) hw hlift hGs H.isCompact
    (fun z p hp => blend_of_zero (H.zero p hp)) (H.eventually_dist hunif) ?_ fun p₀ hp₀ =>
      local_injective_of_tendstoCq H.imm hGs hc (H.carrier_compl_mem_nhds hp₀)
  filter_upwards [hf, hint m v hv hvΦ] with z hz h1
  have h2 : LiftEmb v (f z) := by
    have h3 := h1 1 ⟨zero_le_one, le_rfl⟩
    simpa using h3
  have hsrc : K₁ ⊆ j.source := H.subset.trans H.subset_source
  refine ⟨fun p hp q hq hpq => ?_, fun p hp => ?_⟩
  · have h4 : blend χ j F (f z) p = blend χ j F (f z) q := congrArg Prod.fst hpq
    have h5 : w p = w q := congrArg Prod.snd hpq
    rw [blend_of_one (H.one p hp), blend_of_one (H.one q hq)] at h4
    exact j.injOn (hsrc hp) (hsrc hq) (h2.2.injective (Prod.ext h4
      (hdet p (hsrc hp) q (hsrc hq) (H.one p hp) (H.one q hq) h5)))
  · have hps := H.interior_subset_source hp
    have h4 := H.patch.dmap_tang hps (hz.1.mdifferentiableAt _) (H.blend_inner (g := f z) hp)
    intro v v' hvv
    have h5 : dmap (f z) (j p) (tang j p v) = dmap (f z) (j p) (tang j p v') :=
      (h4 v).trans (hvv.trans (h4 v').symm)
    exact (H.patch.tang_bijective hps).1 (hz.2 _ h5)

end Setup

end SurfaceEmbedding.OpenStep
