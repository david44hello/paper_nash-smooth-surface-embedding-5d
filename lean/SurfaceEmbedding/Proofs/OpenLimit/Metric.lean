-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.OpenLimit.State

@[expose] public section

/-!
# The limit of the corrections

The maps converge smoothly on every disk, since only finitely many disks meet a given one. At each
point the metrics are equal to the prescribed metric from some step on, since the operators of all
disks through the point have occurred. So the limit is isometric.
-/

namespace SurfaceEmbedding.OpenLimit

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] {k : ℕ} {w : M → E k}
  {d : ℕ → CoordDisk M} {b : ℕ → M → ℝ} {lam : ℕ → E 2 → Matrix (Fin 2) (Fin 2) ℝ} {S : Ten M}
  {ρ : M → M → ℝ} {K : ℕ → Set M} {η : M → ℝ} {x : ℕ → Data M} {f : M → E 4}

lemma isOpen_carrier (D : CoordDisk M) : IsOpen D.carrier :=
  D.round.symm.isOpen_image_of_subset_source Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans D.closedBall_subset)

lemma isOpen_coord_carrier (D : CoordDisk M) : IsOpen (D.coord '' D.carrier) :=
  D.coord.isOpen_image_of_subset_source (isOpen_carrier D) (D.carrier_subset.trans D.image_subset)

/-- Only finitely many disks meet a compact set. -/
lemma exists_index (hd : LocallyFinite fun i => (d i).closedDisk) {C : Set M} (hC : IsCompact C) :
    ∃ N, ∀ j, ((d j).closedDisk ∩ C).Nonempty → j < N := by
  obtain ⟨N, hN⟩ := (hd.finite_nonempty_inter_compact hC).bddAbove
  exact ⟨N + 1, fun j hj => Nat.lt_succ_of_le (hN hj)⟩

section Distances

lemma c_le (hR : ∀ j, Change d η j (x j) (x (j + 1))) (j t : ℕ) :
    (x (j + t)).c ≤ (x j).c / 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    refine ((hR (j + t)).half).trans ?_
    rw [pow_succ, ← div_div]
    linarith

lemma dist_step_c (hR : ∀ j, Change d η j (x j) (x (j + 1))) (p : M) (j t : ℕ) :
    dist ((x (j + t)).F p) ((x (j + (t + 1))).F p) ≤ (x j).c / 4 / 2 / 2 ^ t := by
  rw [dist_comm]
  refine ((hR (j + t)).close_c p).trans ?_
  have h1 := c_le hR j t
  calc (x (j + t)).c / 8 ≤ (x j).c / 2 ^ t / 8 := by linarith
    _ = (x j).c / 4 / 2 / 2 ^ t := by ring

/-- The maps converge at each point. -/
lemma exists_limit_point (hR : ∀ j, Change d η j (x j) (x (j + 1))) :
    ∃ f : M → E 4, ∀ p, Tendsto (fun j => (x j).F p) atTop (𝓝 (f p)) := by
  choose f hf using fun p => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric_two (C := (x 0).c / 4) (f := fun j => (x j).F p) fun t => by
      simpa only [zero_add] using dist_step_c hR p 0 t)
  exact ⟨f, hf⟩

lemma dist_limit_c (hR : ∀ j, Change d η j (x j) (x (j + 1)))
    (hf : ∀ p, Tendsto (fun j => (x j).F p) atTop (𝓝 (f p))) (j : ℕ) (p : M) :
    dist ((x j).F p) (f p) ≤ (x j).c / 4 := by
  have h1 : Tendsto (fun t => (x (j + t)).F p) atTop (𝓝 (f p)) := by
    simpa only [add_comm j] using (tendsto_add_atTop_iff_nat j).2 (hf p)
  exact dist_le_of_le_geometric_two_of_tendsto₀ (f := fun t => (x (j + t)).F p)
    (C := (x j).c / 4) (fun t => dist_step_c hR p j t) h1

lemma dist_limit_eta (hR : ∀ j, Change d η j (x j) (x (j + 1)))
    (hf : ∀ p, Tendsto (fun j => (x j).F p) atTop (𝓝 (f p))) (p : M) :
    dist ((x 0).F p) (f p) ≤ η p / 2 := by
  refine dist_le_of_le_geometric_two_of_tendsto₀ (f := fun t => (x t).F p) (C := η p / 2)
    (fun t => ?_) (hf p)
  rw [dist_comm]
  refine ((hR t).close p).trans_eq ?_
  rw [pow_add, one_div, inv_pow]
  field_simp

end Distances

section Smooth

lemma mem_target_of_mem {i : ℕ} {y : E 2} (hy : y ∈ (d i).coord '' (d i).carrier) :
    y ∈ (d i).coord.target :=
  ClosedAssembly.coord_image_subset (d i) (image_mono (d i).carrier_subset hy)

lemma symm_mem_carrier {i : ℕ} {y : E 2} (hy : y ∈ (d i).coord '' (d i).carrier) :
    (d i).coord.symm y ∈ (d i).carrier := by
  obtain ⟨p, hp, rfl⟩ := hy
  rwa [(d i).coord.left_inv ((d i).image_subset ((d i).carrier_subset hp))]

/-- On each disk the increments decrease fast with all derivatives. -/
lemma fast_read (hd : LocallyFinite fun i => (d i).closedDisk)
    (hR : ∀ j, Change d η j (x j) (x (j + 1))) (i : ℕ) :
    Fast ((d i).coord '' (d i).carrier) fun j => (x j).F ∘ (d i).coord.symm := by
  obtain ⟨N, hN⟩ := exists_index hd (d i).isCompact_closedDisk
  refine fun m => ⟨max N (max i m), fun j hj y hy => ?_⟩
  have h1 : N ≤ j := (le_max_left _ _).trans hj
  have h2 : i ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hj
  have h3 : m ≤ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hj
  refine (hR j).small i h2 y (image_mono (d i).carrier_subset hy) (fun hcon => ?_) m h3
  exact absurd (hN j ⟨_, (d j).carrier_subset hcon, (d i).carrier_subset (symm_mem_carrier hy)⟩)
    (not_lt.2 h1)

variable (hB : ∀ j, Before w d b lam S ρ K j (x j))

include hB

lemma contDiffOn_read_carrier (i j : ℕ) :
    ContDiffOn ℝ ∞ ((x j).F ∘ (d i).coord.symm) ((d i).coord '' (d i).carrier) :=
  (contDiffOn_read (hB j).state.lift.1.1 (d i).coord_mem).mono fun _ hy => mem_target_of_mem hy

/-- The limit is smooth. -/
theorem smooth_limit (hd : LocallyFinite fun i => (d i).closedDisk)
    (hcov : ∀ p, ∃ i, p ∈ (d i).carrier) (hR : ∀ j, Change d η j (x j) (x (j + 1)))
    (hf : ∀ p, Tendsto (fun j => (x j).F p) atTop (𝓝 (f p))) : Smooth f := by
  intro p
  obtain ⟨i, hi⟩ := hcov p
  have hs : p ∈ (d i).coord.source := (d i).image_subset ((d i).carrier_subset hi)
  have hU := isOpen_coord_carrier (d i)
  have h1 : ContDiffAt ℝ ∞ (f ∘ (d i).coord.symm) ((d i).coord p) :=
    (contDiffOn_limit hU (contDiffOn_read_carrier hB i) (fast_read hd hR i)
      fun y _ => hf _).contDiffAt (hU.mem_nhds (mem_image_of_mem _ hi))
  have h2 : ContMDiffAt (𝓡 2) (𝓡 4) ∞ ((f ∘ (d i).coord.symm) ∘ (d i).coord) p :=
    ContMDiffAt.comp p h1.contMDiffAt (contMDiffAt_of_mem_maximalAtlas (d i).coord_mem hs)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(d i).coord.open_source.mem_nhds hs] with q hq
  exact congrArg f ((d i).coord.left_inv hq).symm

variable [IsManifold (𝓡 2) ∞ M]

/-- At each point the metric is the prescribed one from some step on. -/
lemma eventually_metric {γ h h' : Ten M} (hD : IsDecomposition γ h h' d b lam)
    (hS : IsSmoothSym S) (p : M) : ∀ᶠ j in atTop, gam (x j).F p = S p := by
  obtain ⟨N, hN⟩ := exists_index hD.position.locallyFinite (isCompact_singleton (x := p))
  filter_upwards [eventually_ge_atTop N] with j hj
  have h1 := sum_Iio_eq hD (hS.sub (hB j).smooth_G) (p := p) (N := j) fun i hi =>
    (hN i ⟨p, (d i).carrier_subset hi, rfl⟩).trans_le hj
  have h2 := congrFun (hB j).metric p
  rw [Pi.add_apply, h1] at h2
  exact h2.trans (add_sub_cancel ((x j).G p) (S p))

/-- The limit induces the prescribed metric. -/
theorem gam_limit {γ h h' : Ten M} (hD : IsDecomposition γ h h' d b lam) (hS : IsSmoothSym S)
    (hcov : ∀ p, ∃ i, p ∈ (d i).carrier) (hR : ∀ j, Change d η j (x j) (x (j + 1)))
    (hf : ∀ p, Tendsto (fun j => (x j).F p) atTop (𝓝 (f p))) : gam f = S := by
  have hd := hD.position.locallyFinite
  have hfs := smooth_limit hB hd hcov hR hf
  refine ten_ext fun p => ?_
  obtain ⟨i, hi⟩ := hcov p
  have hs : p ∈ (d i).coord.source := (d i).image_subset ((d i).carrier_subset hi)
  have hx := (d i).coord.map_source hs
  refine ⟨(d i).coord, (d i).coord_mem, hs, ?_⟩
  ext a a'
  have h1 := ((fast_read hd hR i).exists_hasFDerivAt (isOpen_coord_carrier (d i))
    (contDiffOn_read_carrier hB i) (v := f ∘ (d i).coord.symm) (fun y _ => hf _) _
    (mem_image_of_mem _ hi)).2
  have h2 : ∀ c, Tendsto (fun j => pdv c ((x j).F ∘ (d i).coord.symm) ((d i).coord p)) atTop
      (𝓝 (pdv c (f ∘ (d i).coord.symm) ((d i).coord p))) := fun c =>
    ((ContinuousLinearMap.apply ℝ (E 4) (e c)).continuous.tendsto _).comp h1
  have h3 : Tendsto (fun j => tenMat (gam (x j).F) (d i).coord ((d i).coord p) a a') atTop
      (𝓝 (tenMat (gam f) (d i).coord ((d i).coord p) a a')) := by
    rw [tenMat_gam hfs (d i).coord_mem hx]
    simp only [fun j => tenMat_gam (hB j).state.lift.1.1 (d i).coord_mem hx a a']
    exact (h2 a).inner (h2 a')
  refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_metric hB hD hS ((d i).coord.symm ((d i).coord p))] with j hj
  rw [tenMat_apply, tenMat_apply, hj]

end Smooth

end SurfaceEmbedding.OpenLimit
