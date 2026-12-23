-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LoopConstruction.Boundary
public import SurfaceEmbedding.Proofs.LoopConstruction.Turns
public import SurfaceEmbedding.Proofs.LoopConstruction.Estimate

@[expose] public section

/-!
# The collar inequality

For the angle zero the loop is constant on the boundary circle, so there the collar function is the
crossing test. By compactness of the phases it stays positive in a neighbourhood of the circle.
-/

namespace SurfaceEmbedding.LoopConstruction

open Set Topology Filter Manifold
open scoped ContDiff Manifold Real

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
  {N : ℕ} {F n : M → E 4} {d : Fin (N + 1) → CoordDisk M} {P : Set M} {a : M → ℝ}
  {𝒱 : Par → ℝ → ℂ}

/-- The domain of the normal field in the coordinates of the first disk. -/
def baseSet (d : CoordDisk M) (P : Set M) : Set (E 2) := d.coord.target ∩ d.coord.symm ⁻¹' Pᶜ

/-- The collar function depends continuously on all its data. -/
theorem continuousAt_collarTest {X : Type*} [TopologicalSpace X] {G : E 2 → E 4} {α : E 2 → ℝ}
    {k : X → ℝ} {x v : X → E 2} {w : X → E 4} {y : X} (hx : ContinuousAt x y)
    (hS : ContinuousAt (sqS G α) (x y)) (hS0 : 0 < sqS G α (x y)) (hm : ContinuousAt (mixd G α) (x y))
    (hC : ContinuousAt (pdv 1 (pdv 1 (pdv 1 G))) (x y)) (hk : ContinuousAt k y) (hv : ContinuousAt v y)
    (hw : ContinuousAt w y) : ContinuousAt (fun z => collarTest G α (k z) (x z) (v z) (w z)) y := by
  have k1 : ContinuousAt (fun z => √(sqS G α (x z))) y := (hS.comp hx).sqrt
  have k2 : ContinuousAt (fun z => mixd G α (x z)) y := hm.comp hx
  have k3 : ContinuousAt (fun z => pdv 1 (pdv 1 (pdv 1 G)) (x z)) y := ContinuousAt.comp hC hx
  have k4 : ∀ j : Fin 2, ContinuousAt (fun z => v z j) y := fun j =>
    ContinuousAt.comp (g := fun u : E 2 => u j) (by fun_prop) hv
  exact (((((k1.inv₀ (Real.sqrt_pos.2 hS0).ne').mul (k2.sub (hw.inner k3))).mul (k4 0)).add
    (k1.mul (k4 1))).pow 2).add (hk.mul ((k4 0).pow 2))

section Facts

variable (H : PrimitiveData F n d P a)
include H

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
theorem closedDisk_subset_compl : (d 0).closedDisk ⊆ Pᶜ := fun _ hp hpP =>
  disjoint_left.1 (H.disjoint 0) hpP hp

omit [IsManifold (𝓡 2) ∞ M] in
theorem isOpen_baseSet : IsOpen (baseSet (d 0) P) :=
  (d 0).coord.isOpen_inter_preimage_symm H.finite.isClosed.isOpen_compl

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
theorem contDiffOn_nrm : ContDiffOn ℝ ∞ (nrm (d 0) n) (baseSet (d 0) P) :=
  contMDiffOn_iff_contDiffOn.1 (H.normal.1.1.comp
    ((contMDiffOn_symm_of_mem_maximalAtlas (d 0).coord_mem).mono inter_subset_left) fun _ hy => hy.2)

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
theorem contDiffOn_amp : ContDiffOn ℝ ∞ (amp (d 0) a) (d 0).coord.target :=
  contDiffOn_read_real H.smooth (d 0).coord_mem

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
theorem contDiffAt_amp {p : M} (hp : p ∈ (d 0).closedDisk) :
    ContDiffAt ℝ ∞ (amp (d 0) a) ((d 0).coord p) :=
  (contDiffOn_amp H).contDiffAt ((d 0).coord.open_target.mem_nhds
    ((d 0).coord.map_source ((d 0).image_subset hp)))

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
theorem amp_ne_zero {p : M} (hp : p ∈ (d 0).carrier) : amp (d 0) a ((d 0).coord p) ≠ 0 := by
  rw [amp, (d 0).coord.left_inv ((d 0).image_subset (Oblique.carrier_subset _ hp))]
  exact (H.pos p hp).ne'

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
theorem amp_circle {p : M} (hp : p ∈ (d 0).circle) : amp (d 0) a ((d 0).coord p) = 0 := by
  rw [amp, (d 0).coord.left_inv ((d 0).image_subset (circle_subset _ hp))]
  exact H.zero p fun h => disjoint_left.1 (disjoint_carrier_circle _) h hp

omit [T2Space M] in
theorem frame_mem {p : M} (hp : p ∈ (d 0).closedDisk) :
    posJet ((d 0).read F) ((d 0).coord p) ∈ frameSet (baseSet (d 0) P) (nrm (d 0) n) :=
  mem_frameSet H.imm H.normal (d 0) (closedDisk_subset_compl H) hp (H.hess_pos p hp)

/-- Every angle function that vanishes on the boundary circle gives the data of a loop. -/
theorem loopData {h : E 2 → ℝ} (hh : ContDiff ℝ ∞ h)
    (h0 : ∀ p ∈ (d 0).circle, h ((d 0).coord p) = 0) :
    LoopData F (d 0) a (baseSet (d 0) P) (nrm (d 0) n) h where
  isOpen := isOpen_baseSet H
  subset := inter_subset_left
  smooth_ν := contDiffOn_nrm H
  smooth_a := contDiffOn_amp H
  smooth_h := hh
  zero_a := fun _ hx => H.zero _ hx
  mem := fun p hp => by
    refine ⟨frame_mem H hp, ?_⟩
    rw [closedDisk_eq] at hp
    rcases hp with hp | hp
    · exact mem_dom_of_pos (amp_ne_zero H hp) _
    · rw [h0 p hp]
      have hb := H.boundary
      exact mem_dom_of_slit (zet_mem_slitPlane H.imm H.normal (d 0) (closedDisk_subset_compl H)
        (circle_subset _ hp) (H.hess_pos p (circle_subset _ hp)) (hb.ne_zero 0 p ⟨hp, mem_univ p⟩)
        (hb.ne_neg 0 p ⟨hp, mem_univ p⟩)) _

omit [T2Space M] in
theorem detp_ne_zero {p : M} (hp : p ∈ (d 0).closedDisk) :
    detp ((d 0).read F) (amp (d 0) a) ((d 0).coord p) ≠ 0 :=
  (detp_pos (gram2_pdv_pos (injective_fderiv_read' H.imm (d 0)
    ((d 0).coord.map_source ((d 0).image_subset hp))))).ne'

theorem sqS_pos' (h𝒱 : IsLoopFamily 𝒱) {p : M} (hp : p ∈ (d 0).closedDisk) :
    0 < sqS ((d 0).read F) (amp (d 0) a) ((d 0).coord p) :=
  sqS_pos_of_loop (mkLoop h𝒱 (loopData H (h := fun _ => 0) contDiff_const fun _ _ => rfl))
    (VelocityLoop.jet_mem _ p hp) (detp_ne_zero H hp)

end Facts

/-- The leading derivative for the angle zero. -/
noncomputable def lead0 (𝒱 : Par → ℝ → ℂ) (G : E 2 → E 4) (α : E 2 → ℝ) (ν : E 2 → E 4) (x : E 2)
    (θ : ℝ) : E 4 := slow G x + flow 𝒱 G α ν (x, 0, θ)

section Collar

variable (H : PrimitiveData F n d P a) (h𝒱 : IsLoopFamily 𝒱)
include H h𝒱

theorem lead0_circle {p : M} (hp : p ∈ (d 0).circle) (θ : ℝ) :
    lead0 𝒱 ((d 0).read F) (amp (d 0) a) (nrm (d 0) n) ((d 0).coord p) θ =
      pdv 0 ((d 0).read F) ((d 0).coord p) := by
  have hpc := circle_subset _ hp
  have hD := loopData H (h := fun _ => 0) contDiff_const fun _ _ => rfl
  have h1 := h𝒱.of_zero _ (hD.mem p hpc).2 (amp_circle H hp) θ
  rw [lead0, flow, slow]
  simp only at h1 ⊢
  rw [h1, emb_zet (frame_mem H hpc), sub_add_cancel]

theorem lead0_periodic {p : M} (hp : p ∈ (d 0).closedDisk) : Function.Periodic
    (lead0 𝒱 ((d 0).read F) (amp (d 0) a) (nrm (d 0) n) ((d 0).coord p)) (2 * π) := fun θ => by
  have hD := loopData H (h := fun _ => 0) contDiff_const fun _ _ => rfl
  exact congrArg (fun z => slow _ _ + emb _ _ z) (h𝒱.periodic _ (hD.mem p hp).2 θ)

theorem continuousAt_lead0 {p : M} (hp : p ∈ (d 0).closedDisk) (θ : ℝ) :
    ContinuousAt (fun q : E 2 × ℝ => lead0 𝒱 ((d 0).read F) (amp (d 0) a) (nrm (d 0) n) q.1 q.2)
      ((d 0).coord p, θ) := by
  have hG := contDiffAt_read H.imm (d 0) ((d 0).image_subset hp)
  have hD := loopData H (h := fun _ => 0) contDiff_const fun _ _ => rfl
  have h1 : ContinuousAt (slow ((d 0).read F)) ((d 0).coord p) :=
    (contDiffAt_slow hG (frame_mem H hp).2.1.ne').continuousAt
  have h2 : ContinuousAt (flow 𝒱 ((d 0).read F) (amp (d 0) a) (nrm (d 0) n)) ((d 0).coord p, 0, θ) :=
    (contDiffAt_flow h𝒱 (isOpen_baseSet H) (contDiffOn_nrm H) (q := ((d 0).coord p, 0, θ)) hG
      (contDiffAt_amp H hp) (frame_mem H hp) (hD.mem p hp).2).continuousAt
  have h3 : ContinuousAt (fun q : E 2 × ℝ => ((q.1, 0, q.2) : E 2 × ℝ × ℝ)) ((d 0).coord p, θ) := by
    fun_prop
  exact (ContinuousAt.comp (f := Prod.fst) h1 continuousAt_fst).add
    (ContinuousAt.comp (f := fun q : E 2 × ℝ => ((q.1, 0, q.2) : E 2 × ℝ × ℝ)) h2 h3)

/-- The collar function along a later circle. -/
noncomputable def collarFun (𝒱 : Par → ℝ → ℂ) (F n : M → E 4) (d d' : CoordDisk M) (a : M → ℝ)
    (p : M) (θ : ℝ) : ℝ :=
  collarTest (d.read F) (amp d a) (d.curvDet (newMetric F d a) (d.coord p)) (d.coord p)
    (crd d p (d'.Y p)) (lead0 𝒱 (d.read F) (amp d a) (nrm d n) (d.coord p) θ)

theorem continuousAt_collarFun (i : Fin N) {p : M} (hp : p ∈ (d 0).closedDisk)
    (hp' : p ∈ (d i.succ).closedDisk) (θ : ℝ) :
    ContinuousAt (fun q : M × ℝ => collarFun 𝒱 F n (d 0) (d i.succ) a q.1 q.2) (p, θ) := by
  have hs := (d 0).image_subset hp
  have hx := (d 0).coord.map_source hs
  have hG := contDiffAt_read H.imm (d 0) hs
  have hα := contDiffAt_amp H hp
  have hd := detp_ne_zero H hp
  have hc : ContinuousAt (fun q : M × ℝ => (d 0).coord q.1) (p, θ) :=
    ContinuousAt.comp (g := (d 0).coord) (f := Prod.fst) ((d 0).coord.continuousAt hs) continuousAt_fst
  have k4 : ContinuousAt (fun q : M × ℝ => (d 0).curvDet (newMetric F (d 0) a) ((d 0).coord q.1))
      (p, θ) :=
    ContinuousAt.comp (g := (d 0).curvDet (newMetric F (d 0) a)) (f := fun q : M × ℝ => (d 0).coord q.1)
      (continuousAt_newCurv H.imm H.smooth H.zero hx) hc
  have k5 : ContinuousAt (fun q : M × ℝ => crd (d 0) q.1 ((d i.succ).Y q.1)) (p, θ) :=
    ContinuousAt.comp (g := fun p => crd (d 0) p ((d i.succ).Y p)) (f := Prod.fst)
      (continuousAt_crd_Y (d 0) (d i.succ) hs ((d i.succ).image_subset hp')) continuousAt_fst
  have k6 : ContinuousAt (fun q : M × ℝ => lead0 𝒱 ((d 0).read F) (amp (d 0) a) (nrm (d 0) n)
      ((d 0).coord q.1) q.2) (p, θ) :=
    ContinuousAt.comp (g := fun q : E 2 × ℝ => lead0 𝒱 ((d 0).read F) (amp (d 0) a) (nrm (d 0) n) q.1 q.2)
      (f := fun q : M × ℝ => ((d 0).coord q.1, q.2)) (continuousAt_lead0 H h𝒱 hp θ)
      (hc.prodMk continuousAt_snd)
  exact continuousAt_collarTest hc (contDiffAt_sqS hG hα hd).continuousAt (sqS_pos' H h𝒱 hp)
    (contDiffAt_mixd hG hα hd).continuousAt
    (contDiffAt_pdv (contDiffAt_pdv (contDiffAt_pdv hG 1) 1) 1).continuousAt k4 k5 k6

/-- The collar function is positive near the boundary circle. -/
theorem exists_collar : ∃ W₀ : Set M, IsOpen W₀ ∧ (d 0).circle ⊆ W₀ ∧
    ∀ i : Fin N, ∀ p ∈ later d i ∩ W₀, ∀ θ, 0 < collarFun 𝒱 F n (d 0) (d i.succ) a p θ := by
  have h1 : ∀ p₀ ∈ (d 0).circle, ∀ᶠ p in 𝓝 p₀, ∀ i : Fin N, p ∈ later d i →
      ∀ θ ∈ Icc 0 (2 * π), 0 < collarFun 𝒱 F n (d 0) (d i.succ) a p θ := by
    intro p₀ hp₀
    rw [eventually_all]
    intro i
    by_cases hpi : p₀ ∈ (d i.succ).circle
    · refine Eventually.mono (isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun p θ => 0 < collarFun 𝒱 F n (d 0) (d i.succ) a p θ) fun θ _ => ?_) fun p hp _ => hp
      refine (continuousAt_collarFun H h𝒱 i (circle_subset _ hp₀) (circle_subset _ hpi) θ).eventually
        (lt_mem_nhds ?_)
      have hb := H.boundary
      simp only [collarFun]
      rw [lead0_circle H h𝒱 hp₀, collarTest_circle H.imm H.smooth H.zero hp₀
        (hb.ne_zero 0 p₀ ⟨hp₀, mem_univ _⟩)]
      exact hb.cross 0 i.succ (Fin.succ_ne_zero i).symm p₀ ⟨⟨hp₀, hpi⟩, mem_univ _⟩
    · filter_upwards [(isCompact_circle (d i.succ)).isClosed.isOpen_compl.mem_nhds hpi] with p hp hpl
      exact absurd hpl.1 hp
  refine ⟨interior {p | ∀ i : Fin N, p ∈ later d i → ∀ θ ∈ Icc 0 (2 * π),
    0 < collarFun 𝒱 F n (d 0) (d i.succ) a p θ}, isOpen_interior,
    fun p hp => mem_interior_iff_mem_nhds.2 (h1 p hp), ?_⟩
  rintro i p ⟨hp, hpW⟩ θ
  obtain ⟨θ', hθ', h2⟩ := (lead0_periodic H h𝒱 hp.2).exists_mem_Ico₀ Real.two_pi_pos θ
  have h3 := interior_subset hpW i hp θ' (Ico_subset_Icc_self hθ')
  simp only [collarFun] at h3 ⊢
  rw [h2]
  exact h3

end Collar

end SurfaceEmbedding.LoopConstruction
