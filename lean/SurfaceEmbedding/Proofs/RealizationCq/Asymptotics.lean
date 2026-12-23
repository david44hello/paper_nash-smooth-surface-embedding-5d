-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.RealizationCq.FastMap

@[expose] public section

/-!
# The five asymptotic formulas of the fast map
-/

namespace SurfaceEmbedding.RealizationCq

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {d : CoordDisk M} {F : M → E 4}
  {a : M → ℝ}

/-- A bound for the excess of the correctors. -/
noncomputable def total {N : Set PosJet} (U : ℕ → JetOp d N (E 4)) (n : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 n, excess (U j)

/-- The corrector `Uⱼ(G)` as a function of the position and the phase. -/
noncomputable def corr {N : Set PosJet} (U : ℕ → JetOp d N (E 4)) (G : ℝ → M → E 4) (j : ℕ) (z : ℝ)
    (w : E 2 × ℝ) : E 4 := (U j).eval (d.read (G z)) w.1 w.2

/-- The data of the fast map: a slow family that converges in `C³` and correctors with the given first
corrector. -/
structure FastData (V : VelocityLoop F d a) (U : ℕ → JetOp d V.N (E 4)) (n : ℕ) (σ : ℝ)
    (G : ℝ → M → E 4) : Prop where
  smoothF : Smooth F
  one_le : 1 ≤ n
  pos : 0 < σ
  slow : SlowFam F (pw σ) G
  conv : TendstoCq 3 G F univ
  first : ∀ (G : E 2 → E 4) (x : E 2) (θ : ℝ), (x, jet G x) ∈ V.N →
    HasDerivAt (fun t => (U 1).eval G x t) (osc V (x, jet G x) θ) θ
  small : σ * (total U n + 2 : ℕ) < 1

theorem cut_symm {N : Set PosJet} {X : Type*} [NormedAddCommGroup X] (B : Box d N F) {u : E 2 → X}
    (h0 : ∀ x ∈ B.K, d.coord.symm x ∉ d.carrier → u x = 0) {x : E 2} (hx : x ∈ B.K) :
    cut d u (d.coord.symm x) = u x := by
  rw [cut]
  split_ifs with h
  · rw [d.coord.right_inv (B.K_subset hx)]
  · exact (h0 x hx fun hc => h (Oblique.carrier_subset d hc)).symm

theorem abs_pow_le {z : ℝ} (hz : 0 < z ∧ z < 1) {j : ℕ} (hj : 1 ≤ j) : |z ^ j| ≤ z := by
  rw [abs_of_pos (pow_pos hz.1 j)]
  simpa using pow_le_pow_of_le_one hz.1.le hz.2.le hj

theorem abs_pow_inv_le {z : ℝ} (hz : 0 < z ∧ z < 1) {j : ℕ} (hj : 2 ≤ j) : |z ^ j * z⁻¹| ≤ z := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h1 : z ^ (i + 2) * z⁻¹ = z ^ (i + 1) := by
    rw [show i + 2 = i + 1 + 1 from rfl, pow_succ, mul_assoc, mul_inv_cancel₀ hz.1.ne', mul_one]
  rw [h1]
  exact abs_pow_le hz (Nat.le_add_left 1 i)

/-- The derivative of `V - v` along a jet, in a direction of the jets. -/
noncomputable def oscD (V : VelocityLoop F d a) (y : PosJet × PosJet) (θ : ℝ) : E 4 :=
  fderiv ℝ (fun w : PosJet × ℝ => osc V w.1 w.2) (y.1, θ) (y.2, 0)

section Loop

variable (V : VelocityLoop F d a)

theorem contDiffAt_osc {j : PosJet} (hj : j ∈ V.N) (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun w : PosJet × ℝ => osc V w.1 w.2) (j, θ) :=
  (contDiffOn_osc V).contDiffAt ((V.isOpen_N.prod isOpen_univ).mem_nhds ⟨hj, mem_univ _⟩)

theorem oscD_periodic : ∀ y ∈ {y : PosJet × PosJet | y.1 ∈ V.N},
    Function.Periodic (oscD V y) (2 * Real.pi) := by
  intro y hy θ
  have h1 : (fun w : PosJet × ℝ => osc V (w + (0, 2 * Real.pi)).1 (w + (0, 2 * Real.pi)).2) =ᶠ[𝓝 (y.1, θ)]
      fun w => osc V w.1 w.2 := by
    filter_upwards [(V.isOpen_N.prod isOpen_univ).mem_nhds (⟨hy, mem_univ θ⟩ : (y.1, θ) ∈ V.N ×ˢ univ)]
      with w hw
    simpa using osc_periodic V w.1 hw.1 w.2
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun w : PosJet × ℝ => osc V w.1 w.2) (x := (y.1, θ))
    (0, 2 * Real.pi)
  rw [h1.fderiv_eq] at h2
  have h3 : ((y.1, θ) : PosJet × ℝ) + (0, 2 * Real.pi) = (y.1, θ + 2 * Real.pi) := by simp
  rw [h3] at h2
  rw [oscD, oscD, h2]

theorem oscD_continuousAt : ∀ y ∈ {y : PosJet × PosJet | y.1 ∈ V.N}, ∀ θ,
    ContinuousAt (fun w : (PosJet × PosJet) × ℝ => oscD V w.1 w.2) (y, θ) := by
  intro y hy θ
  have h1 : ContinuousAt (fderiv ℝ fun w : PosJet × ℝ => osc V w.1 w.2) (y.1, θ) :=
    ((contDiffAt_osc V hy θ).fderiv_right (m := ∞) (by simp)).continuousAt
  have h2 : ContinuousAt (fun w : (PosJet × PosJet) × ℝ => (w.1.1, w.2)) (y, θ) := by fun_prop
  have h3 : ContinuousAt (fun w : (PosJet × PosJet) × ℝ => ((w.1.2, 0) : PosJet × ℝ)) (y, θ) := by
    fun_prop
  exact (ContinuousAt.comp (f := fun w : (PosJet × PosJet) × ℝ => (w.1.1, w.2)) (x := (y, θ)) h1
    h2).clm_apply h3

/-- The derivative of `V - v` in the phase. -/
noncomputable def oscT (V : VelocityLoop F d a) (j : PosJet) (θ : ℝ) : E 4 := deriv (osc V j) θ

theorem oscT_eq {j : PosJet} (hj : j ∈ V.N) (θ : ℝ) :
    oscT V j θ = fderiv ℝ (fun w : PosJet × ℝ => osc V w.1 w.2) (j, θ) (0, 1) :=
  (((contDiffAt_osc V hj θ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ j).prodMk (hasDerivAt_id θ))).deriv

theorem oscT_periodic : ∀ j ∈ V.N, Function.Periodic (oscT V j) (2 * Real.pi) := by
  intro j hj θ
  have h1 : (fun t => osc V j (t + 2 * Real.pi)) = osc V j := funext (osc_periodic V j hj)
  rw [oscT, oscT, ← deriv_comp_add_const, h1]

theorem oscT_continuousAt : ∀ j ∈ V.N, ∀ θ,
    ContinuousAt (fun w : PosJet × ℝ => oscT V w.1 w.2) (j, θ) := by
  intro j hj θ
  have h1 : ContinuousAt (fderiv ℝ fun w : PosJet × ℝ => osc V w.1 w.2) (j, θ) :=
    ((contDiffAt_osc V hj θ).fderiv_right (m := ∞) (by simp)).continuousAt
  refine (h1.clm_apply (continuousAt_const (y := ((0, 1) : PosJet × ℝ)))).congr ?_
  filter_upwards [(V.isOpen_N.prod isOpen_univ).mem_nhds (⟨hj, mem_univ θ⟩ : (j, θ) ∈ V.N ×ˢ univ)]
    with w hw using (oscT_eq V hw.1 w.2).symm

theorem osc_continuousAt : ∀ j ∈ V.N, ∀ θ,
    ContinuousAt (fun w : PosJet × ℝ => osc V w.1 w.2) (j, θ) := fun _ hj θ =>
  (contDiffAt_osc V hj θ).continuousAt

theorem differentiableAt_jet {G : E 2 → E 4} {x : E 2} (h : ContDiffAt ℝ ∞ G x) :
    DifferentiableAt ℝ (jet G) x := by
  have h13 : jet G =ᶠ[𝓝 x] fun y => jetL₁ (fderiv ℝ G y) + jetL₂ (fderiv ℝ (fderiv ℝ G) y) := by
    filter_upwards [eventually_differentiableAt_fderiv h] with y hy using jet_eq hy
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h13
  exact (clm_differentiableAt jetL₁ ((contDiffAt_fderiv h).differentiableAt (by simp))).add
    (clm_differentiableAt (V := E 2 →L[ℝ] E 2 →L[ℝ] E 4) (X := Fin 5 → E 4) jetL₂
      ((contDiffAt_fderiv2 h).differentiableAt (by simp)))

/-- The derivative of `V - v` along a map in the direction `y`. -/
theorem pdv_osc {G : E 2 → E 4} {x : E 2} (h : ContDiffAt ℝ ∞ G x) (hj : (x, jet G x) ∈ V.N) (θ : ℝ) :
    DifferentiableAt ℝ (fun y => osc V (y, jet G y) θ) x ∧
      pdv 1 (fun y => osc V (y, jet G y) θ) x =
        oscD V ((x, jet G x), (e 1, fderiv ℝ (jet G) x (e 1))) θ := by
  have h1 := (contDiffAt_osc V hj θ).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun y : E 2 => (((y, jet G y), θ) : PosJet × ℝ))
      (((ContinuousLinearMap.id ℝ (E 2)).prod (fderiv ℝ (jet G) x)).prod 0) x :=
    ((hasFDerivAt_id x).prodMk (differentiableAt_jet h).hasFDerivAt).prodMk (hasFDerivAt_const θ x)
  have h3 : HasFDerivAt (fun y => osc V (y, jet G y) θ)
      ((fderiv ℝ (fun w : PosJet × ℝ => osc V w.1 w.2) ((x, jet G x), θ)).comp
        (((ContinuousLinearMap.id ℝ (E 2)).prod (fderiv ℝ (jet G) x)).prod 0)) x :=
    HasFDerivAt.comp (g := fun w : PosJet × ℝ => osc V w.1 w.2)
      (f := fun y : E 2 => (((y, jet G y), θ) : PosJet × ℝ)) x h1.hasFDerivAt h2
  refine ⟨h3.differentiableAt, ?_⟩
  rw [pdv, h3.fderiv]
  rfl

end Loop

namespace FastData

variable {V : VelocityLoop F d a} {U : ℕ → JetOp d V.N (E 4)} {n : ℕ} {σ : ℝ} {G : ℝ → M → E 4}

theorem scale (h : FastData V U n σ G) : Scale (pw σ) := scale_pw h.pos.le

theorem fam (h : FastData V U n σ G) (B : Box d V.N F) {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    Fam ⊤ (sw (pw σ) (total U n)) (B.K ×ˢ (univ : Set ℝ)) (corr U G j) :=
  (h.slow.eval h.smoothF V.isOpen_N B h.scale (U j)).sw_mono h.scale
    (Finset.single_le_sum (f := fun j => excess (U j)) (fun _ _ => Nat.zero_le _) hj)

theorem all_smooth (h : FastData V U n σ G) (B : Box d V.N F) : ∀ᶠ z in 𝓝[>] (0 : ℝ),
    ∀ j ∈ Finset.Icc 1 n, ∀ x ∈ B.K, ∀ θ, ContDiffAt ℝ ∞ (corr U G j z) (x, θ) :=
  (Finset.eventually_all _).2 fun _ hj => (h.fam B hj).smooth.mono fun _ hz x hx θ =>
    hz (x, θ) ⟨hx, mem_univ _⟩

/-- The fast map in the coordinates of the disk. -/
theorem read_eq (h : FastData V U n σ G) (B : Box d V.N F) : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ B.K,
    d.read (fastMap U n z (G z)) x =
      d.read (G z) x + ∑ j ∈ Finset.Icc 1 n, z ^ j • corr U G j z (x, x 0 / z) := by
  filter_upwards [h.slow.near h.smoothF B] with z hz x hx
  change G z (d.coord.symm x) + ∑ j ∈ Finset.Icc 1 n, z ^ j • (U j).ext (G z) (d.phase z)
    (d.coord.symm x) = _
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [ext_phase, cut_symm B (fun y hy hyd => eval_eq_zero _ (B.Q_subset (hz y hy)) hyd _) hx]
  rfl

theorem pdv_eq (h : FastData V U n σ G) (B : Box d V.N F) : ∀ᶠ z in 𝓝[>] (0 : ℝ),
    ∀ x ∈ interior B.K, ∀ i, pdv i (d.read (fastMap U n z (G z))) x = pdv i (d.read (G z)) x +
      ∑ j ∈ Finset.Icc 1 n, z ^ j • DD i z (corr U G j z) (x, x 0 / z) := by
  filter_upwards [h.read_eq B, h.all_smooth B, h.slow.smooth] with z h1 h2 h3 x hx i
  exact pdv_fast isOpen_interior (fun y hy => h1 y (interior_subset hy))
    (fun y hy => (contDiffAt_read h3 d.coord_mem (B.K_subset (interior_subset hy))).differentiableAt
      (by simp))
    (fun j hj y hy => (h2 j hj y (interior_subset hy) _).differentiableAt (by simp)) i x hx

theorem contDiffAt_DD {g : E 2 × ℝ → E 4} {w : E 2 × ℝ} (h : ContDiffAt ℝ ∞ g w) (i : Fin 2) (z : ℝ) :
    ContDiffAt ℝ ∞ (DD i z g) w := (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem pdv_pdv_eq (h : FastData V U n σ G) (B : Box d V.N F) : ∀ᶠ z in 𝓝[>] (0 : ℝ),
    ∀ x ∈ interior B.K, ∀ i k, pdv k (pdv i (d.read (fastMap U n z (G z)))) x =
      pdv k (pdv i (d.read (G z))) x +
        ∑ j ∈ Finset.Icc 1 n, z ^ j • DD k z (DD i z (corr U G j z)) (x, x 0 / z) := by
  filter_upwards [h.pdv_eq B, h.all_smooth B, h.slow.smooth] with z h1 h2 h3 x hx i k
  exact pdv_fast isOpen_interior (fun y hy => h1 y hy i)
    (fun y hy => differentiableAt_pdv (contDiffAt_read h3 d.coord_mem
      (B.K_subset (interior_subset hy))) i)
    (fun j hj y hy => (contDiffAt_DD (h2 j hj y (interior_subset hy) _) i z).differentiableAt
      (by simp)) k x hx

/-- The phase derivative of the first corrector. -/
theorem first_eq (h : FastData V U n σ G) (B : Box d V.N F) : ∀ᶠ z in 𝓝[>] (0 : ℝ),
    ∀ x ∈ B.K, ∀ θ, Dt (corr U G 1 z) (x, θ) = osc V (x, jet (d.read (G z)) x) θ := by
  filter_upwards [h.all_smooth B, h.slow.near h.smoothF B] with z h1 h2 x hx θ
  have h3 := h1 1 (Finset.mem_Icc.2 ⟨le_rfl, h.one_le⟩) x hx θ
  exact (hasDerivAt_phase (h3.differentiableAt (by simp))).unique
    (h.first _ x θ (B.Q_subset (h2 x hx)))

theorem small_one (h : FastData V U n σ G) : σ * (total U n + 1 : ℕ) < 1 := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ h.pos.le) h.small
  exact_mod_cast Nat.le_succ _

theorem small_first (h : FastData V U n σ G) (B : Box d V.N F) (i : Fin 2) :
    TendstoUniformlyOn (fun z x => ∑ j ∈ Finset.Icc 1 n, z ^ j • Dx i (corr U G j z) (x, x 0 / z)) 0
      (𝓝[>] 0) B.K :=
  unif_sum fun _ hj => small_term (fam_Dx (h.fam B hj) i) h.small_one
    (eventually_unit.mono fun _ hz => abs_pow_le hz (Finset.mem_Icc.1 hj).1)

theorem small_second (h : FastData V U n σ G) (B : Box d V.N F) (i k : Fin 2) :
    TendstoUniformlyOn (fun z x => ∑ j ∈ Finset.Icc 1 n,
      z ^ j • Dx k (Dx i (corr U G j z)) (x, x 0 / z)) 0 (𝓝[>] 0) B.K :=
  unif_sum fun _ hj => small_term (fam_Dx (fam_Dx (h.fam B hj) i) k) h.small
    (eventually_unit.mono fun _ hz => abs_pow_le hz (Finset.mem_Icc.1 hj).1)

theorem mem_erase {j : ℕ} (hj : j ∈ (Finset.Icc 1 n).erase 1) : j ∈ Finset.Icc 1 n ∧ 2 ≤ j := by
  obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hj
  have := (Finset.mem_Icc.1 h2).1
  exact ⟨h2, by omega⟩

theorem disk_subset (B : Box d V.N F) : d.coord '' d.closedDisk ⊆ B.K :=
  B.subset_interior.trans interior_subset

theorem jets_near (h : FastData V U n σ G) (B : Box d V.N F) : ∀ᶠ z in 𝓝[>] (0 : ℝ),
    ∀ x ∈ B.K, (x, jet (d.read (G z)) x) ∈ V.N :=
  (h.slow.near h.smoothF B).mono fun _ hz x hx => B.Q_subset (hz x hx)

theorem jets_mem (B : Box d V.N F) : ∀ x ∈ B.K, (x, jet (d.read F) x) ∈ V.N := fun x hx =>
  B.Q_subset (B.near x hx _ (by simpa using B.δ_pos.le))

theorem continuousOn_jets (h : FastData V U n σ G) (B : Box d V.N F) :
    ContinuousOn (fun x => ((x, jet (d.read F) x) : PosJet)) B.K :=
  continuousOn_id.prodMk ((Oblique.continuousOn_jet d.coord.open_target
    (Oblique.contDiffOn_read h.smoothF d.coord_mem)).mono B.K_subset)

theorem jets_conv (h : FastData V U n σ G) (B : Box d V.N F) :
    TendstoUniformlyOn (fun z x => ((x, jet (d.read (G z)) x) : PosJet) - (x, jet (d.read F) x)) 0
      (𝓝[>] 0) B.K := by
  have h1 := (jet_conv h.slow.smooth h.smoothF h.conv B).1
  rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
  intro ε hε
  filter_upwards [h1 ε hε] with z hz x hx
  have h2 := hz x hx
  rw [dist_comm, dist_eq_norm, Pi.zero_apply, sub_zero] at h2 ⊢
  rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero]
  exact max_lt hε h2

/-- **The derivative in `y`.** -/
theorem deriv_y (h : FastData V U n σ G) (B : Box d V.N F) :
    TendstoUniformlyOn (fun z x => pdv 1 (d.read (fastMap U n z (G z))) x - pdv 1 (d.read F) x) 0
      (𝓝[>] 0) (d.coord '' d.closedDisk) := by
  have h1 := (unif_add (slow_pdv h.slow.smooth h.smoothF h.conv B 1) (h.small_first B 1)).mono
    (disk_subset B)
  refine h1.congr ?_
  filter_upwards [h.pdv_eq B] with z hz x hx
  simp only [hz x (B.subset_interior hx) 1, DD_one]
  abel

/-- **The second derivative in `y`.** -/
theorem deriv_yy (h : FastData V U n σ G) (B : Box d V.N F) :
    TendstoUniformlyOn (fun z x => pdv 1 (pdv 1 (d.read (fastMap U n z (G z)))) x -
      pdv 1 (pdv 1 (d.read F)) x) 0 (𝓝[>] 0) (d.coord '' d.closedDisk) := by
  have h1 := (unif_add (slow_pdv_pdv h.slow.smooth h.smoothF h.conv B 1 1)
    (h.small_second B 1 1)).mono (disk_subset B)
  refine h1.congr ?_
  filter_upwards [h.pdv_pdv_eq B] with z hz x hx
  simp only [hz x (B.subset_interior hx) 1 1, DD_one]
  abel

theorem split_first {X : Type*} [AddCommGroup X] (h : 1 ≤ n) (w : ℕ → X) :
    ∑ j ∈ Finset.Icc 1 n, w j = w 1 + ∑ j ∈ (Finset.Icc 1 n).erase 1, w j :=
  (Finset.add_sum_erase _ _ (Finset.mem_Icc.2 ⟨le_rfl, h⟩)).symm

/-- **The derivative in `x`.** -/
theorem deriv_x (h : FastData V U n σ G) (B : Box d V.N F) :
    TendstoUniformlyOn (fun z x => pdv 0 (d.read (fastMap U n z (G z))) x - V.lead x (x 0 / z)) 0
      (𝓝[>] 0) (d.coord '' d.closedDisk) := by
  have h1 : TendstoUniformlyOn (fun z x => ∑ j ∈ (Finset.Icc 1 n).erase 1,
      (z ^ j * z⁻¹) • Dt (corr U G j z) (x, x 0 / z)) 0 (𝓝[>] 0) B.K :=
    unif_sum fun j hj => small_term (fam_Dt (h.fam B (mem_erase hj).1)) h.small_one
      (eventually_unit.mono fun _ hz => abs_pow_inv_le hz (mem_erase hj).2)
  have h2 := main_conv (osc_periodic V) (osc_continuousAt V) B.isCompact_K (h.continuousOn_jets B)
    (jets_mem B) (h.jets_near B) (h.jets_conv B)
  have h3 := (unif_add (unif_add (slow_pdv h.slow.smooth h.smoothF h.conv B 0) (h.small_first B 0))
    (unif_add h1 h2)).mono (disk_subset B)
  refine h3.congr ?_
  filter_upwards [h.pdv_eq B, h.first_eq B, eventually_unit] with z hz hf hz1 x hx
  have hzz : z ^ 1 * z⁻¹ = 1 := by rw [pow_one, mul_inv_cancel₀ hz1.1.ne']
  simp only [hz x (B.subset_interior hx) 0, DD_zero, smul_add, Finset.sum_add_distrib, smul_smul,
    lead_eq]
  rw [split_first h.one_le fun j => (z ^ j * z⁻¹) • Dt (corr U G j z) (x, x 0 / z), hzz, one_smul,
    hf x (disk_subset B hx)]
  abel

/-- **The mixed second derivative.** -/
theorem deriv_xy (h : FastData V U n σ G) (B : Box d V.N F) :
    TendstoUniformlyOn (fun z x => pdv 0 (pdv 1 (d.read (fastMap U n z (G z)))) x -
      V.leadY x (x 0 / z)) 0 (𝓝[>] 0) (d.coord '' d.closedDisk) := by
  have h1 : TendstoUniformlyOn (fun z x => ∑ j ∈ (Finset.Icc 1 n).erase 1,
      (z ^ j * z⁻¹) • Dt (Dx 1 (corr U G j z)) (x, x 0 / z)) 0 (𝓝[>] 0) B.K :=
    unif_sum fun j hj => small_term (fam_Dt (fam_Dx (h.fam B (mem_erase hj).1) 1)) h.small
      (eventually_unit.mono fun _ hz => abs_pow_inv_le hz (mem_erase hj).2)
  have hFs : ∀ x ∈ B.K, ContDiffAt ℝ ∞ (d.read F) x := fun x hx =>
    contDiffAt_read h.smoothF d.coord_mem (B.K_subset hx)
  have hjc : ContinuousOn (fun x => fderiv ℝ (jet (d.read F)) x (e 1)) B.K := by
    have h4 : ∀ i, ContDiffOn ℝ ∞ (fun x => jet (d.read F) x i) d.coord.target := by
      have h5 : ContDiffOn ℝ ∞ (d.read F) d.coord.target :=
        Oblique.contDiffOn_read h.smoothF d.coord_mem
      have h6 := fun i => Oblique.contDiffOn_pdv d.coord.open_target h5 i
      have h7 := fun i j => Oblique.contDiffOn_pdv d.coord.open_target (h6 j) i
      intro i
      fin_cases i
      · exact h6 0
      · exact h6 1
      · exact h7 0 0
      · exact h7 0 1
      · exact h7 1 1
    have h8 : ContDiffOn ℝ ∞ (jet (d.read F)) d.coord.target := contDiffOn_pi.2 h4
    exact ((h8.continuousOn_fderiv_of_isOpen d.coord.open_target (by simp)).mono B.K_subset).clm_apply
      continuousOn_const
  have hj := jet_conv h.slow.smooth h.smoothF h.conv B
  have h2 := main_conv (Φ := oscD V) (oscD_periodic V) (oscD_continuousAt V) B.isCompact_K
    (u := fun x => ((x, jet (d.read F) x), (e 1, fderiv ℝ (jet (d.read F)) x (e 1))))
    (v := fun z x => ((x, jet (d.read (G z)) x), (e 1, fderiv ℝ (jet (d.read (G z))) x (e 1))))
    ((h.continuousOn_jets B).prodMk (continuousOn_const.prodMk hjc)) (jets_mem B) (h.jets_near B) (by
      have h4 := h.jets_conv B
      have h5 := hj.2
      rw [Metric.tendstoUniformlyOn_iff] at h4 h5 ⊢
      intro ε hε
      filter_upwards [h4 ε hε, h5 ε hε] with z h6 h7 x hx
      have h8 := h6 x hx
      have h9 := h7 x hx
      rw [dist_comm, dist_eq_norm, Pi.zero_apply, sub_zero] at h8 h9 ⊢
      rw [Prod.mk_sub_mk, Prod.norm_mk]
      refine max_lt h8 ?_
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero]
      exact max_lt hε h9)
  have h3 := (unif_add (unif_add (slow_pdv_pdv h.slow.smooth h.smoothF h.conv B 1 0)
    (h.small_second B 1 0)) (unif_add h1 h2)).mono (disk_subset B)
  refine h3.congr ?_
  filter_upwards [h.pdv_pdv_eq B, h.first_eq B, eventually_unit, h.all_smooth B, h.slow.smooth,
    h.jets_near B] with z hz hf hz1 hs hG hjz x hx
  have hxi := B.subset_interior hx
  have hxK := disk_subset B hx
  have hzz : z ^ 1 * z⁻¹ = 1 := by rw [pow_one, mul_inv_cancel₀ hz1.1.ne']
  have hc := hs 1 (Finset.mem_Icc.2 ⟨le_rfl, h.one_le⟩) x hxK (x 0 / z)
  have hGx : ContDiffAt ℝ ∞ (d.read (G z)) x := contDiffAt_read hG d.coord_mem (B.K_subset hxK)
  have hmain : Dt (Dx 1 (corr U G 1 z)) (x, x 0 / z) =
      oscD V ((x, jet (d.read (G z)) x), (e 1, fderiv ℝ (jet (d.read (G z))) x (e 1))) (x 0 / z) := by
    rw [Dt_Dx hc, ← pdv_slice ((contDiffAt_Dt hc).differentiableAt (by simp)),
      ← (pdv_osc V hGx (hjz x hxK) (x 0 / z)).2]
    refine pdv_congr ?_ 1
    filter_upwards [mem_interior_iff_mem_nhds.1 hxi] with y hy using hf y hy _
  have hlead : V.leadY x (x 0 / z) = pdv 0 (pdv 1 (d.read F)) x +
      oscD V ((x, jet (d.read F) x), (e 1, fderiv ℝ (jet (d.read F)) x (e 1))) (x 0 / z) := by
    have h4 := pdv_osc V (hFs x hxK) (jets_mem B x hxK) (x 0 / z)
    have h5 : (fun y => V.lead y (x 0 / z)) =
        fun y => pdv 0 (d.read F) y + osc V (y, jet (d.read F) y) (x 0 / z) :=
      funext fun y => lead_eq V y _
    rw [VelocityLoop.leadY, h5, pdv_comm (hFs x hxK) 0 1, ← h4.2]
    exact congrArg (fun L : E 2 →L[ℝ] E 4 => L (e 1))
      (fderiv_fun_add (differentiableAt_pdv (hFs x hxK) 0) h4.1)
  simp only [hz x hxi 1 0, DD_one, DD_zero, smul_add, Finset.sum_add_distrib, smul_smul, hlead]
  rw [split_first h.one_le fun j => (z ^ j * z⁻¹) • Dt (Dx 1 (corr U G j z)) (x, x 0 / z), hzz,
    one_smul, hmain]
  abel

/-- **The second derivative in `x`**, with the factor `z`. -/
theorem deriv_xx (h : FastData V U n σ G) (B : Box d V.N F) :
    TendstoUniformlyOn (fun z x => z • pdv 0 (pdv 0 (d.read (fastMap U n z (G z)))) x -
      deriv (V.along x) (x 0 / z)) 0 (𝓝[>] 0) (d.coord '' d.closedDisk) := by
  have h0 : TendstoUniformlyOn (fun z x => z • pdv 0 (pdv 0 (d.read (G z))) x) 0 (𝓝[>] 0) B.K := by
    obtain ⟨C, hC⟩ := (h.slow.read B).bound 2 le_top
    have h1 : Tendsto (fun z : ℝ => z * C) (𝓝[>] 0) (𝓝 0) := by
      have h2 := (tendsto_pw one_pos).mul_const C
      simpa [pw_one] using h2
    refine unif_of_le (g := fun z => z * C) ?_ h1
    filter_upwards [hC, (h.slow.read B).smooth, eventually_unit] with z h3 h4 h5 x hx
    rw [norm_smul, Real.norm_of_nonneg h5.1.le]
    refine mul_le_mul_of_nonneg_left ((norm_pdv_pdv_le (h4 x hx) 0 0).trans ?_) h5.1.le
    simpa [jetWt] using h3 x hx
  have hb : ∀ j ∈ Finset.Icc 1 n, ∀ᶠ z in 𝓝[>] (0 : ℝ), |z * z ^ j| ≤ z := fun j _ =>
    eventually_unit.mono fun z hz => by
      rw [← pow_succ']
      exact abs_pow_le hz (Nat.le_add_left 1 j)
  have hb' : ∀ j ∈ Finset.Icc 1 n, ∀ᶠ z in 𝓝[>] (0 : ℝ), |z * z ^ j * z⁻¹| ≤ z := fun j hj =>
    eventually_unit.mono fun z hz => by
      rw [← pow_succ']
      exact abs_pow_inv_le hz (by have := (Finset.mem_Icc.1 hj).1; omega)
  have hb'' : ∀ j ∈ (Finset.Icc 1 n).erase 1, ∀ᶠ z in 𝓝[>] (0 : ℝ), |z * z ^ j * (z⁻¹ * z⁻¹)| ≤ z :=
    fun j hj => eventually_unit.mono fun z hz => by
      have h1 : z * z ^ j * (z⁻¹ * z⁻¹) = z ^ j * z⁻¹ := by
        have := hz.1.ne'
        field_simp
      rw [h1]
      exact abs_pow_inv_le hz (mem_erase hj).2
  have h1 : TendstoUniformlyOn (fun z x => ∑ j ∈ Finset.Icc 1 n,
      (z * z ^ j) • Dx 0 (Dx 0 (corr U G j z)) (x, x 0 / z)) 0 (𝓝[>] 0) B.K :=
    unif_sum fun j hj => small_term (fam_Dx (fam_Dx (h.fam B hj) 0) 0) h.small (hb j hj)
  have h2 : TendstoUniformlyOn (fun z x => ∑ j ∈ Finset.Icc 1 n,
      (z * z ^ j * z⁻¹) • Dx 0 (Dt (corr U G j z)) (x, x 0 / z)) 0 (𝓝[>] 0) B.K :=
    unif_sum fun j hj => small_term (fam_Dx (fam_Dt (h.fam B hj)) 0) h.small (hb' j hj)
  have h3 : TendstoUniformlyOn (fun z x => ∑ j ∈ Finset.Icc 1 n,
      (z * z ^ j * z⁻¹) • Dt (Dx 0 (corr U G j z)) (x, x 0 / z)) 0 (𝓝[>] 0) B.K :=
    unif_sum fun j hj => small_term (fam_Dt (fam_Dx (h.fam B hj) 0)) h.small (hb' j hj)
  have h4 : TendstoUniformlyOn (fun z x => ∑ j ∈ (Finset.Icc 1 n).erase 1,
      (z * z ^ j * (z⁻¹ * z⁻¹)) • Dt (Dt (corr U G j z)) (x, x 0 / z)) 0 (𝓝[>] 0) B.K :=
    unif_sum fun j hj => small_term (fam_Dt (fam_Dt (h.fam B (mem_erase hj).1))) h.small (hb'' j hj)
  have h5 := main_conv (Φ := oscT V) (oscT_periodic V) (oscT_continuousAt V) B.isCompact_K
    (h.continuousOn_jets B) (jets_mem B) (h.jets_near B) (h.jets_conv B)
  have h6 := (unif_add (unif_add h0 h1) (unif_add (unif_add h2 h3) (unif_add h4 h5))).mono
    (disk_subset B)
  refine h6.congr ?_
  filter_upwards [h.pdv_pdv_eq B, h.first_eq B, eventually_unit, h.all_smooth B] with z hz hf hz1 hs x hx
  have hxi := B.subset_interior hx
  have hxK := disk_subset B hx
  have hzz : z * z ^ 1 * (z⁻¹ * z⁻¹) = 1 := by
    have := hz1.1.ne'
    field_simp
  have hc := hs 1 (Finset.mem_Icc.2 ⟨le_rfl, h.one_le⟩) x hxK (x 0 / z)
  have hmain : Dt (Dt (corr U G 1 z)) (x, x 0 / z) =
      oscT V (x, jet (d.read (G z)) x) (x 0 / z) := by
    have h7 := (hasDerivAt_phase ((contDiffAt_Dt hc).differentiableAt (by simp))).deriv
    rw [← h7, oscT]
    exact congrArg (fun g : ℝ → E 4 => deriv g (x 0 / z)) (funext fun θ => hf x hxK θ)
  have halong : deriv (V.along x) (x 0 / z) = oscT V (x, jet (d.read F) x) (x 0 / z) := by
    have h7 : osc V (x, jet (d.read F) x) = fun θ => V.along x θ - loopMean (x, jet (d.read F) x) := rfl
    rw [oscT, h7, deriv_sub_const]
  have hterm : ∀ j ∈ Finset.Icc 1 n, z • z ^ j • DD 0 z (DD 0 z (corr U G j z)) (x, x 0 / z) =
      (z * z ^ j) • Dx 0 (Dx 0 (corr U G j z)) (x, x 0 / z) +
        ((z * z ^ j * z⁻¹) • Dx 0 (Dt (corr U G j z)) (x, x 0 / z) +
          (z * z ^ j * z⁻¹) • Dt (Dx 0 (corr U G j z)) (x, x 0 / z)) +
        (z * z ^ j * (z⁻¹ * z⁻¹)) • Dt (Dt (corr U G j z)) (x, x 0 / z) := fun j hj => by
    rw [DD_zero_zero (hs j hj x hxK _)]
    module
  simp only [hz x hxi 0 0, smul_add, Finset.smul_sum]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib]
  rw [split_first h.one_le fun j => (z * z ^ j * (z⁻¹ * z⁻¹)) • Dt (Dt (corr U G j z)) (x, x 0 / z),
    hzz, one_smul, hmain, halong]
  abel

end FastData

end SurfaceEmbedding.RealizationCq
