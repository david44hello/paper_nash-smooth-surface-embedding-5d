-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CrossingControl.Loop
public import SurfaceEmbedding.Proofs.CrossingControl.Limits
public import SurfaceEmbedding.Proofs.CrossingControl.Compactness
public import SurfaceEmbedding.Proofs.ResidualCurvature

@[expose] public section

/-!
# Convergence of the second form on the disk

Along a filter of pairs `(z, p)` with `z → 0`, `p` in the open disk, `p → p₀` and with convergent phases,
the coefficients of the second form converge to the normal data of the loop. The Gauss equation bounds
the component of the coefficient of `dx²` along the coefficient of `dy²`.
-/

namespace SurfaceEmbedding.CrossingControl

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {F : M → E 4} {d : CoordDisk M} {a : M → ℝ}

section Metric

/-- The metric after the primitive addition. -/
noncomputable def plusMetric (F : M → E 4) (d : CoordDisk M) (a : M → ℝ) : Ten M :=
  gam F + d.sq fun p => a p ^ 2

theorem isSmoothSym_plus [T2Space M] (hF : Smooth F) (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a)
    (h0 : ∀ p ∉ d.carrier, a p = 0) : IsSmoothSym (plusMetric F d a) :=
  (isSmoothSym_gam hF).add (isSmoothSym_sq d (ha.pow 2) fun p hp => by simp [h0 p hp])

omit [IsManifold (𝓡 2) ∞ M] in
theorem isPos_plus (hF : Imm F) : IsPos (plusMetric F d a) := fun p v hv =>
  add_pos_of_pos_of_nonneg (hF.isPos_gam p v hv)
    (mul_nonneg (sq_nonneg (a p)) (mul_self_nonneg (d.dxL p v)))

theorem det_plus_pos [T2Space M] (hF : Imm F) (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a)
    (h0 : ∀ p ∉ d.carrier, a p = 0) {x : E 2} (hx : x ∈ d.coord.target) :
    0 < (tenMat (plusMetric F d a) d.coord x).det :=
  ((isPos_plus hF).posDef_tenMat (isSmoothSym_plus hF.1 ha h0).1 d.coord_mem hx).det_pos

/-- The curvature times the determinant is a continuous function of the coordinates. -/
theorem continuousOn_curvLocal_det {G : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {W : Set (E 2)}
    (hW : IsOpen W) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) W) (hdet : ∀ y ∈ W, (G y).det ≠ 0)
    (hs : ∀ y ∈ W, ∀ i j, G y i j = G y j i) :
    ContinuousOn (fun x => curvLocal G x * (G x).det) W := by
  have h1 := fun k i j => Residual.contDiffOn_lowered hW hG k i j
  have h2 := fun k l => Residual.contDiffOn_inv hG hdet k l
  refine ContinuousOn.congr ?_ fun x hx => Residual.curvLocal_mul_det hW hG hdet hs hx
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have h3 := fun c k i j => (Residual.contDiffOn_pd hW (h1 k i j) c).continuousOn
  have h4 := fun k i j => (h1 k i j).continuousOn
  have h5 := fun k l => (h2 k l).continuousOn
  refine (((h3 0 0 1 1).sub (h3 1 0 0 1)).sub ?_).add ?_
  · exact ((((h5 0 0).mul (h4 0 1 1)).add ((h5 0 1).mul (h4 1 1 1))).mul (h4 0 0 0)).add
      ((((h5 1 0).mul (h4 0 1 1)).add ((h5 1 1).mul (h4 1 1 1))).mul (h4 1 0 0))
  · exact ((((h5 0 0).mul (h4 0 0 1)).add ((h5 0 1).mul (h4 1 0 1))).mul (h4 0 0 1)).add
      ((((h5 1 0).mul (h4 0 0 1)).add ((h5 1 1).mul (h4 1 0 1))).mul (h4 1 0 1))

theorem continuousOn_curvDet [T2Space M] (hF : Imm F) (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a)
    (h0 : ∀ p ∉ d.carrier, a p = 0) :
    ContinuousOn (d.curvDet (plusMetric F d a)) d.coord.target := by
  have hS := isSmoothSym_plus hF.1 ha h0
  exact continuousOn_curvLocal_det d.coord.open_target (fun i j => hS.2 d.coord d.coord_mem i j)
    (fun y hy => (det_plus_pos hF ha h0 hy).ne') fun y _ i j => hS.1 _ _ _

/-- The Gauss equation for a map with the given induced metric. -/
theorem curvDet_eq_gauss {f : M → E 4} (hf : Imm f) {T : Ten M} (hT : gam f = T) {x : E 2}
    (hx : x ∈ d.coord.target) :
    d.curvDet T x = inner ℝ (normalHess (d.read f) 0 0 x) (normalHess (d.read f) 1 1 x) -
      ‖normalHess (d.read f) 0 1 x‖ ^ 2 := by
  have h1 : tenMat T d.coord =ᶠ[𝓝 x] inducedMat (d.read f) := by
    filter_upwards [d.coord.open_target.mem_nhds hx] with y hy
    ext i j
    rw [← hT, tenMat_gam hf.1 d.coord_mem hy]
    rfl
  rw [CoordDisk.curvDet, curvLocal_congr h1, h1.eq_of_nhds]
  exact gauss_formula d.coord.open_target (contDiffOn_read hf.1 d.coord_mem)
    (fun y hy => injective_fderiv_read_imm hf d.coord_mem hy) hx

end Metric

/-- A filter of pairs in the open disk with convergent positions and phases. -/
structure IntLim (d : CoordDisk M) (l : Filter (ℝ × M)) (p₀ : M) (θ₀ : ℝ) : Prop where
  le : l ≤ 𝓝[>] (0 : ℝ) ×ˢ 𝓟 d.carrier
  mem : p₀ ∈ d.closedDisk
  lim : Tendsto Prod.snd l (𝓝 p₀)
  phase : Tendsto (fun s : ℝ × M => phase (d.coord s.2 0 / s.1)) l (𝓝 θ₀)

omit [IsManifold (𝓡 2) ∞ M] in
/-- Every ultrafilter of pairs in the open disk has convergent positions and phases. -/
theorem exists_intLim (d : CoordDisk M) (𝒰 : Ultrafilter (ℝ × M))
    (h : (𝒰 : Filter (ℝ × M)) ≤ 𝓝[>] (0 : ℝ) ×ˢ 𝓟 d.carrier) : ∃ p₀ θ₀, IntLim d 𝒰 p₀ θ₀ := by
  obtain ⟨p₀, hp₀, h1⟩ := exists_tendsto_of_compact d.isCompact_closedDisk 𝒰 (g := Prod.snd)
    ((eventually_mem_of_le h).mono fun a ha => d.carrier_subset ha)
  obtain ⟨θ₀, _, h2⟩ := exists_tendsto_of_compact (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)) 𝒰
    (g := fun s : ℝ × M => phase (d.coord s.2 0 / s.1)) (Eventually.of_forall fun s => phase_mem _)
  exact ⟨p₀, θ₀, h, hp₀, h1, h2⟩

section Limit

variable {L : VelocityLoop F d a} {q : ℕ} {f : ℝ → M → E 4} {l : Filter (ℝ × M)} {p₀ : M} {θ₀ : ℝ}

omit [IsManifold (𝓡 2) ∞ M] in
theorem IntLim.source (h : IntLim d l p₀ θ₀) : p₀ ∈ d.coord.source := d.image_subset h.mem

omit [IsManifold (𝓡 2) ∞ M] in
theorem IntLim.eventually_source (h : IntLim d l p₀ θ₀) : ∀ᶠ s in l, s.2 ∈ d.coord.source :=
  (eventually_mem_of_le h.le).mono fun _ hs => d.image_subset (d.carrier_subset hs)

omit [IsManifold (𝓡 2) ∞ M] in
theorem IntLim.tendsto_coord (h : IntLim d l p₀ θ₀) :
    Tendsto (fun s : ℝ × M => d.coord s.2) l (𝓝 (d.coord p₀)) :=
  (d.coord.continuousAt h.source).tendsto.comp h.lim

omit [IsManifold (𝓡 2) ∞ M] in
theorem IntLim.tendsto_fst (h : IntLim d l p₀ θ₀) : Tendsto Prod.fst l (𝓝[>] (0 : ℝ)) :=
  tendsto_fst_of_le h.le

omit [IsManifold (𝓡 2) ∞ M] in
/-- A quantity that differs by a uniformly small error from a periodic function converges. -/
theorem IntLim.tendsto_of_error (h : IntLim d l p₀ θ₀) {A : ℝ → E 2 → E 4} {g : E 2 → ℝ → E 4}
    (hA : TendstoUniformlyOn (fun z x => A z x - g x (x 0 / z)) 0 (𝓝[>] 0) (d.coord '' d.carrier))
    (hper : ∀ p ∈ d.closedDisk, Function.Periodic (g (d.coord p)) (2 * Real.pi)) {v : E 4}
    (hg : Tendsto (fun s : ℝ × M => g (d.coord s.2) (CrossingControl.phase (d.coord s.2 0 / s.1))) l
      (𝓝 v)) : Tendsto (fun s : ℝ × M => A s.1 (d.coord s.2)) l (𝓝 v) := by
  have h1 := (tendsto_zero_of_uniform hA h.tendsto_fst (x := fun s : ℝ × M => d.coord s.2)
    ((eventually_mem_of_le h.le).mono fun s hs => mem_image_of_mem _ hs)).add hg
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_mem_of_le h.le] with s hs
  rw [periodic_phase (hper _ (d.carrier_subset hs)), sub_add_cancel]

omit [IsManifold (𝓡 2) ∞ M] in
theorem IntLim.tendsto_of_continuousOn (h : IntLim d l p₀ θ₀) {g : E 2 → E 4}
    (hg : ContinuousOn g d.coord.target) :
    Tendsto (fun s : ℝ × M => g (d.coord s.2)) l (𝓝 (g (d.coord p₀))) :=
  ((hg.continuousAt (d.coord.open_target.mem_nhds (d.coord.map_source h.source))).tendsto).comp
    h.tendsto_coord

/-- The leading derivatives converge. -/
theorem IntLim.tendsto_derivs (h : IntLim d l p₀ θ₀) (hF : Smooth F) (hf : Realizes F d a L q f) :
    Tendsto (fun s : ℝ × M => pdv 0 (d.read (f s.1)) (d.coord s.2)) l
        (𝓝 (L.lead (d.coord p₀) θ₀)) ∧
      Tendsto (fun s : ℝ × M => pdv 1 (d.read (f s.1)) (d.coord s.2)) l
        (𝓝 (pdv 1 (d.read F) (d.coord p₀))) ∧
      Tendsto (fun s : ℝ × M => pdv 1 (pdv 1 (d.read (f s.1))) (d.coord s.2)) l
        (𝓝 (pdv 1 (pdv 1 (d.read F)) (d.coord p₀))) ∧
      Tendsto (fun s : ℝ × M => pdv 0 (pdv 1 (d.read (f s.1))) (d.coord s.2)) l
        (𝓝 (L.leadY (d.coord p₀) θ₀)) ∧
      Tendsto (fun s : ℝ × M => s.1 • pdv 0 (pdv 0 (d.read (f s.1))) (d.coord s.2)) l
        (𝓝 (deriv (L.along (d.coord p₀)) θ₀)) := by
  have hx₀ := coord_mem_loopDomain L h.mem
  have hjet := fun i => (contDiffOn_pi.1 (contDiffOn_jet hF d) i).continuousOn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact h.tendsto_of_error hf.deriv_x (fun p hp => periodic_lead L (coord_mem_loopDomain L hp))
      (tendsto_lead hF L hx₀ h.tendsto_coord h.phase)
  · exact h.tendsto_of_error (g := fun x _ => pdv 1 (d.read F) x) hf.deriv_y (fun p hp θ => rfl)
      (h.tendsto_of_continuousOn (hjet 1))
  · exact h.tendsto_of_error (g := fun x _ => pdv 1 (pdv 1 (d.read F)) x) hf.deriv_yy
      (fun p hp θ => rfl) (h.tendsto_of_continuousOn (hjet 4))
  · exact h.tendsto_of_error hf.deriv_xy
      (fun p hp => periodic_leadY hF L (coord_mem_loopDomain L hp))
      (tendsto_leadY hF L hx₀ h.tendsto_coord h.phase)
  · exact h.tendsto_of_error (A := fun z x => z • pdv 0 (pdv 0 (d.read (f z))) x)
      (g := fun x => deriv (L.along x)) hf.deriv_xx
      (fun p hp => periodic_deriv_along L (coord_mem_loopDomain L hp))
      (tendsto_deriv_along hF L hx₀ h.tendsto_coord h.phase)

variable [T2Space M] (hF : Imm F) (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) (h0 : ∀ p ∉ d.carrier, a p = 0)

include hF ha h0 in
/-- The limits of the leading derivatives are independent. -/
theorem IntLim.gramDet_pos [l.NeBot] (h : IntLim d l p₀ θ₀) (hf : Realizes F d a L q f) :
    0 < gramDet (L.lead (d.coord p₀) θ₀) (pdv 1 (d.read F) (d.coord p₀)) := by
  obtain ⟨h1, h2, -⟩ := h.tendsto_derivs hF.1 hf
  have hx₀ := d.coord.map_source h.source
  have hdet := det_plus_pos hF ha h0 hx₀
  have hS := isSmoothSym_plus hF.1 ha h0
  have hc : ContinuousOn (fun x => (tenMat (plusMetric F d a) d.coord x).det) d.coord.target := by
    simp only [Matrix.det_fin_two]
    have hij := fun i j => (hS.2 d.coord d.coord_mem i j).continuousOn
    exact ((hij 0 0).mul (hij 1 1)).sub ((hij 0 1).mul (hij 1 0))
  have h3 : Tendsto (fun s : ℝ × M => (tenMat (plusMetric F d a) d.coord (d.coord s.2)).det) l
      (𝓝 (tenMat (plusMetric F d a) d.coord (d.coord p₀)).det) :=
    ((hc.continuousAt (d.coord.open_target.mem_nhds hx₀)).tendsto).comp h.tendsto_coord
  rw [tendsto_nhds_unique (tendsto_gramDet h1 h2) (h3.congr' ?_)]
  · exact hdet
  · filter_upwards [h.tendsto_fst.eventually hf.imm, h.tendsto_fst.eventually hf.metric,
      h.eventually_source] with s hs1 hs2 hs3
    have hx := d.coord.map_source hs3
    rw [plusMetric, ← hs2, Matrix.det_fin_two, tenMat_gam hs1.1 d.coord_mem hx,
      tenMat_gam hs1.1 d.coord_mem hx, tenMat_gam hs1.1 d.coord_mem hx,
      tenMat_gam hs1.1 d.coord_mem hx, gramDet]
    simp only [CoordDisk.read]
    rw [real_inner_comm (pdv 0 (f s.1 ∘ d.coord.symm) (d.coord s.2))
      (pdv 1 (f s.1 ∘ d.coord.symm) (d.coord s.2))]

include hF ha h0 in
/-- The coefficients of the second form converge to the normal data of the loop. -/
theorem IntLim.frameLim [l.NeBot] (h : IntLim d l p₀ θ₀) (hf : Realizes F d a L q f)
    (hpure : L.pureVec (d.coord p₀) θ₀ ≠ 0) :
    FrameLim l Prod.fst (fun s => hessAt (f s.1) d 0 0 s.2) (fun s => hessAt (f s.1) d 0 1 s.2)
      (fun s => hessAt (f s.1) d 1 1 s.2) (mixedVec L (d.coord p₀) θ₀) (L.pureVec (d.coord p₀) θ₀)
      (deriv (L.along (d.coord p₀)) θ₀) (d.curvDet (plusMetric F d a) (d.coord p₀)) := by
  have hgr := (h.gramDet_pos hF ha h0 hf).ne'
  obtain ⟨hX, hY, hYY, hXY, hXX⟩ := h.tendsto_derivs hF.1 hf
  have hx₀ := coord_mem_loopDomain L h.mem
  have hproj : ∀ i j, ∀ᶠ s in l, nproj (pdv 0 (d.read (f s.1)) (d.coord s.2))
      (pdv 1 (d.read (f s.1)) (d.coord s.2)) (pdv i (pdv j (d.read (f s.1))) (d.coord s.2)) =
      hessAt (f s.1) d i j s.2 := fun i j => by
    filter_upwards [h.tendsto_fst.eventually hf.imm, h.eventually_source] with s hs1 hs3
    have hx := d.coord.map_source hs3
    exact (normalHess_eq_nproj (contDiffAt_read hs1.1 d.coord_mem hx)
      (injective_fderiv_read_imm hs1 d.coord_mem hx) i j).symm
  have hVX := inner_lead_deriv hF.1 L hx₀ θ₀
  have hVY := inner_deriv_Y hF.1 L hx₀ θ₀
  have hVC := inner_deriv_YY hF.1 L hx₀ θ₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpure, ?_⟩
  · exact h.tendsto_fst.eventually self_mem_nhdsWithin
  · exact h.tendsto_fst.mono_right nhdsWithin_le_nhds
  · have h1 := tendsto_nproj hgr hX hY hXX
    rw [nproj_eq_self hVX hVY] at h1
    refine h1.congr' ?_
    filter_upwards [hproj 0 0] with s hs
    rw [nproj_smul, hs]
  · exact (tendsto_nproj hgr hX hY hXY).congr' (hproj 0 1)
  · rw [pureVec_eq L hgr]
    exact (tendsto_nproj hgr hX hY hYY).congr' (hproj 1 1)
  · rw [pureVec_eq L hgr, real_inner_comm, inner_sub_nproj hVX hVY, hVC]
  · have h1 : Tendsto (fun s : ℝ × M => d.curvDet (plusMetric F d a) (d.coord s.2)) l
        (𝓝 (d.curvDet (plusMetric F d a) (d.coord p₀))) :=
      (((continuousOn_curvDet hF ha h0).continuousAt (d.coord.open_target.mem_nhds
        (d.coord.map_source h.source))).tendsto).comp h.tendsto_coord
    refine h1.congr' ?_
    filter_upwards [h.tendsto_fst.eventually hf.imm, h.tendsto_fst.eventually hf.metric,
      h.eventually_source] with s hs1 hs2 hs3
    exact curvDet_eq_gauss hs1 hs2 (d.coord.map_source hs3)

end Limit

end SurfaceEmbedding.CrossingControl
