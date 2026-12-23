-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CrossingControl.Frames
public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Asymptotics

@[expose] public section

/-!
# Continuity of the data of a velocity loop

The leading derivative of a velocity loop, its transverse derivative and its phase derivative are
continuous and periodic near the closed disk. The phase derivative is orthogonal to the leading
derivatives and to `F_yy`.
-/

namespace SurfaceEmbedding.CrossingControl

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F : M → E 4} {d : CoordDisk M}
  {a : M → ℝ}

/-- The points of the chart whose 2-jet lies in the domain of the loop. -/
def loopDomain (L : VelocityLoop F d a) : Set (E 2) :=
  {x ∈ d.coord.target | (x, jet (d.read F) x) ∈ L.N}

theorem contDiffOn_jet (hF : Smooth F) (d : CoordDisk M) :
    ContDiffOn ℝ ∞ (jet (d.read F)) d.coord.target := by
  have hU := d.coord.open_target
  have h0 : ContDiffOn ℝ ∞ (d.read F) d.coord.target := contDiffOn_read hF d.coord_mem
  have h1 := fun i => Oblique.contDiffOn_pdv hU h0 i
  have h2 := fun i j => Oblique.contDiffOn_pdv hU (h1 j) i
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · exact h1 0
  · exact h1 1
  · exact h2 0 0
  · exact h2 0 1
  · exact h2 1 1

theorem continuousOn_fderiv_prod {g : E 2 × ℝ → E 4} {U : Set (E 2)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ univ)) (v : E 2 × ℝ) :
    ContinuousOn (fun q => fderiv ℝ g q v) (U ×ˢ univ) :=
  (hg.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).clm_apply continuousOn_const

/-- Position and phase converge. -/
theorem tendsto_of_continuousOn {α : Type*} {l : Filter α} {g : E 2 × ℝ → E 4} {U : Set (E 2)}
    (hU : IsOpen U) (hg : ContinuousOn g (U ×ˢ univ)) {x : E 2} (hx : x ∈ U) {θ : ℝ} {x' : α → E 2} {t : α → ℝ}
    (h1 : Tendsto x' l (𝓝 x)) (h2 : Tendsto t l (𝓝 θ)) :
    Tendsto (fun s => g (x' s, t s)) l (𝓝 (g (x, θ))) :=
  ((hg.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)).tendsto).comp
    (h1.prodMk_nhds h2)

section Domain

variable (hF : Smooth F) (L : VelocityLoop F d a)

theorem coord_mem_loopDomain {p : M} (hp : p ∈ d.closedDisk) : d.coord p ∈ loopDomain L :=
  ⟨d.coord.map_source (d.image_subset hp), L.jet_mem p hp⟩

theorem loopMean_eq {j : PosJet} (hj : j ∈ L.N) :
    loopMean j = nproj (j.2 1) (j.2 4) (j.2 0) :=
  starProjection_eq_nproj (gramDet_pos (L.independent j hj)).ne' _

include hF

theorem isOpen_loopDomain : IsOpen (loopDomain L) :=
  (continuousOn_id.prodMk (contDiffOn_jet hF d).continuousOn).isOpen_inter_preimage
    d.coord.open_target L.isOpen_N

/-- The loop along `F` as a function of position and phase. -/
theorem contDiffOn_along :
    ContDiffOn ℝ ∞ (fun q : E 2 × ℝ => L.along q.1 q.2) (loopDomain L ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : E 2 × ℝ => (((q.1, jet (d.read F) q.1), q.2) : PosJet × ℝ))
      (loopDomain L ×ˢ univ) :=
    (contDiff_fst.contDiffOn.prodMk ((contDiffOn_jet hF d).comp contDiff_fst.contDiffOn
      fun q hq => hq.1.1)).prodMk contDiff_snd.contDiffOn
  exact L.smooth.comp h1 fun q hq => ⟨hq.1.2, mem_univ _⟩

theorem contDiffOn_mean :
    ContDiffOn ℝ ∞ (fun x => loopMean (x, jet (d.read F) x)) (loopDomain L) := by
  have ho := isOpen_loopDomain hF L
  have hj : ∀ i, ContDiffOn ℝ ∞ (fun x => jet (d.read F) x i) (loopDomain L) := fun i =>
    (contDiffOn_pi.1 (contDiffOn_jet hF d) i).mono fun x hx => hx.1
  have h1 : ContDiffOn ℝ ∞ (fun x => nproj (jet (d.read F) x 1) (jet (d.read F) x 4)
      (jet (d.read F) x 0)) (loopDomain L) := fun x hx =>
    (contDiffAt_nproj (f := fun x => jet (d.read F) x 1) (g := fun x => jet (d.read F) x 4)
      (k := fun x => jet (d.read F) x 0) (gramDet_pos (L.independent _ hx.2)).ne'
      ((hj 1).contDiffAt (ho.mem_nhds hx))
      ((hj 4).contDiffAt (ho.mem_nhds hx))
      ((hj 0).contDiffAt (ho.mem_nhds hx))).contDiffWithinAt
  exact h1.congr fun x hx => loopMean_eq L hx.2

theorem contDiffOn_lead :
    ContDiffOn ℝ ∞ (fun q : E 2 × ℝ => L.lead q.1 q.2) (loopDomain L ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun x => pdv 0 (d.read F) x) (loopDomain L) :=
    (contDiffOn_pi.1 (contDiffOn_jet hF d) 0).mono fun x hx => hx.1
  exact ((h1.sub (contDiffOn_mean hF L)).comp contDiff_fst.contDiffOn fun q hq => hq.1).add
    (contDiffOn_along hF L)

variable {x : E 2}

theorem hasFDerivAt_lead (hx : x ∈ loopDomain L) (θ : ℝ) :
    HasFDerivAt (fun q : E 2 × ℝ => L.lead q.1 q.2)
      (fderiv ℝ (fun q : E 2 × ℝ => L.lead q.1 q.2) (x, θ)) (x, θ) :=
  (((contDiffOn_lead hF L).contDiffAt (((isOpen_loopDomain hF L).prod isOpen_univ).mem_nhds
    ⟨hx, mem_univ _⟩)).differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_along (hx : x ∈ loopDomain L) (θ : ℝ) :
    HasFDerivAt (fun q : E 2 × ℝ => L.along q.1 q.2)
      (fderiv ℝ (fun q : E 2 × ℝ => L.along q.1 q.2) (x, θ)) (x, θ) :=
  (((contDiffOn_along hF L).contDiffAt (((isOpen_loopDomain hF L).prod isOpen_univ).mem_nhds
    ⟨hx, mem_univ _⟩)).differentiableAt (by simp)).hasFDerivAt

theorem leadY_eq (hx : x ∈ loopDomain L) (θ : ℝ) :
    L.leadY x θ = fderiv ℝ (fun q : E 2 × ℝ => L.lead q.1 q.2) (x, θ) (e 1, 0) := by
  have h1 : HasFDerivAt (fun y : E 2 => ((y, θ) : E 2 × ℝ))
      ((ContinuousLinearMap.id ℝ (E 2)).prod 0) x := (hasFDerivAt_id x).prodMk (hasFDerivAt_const θ x)
  have h2 := (hasFDerivAt_lead hF L hx θ).comp x h1
  rw [VelocityLoop.leadY, pdv]
  exact congrArg (fun T => T (e 1)) h2.fderiv

theorem hasDerivAt_along (hx : x ∈ loopDomain L) (θ : ℝ) :
    HasDerivAt (L.along x) (fderiv ℝ (fun q : E 2 × ℝ => L.along q.1 q.2) (x, θ) (0, 1)) θ := by
  have h1 : HasDerivAt (fun t : ℝ => ((x, t) : E 2 × ℝ)) (0, 1) θ :=
    (hasDerivAt_const θ x).prodMk (hasDerivAt_id θ)
  exact (hasFDerivAt_along hF L hx θ).comp_hasDerivAt θ h1

variable {α : Type*} {l : Filter α} {x' : α → E 2} {t : α → ℝ} {θ : ℝ}

theorem tendsto_lead (hx : x ∈ loopDomain L) (h1 : Tendsto x' l (𝓝 x)) (h2 : Tendsto t l (𝓝 θ)) :
    Tendsto (fun s => L.lead (x' s) (t s)) l (𝓝 (L.lead x θ)) :=
  tendsto_of_continuousOn (isOpen_loopDomain hF L) (contDiffOn_lead hF L).continuousOn hx h1 h2

theorem tendsto_leadY (hx : x ∈ loopDomain L) (h1 : Tendsto x' l (𝓝 x)) (h2 : Tendsto t l (𝓝 θ)) :
    Tendsto (fun s => L.leadY (x' s) (t s)) l (𝓝 (L.leadY x θ)) := by
  have ho := isOpen_loopDomain hF L
  have h3 := tendsto_of_continuousOn ho (continuousOn_fderiv_prod ho (contDiffOn_lead hF L) (e 1, 0))
    hx h1 h2
  rw [leadY_eq hF L hx]
  refine h3.congr' ?_
  filter_upwards [h1.eventually (ho.mem_nhds hx)] with s hs using (leadY_eq hF L hs _).symm

theorem tendsto_deriv_along (hx : x ∈ loopDomain L) (h1 : Tendsto x' l (𝓝 x))
    (h2 : Tendsto t l (𝓝 θ)) :
    Tendsto (fun s => deriv (L.along (x' s)) (t s)) l (𝓝 (deriv (L.along x) θ)) := by
  have ho := isOpen_loopDomain hF L
  have h3 := tendsto_of_continuousOn ho (continuousOn_fderiv_prod ho (contDiffOn_along hF L) (0, 1))
    hx h1 h2
  rw [(hasDerivAt_along hF L hx θ).deriv]
  refine h3.congr' ?_
  filter_upwards [h1.eventually (ho.mem_nhds hx)] with s hs
    using (hasDerivAt_along hF L hs _).deriv.symm

end Domain

section Periodic

variable (hF : Smooth F) (L : VelocityLoop F d a) {x : E 2}

theorem periodic_along (hx : x ∈ loopDomain L) : Function.Periodic (L.along x) (2 * Real.pi) :=
  L.periodic _ hx.2

theorem periodic_lead (hx : x ∈ loopDomain L) : Function.Periodic (L.lead x) (2 * Real.pi) :=
  fun θ => congrArg (_ + ·) (periodic_along L hx θ)

include hF in
theorem periodic_leadY (hx : x ∈ loopDomain L) : Function.Periodic (L.leadY x) (2 * Real.pi) := by
  intro θ
  refine pdv_congr ?_ 1
  filter_upwards [(isOpen_loopDomain hF L).mem_nhds hx] with y hy using periodic_lead L hy θ

theorem periodic_deriv_along (hx : x ∈ loopDomain L) :
    Function.Periodic (deriv (L.along x)) (2 * Real.pi) := by
  intro θ
  rw [← deriv_comp_add_const]
  exact congrArg (fun g => deriv g θ) (funext (periodic_along L hx))

/-- The phase reduced to a compact interval. -/
noncomputable def phase (θ : ℝ) : ℝ := toIcoMod Real.two_pi_pos 0 θ

theorem phase_mem (θ : ℝ) : phase θ ∈ Icc 0 (2 * Real.pi) := by
  have h := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
  rw [zero_add] at h
  exact Ico_subset_Icc_self h

theorem periodic_phase {β : Type*} {g : ℝ → β} (hg : Function.Periodic g (2 * Real.pi)) (θ : ℝ) :
    g (phase θ) = g θ := by
  rw [phase, toIcoMod]
  exact hg.sub_zsmul_eq _

end Periodic

section Orthogonal

variable (hF : Smooth F) (L : VelocityLoop F d a) {x : E 2}

include hF in
theorem deriv_along_mem (hx : x ∈ loopDomain L) (θ : ℝ) :
    deriv (L.along x) θ ∈ loopPlane (x, jet (d.read F) x) := by
  have h1 := (hasDerivAt_along hF L hx θ).differentiableAt.hasDerivAt
  have h2 : ∀ w : E 4, (∀ t, inner ℝ w (L.along x t) = 0) → inner ℝ w (deriv (L.along x) θ) = 0 := by
    intro w hw
    have h3 := (hasDerivAt_const θ w).inner ℝ h1
    simp only [inner_zero_left, add_zero] at h3
    have h4 : (fun t => inner ℝ w (L.along x t)) = fun _ => (0 : ℝ) := funext hw
    rw [h4] at h3
    exact h3.unique (hasDerivAt_const θ (0 : ℝ))
  rw [Oblique.mem_loopPlane]
  exact ⟨h2 _ fun t => (Oblique.mem_loopPlane.1 (L.mem_plane _ hx.2 t)).1,
    h2 _ fun t => (Oblique.mem_loopPlane.1 (L.mem_plane _ hx.2 t)).2⟩

include hF in
/-- The phase derivative is orthogonal to the leading `x`-derivative. -/
theorem inner_lead_deriv (hx : x ∈ loopDomain L) (θ : ℝ) :
    inner ℝ (L.lead x θ) (deriv (L.along x) θ) = 0 := by
  have h1 := (hasDerivAt_along hF L hx θ).differentiableAt.hasDerivAt
  have h2 : inner ℝ (L.along x θ) (deriv (L.along x) θ) = 0 := by
    have h3 := h1.inner ℝ h1
    have h4 : (fun t => inner ℝ (L.along x t) (L.along x t)) = fun _ =>
        ‖loopMean (x, jet (d.read F) x)‖ ^ 2 + a (d.coord.symm x) ^ 2 := by
      funext t
      rw [real_inner_self_eq_norm_sq]
      exact L.norm_sq _ hx.2 t
    rw [h4] at h3
    have h5 := h3.unique (hasDerivAt_const θ _)
    rw [real_inner_comm (L.along x θ) (deriv (L.along x) θ)] at h5
    linarith
  have h6 : inner ℝ (pdv 0 (d.read F) x - loopMean (x, jet (d.read F) x)) (deriv (L.along x) θ) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (deriv_along_mem hF L hx θ)
      (Submodule.sub_starProjection_mem_orthogonal _)
  rw [VelocityLoop.lead, inner_add_left, h6, h2, add_zero]

include hF in
theorem inner_deriv_Y (hx : x ∈ loopDomain L) (θ : ℝ) :
    inner ℝ (pdv 1 (d.read F) x) (deriv (L.along x) θ) = 0 :=
  (Oblique.mem_loopPlane.1 (deriv_along_mem hF L hx θ)).1

include hF in
theorem inner_deriv_YY (hx : x ∈ loopDomain L) (θ : ℝ) :
    inner ℝ (pdv 1 (pdv 1 (d.read F)) x) (deriv (L.along x) θ) = 0 :=
  (Oblique.mem_loopPlane.1 (deriv_along_mem hF L hx θ)).2

end Orthogonal

section NormalData

variable (L : VelocityLoop F d a) {x : E 2} {θ : ℝ}

/-- The part of `X_y` orthogonal to `X` and `Y`. -/
noncomputable def mixedVec (L : VelocityLoop F d a) (x : E 2) (θ : ℝ) : E 4 :=
  nproj (L.lead x θ) (pdv 1 (d.read F) x) (L.leadY x θ)

variable (h : gramDet (L.lead x θ) (pdv 1 (d.read F) x) ≠ 0)

include h in
theorem pureVec_eq : L.pureVec x θ =
    nproj (L.lead x θ) (pdv 1 (d.read F) x) (pdv 1 (pdv 1 (d.read F)) x) :=
  starProjection_eq_nproj h _

theorem inner_sub_nproj {X Y w v : E 4} (h1 : inner ℝ X v = 0) (h2 : inner ℝ Y v = 0) :
    inner ℝ (nproj X Y w) v = inner ℝ w v := by
  rw [nproj, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2]
  ring

theorem exists_nproj_add (X Y w : E 4) : ∃ s t : ℝ, w = s • X + t • Y + nproj X Y w :=
  ⟨(inner ℝ Y Y * inner ℝ X w - inner ℝ X Y * inner ℝ Y w) / gramDet X Y,
    (inner ℝ X X * inner ℝ Y w - inner ℝ X Y * inner ℝ X w) / gramDet X Y, by rw [nproj]; abel⟩

include h in
theorem inner_mixedVec : inner ℝ (mixedVec L x θ) (L.pureVec x θ) =
    L.mixedPure x θ * ‖L.pureVec x θ‖ := by
  rw [mixedVec, inner_sub_nproj, VelocityLoop.mixedPure, real_inner_smul_right]
  · by_cases h0 : ‖L.pureVec x θ‖ = 0
    · simp [norm_eq_zero.1 h0]
    · field_simp
  · rw [pureVec_eq L h]
    exact inner_left_nproj h _
  · rw [pureVec_eq L h]
    exact inner_right_nproj h _

include h in
/-- The length of the mixed vector in terms of the two mixed numbers. -/
theorem norm_mixedVec_sq (hpos : L.pureVec x θ ≠ 0) :
    ‖mixedVec L x θ‖ ^ 2 = L.mixedPure x θ ^ 2 + L.mixedCross x θ ^ 2 := by
  have hn : ‖L.pureVec x θ‖ ≠ 0 := norm_ne_zero_iff.mpr hpos
  have h1 := inner_mixedVec L h
  have hX : inner ℝ (L.lead x θ) (L.pureVec x θ) = 0 := by
    rw [pureVec_eq L h]
    exact inner_left_nproj h _
  have hY : inner ℝ (pdv 1 (d.read F) x) (L.pureVec x θ) = 0 := by
    rw [pureVec_eq L h]
    exact inner_right_nproj h _
  have hX' : inner ℝ (L.lead x θ) (mixedVec L x θ) = 0 := inner_left_nproj h _
  have hY' : inner ℝ (pdv 1 (d.read F) x) (mixedVec L x θ) = 0 := inner_right_nproj h _
  set A := L.pureVec x θ with hA
  set Z := mixedVec L x θ with hZ
  set D := L.mixedPure x θ
  set X := L.lead x θ
  set Y := pdv 1 (d.read F) x
  set C := pdv 1 (pdv 1 (d.read F)) x
  have hCspan : ∃ s t : ℝ, C = s • X + t • Y + A := by
    rw [hA, pureVec_eq L h]
    exact exists_nproj_add X Y C
  obtain ⟨s, t, hC⟩ := hCspan
  have hWspan : ∃ s' t' : ℝ, L.leadY x θ = s' • X + t' • Y + Z  :=
    exists_nproj_add X Y _
  obtain ⟨s', t', hW⟩ := hWspan
  have h2 : (Submodule.span ℝ {X, Y, C})ᗮ.starProjection (L.leadY x θ) = Z - (D / ‖A‖) • A := by
    refine Submodule.eq_starProjection_of_mem_orthogonal'
      (z := s' • X + t' • Y + (D / ‖A‖) • A) ?_ ?_ ?_
    · rw [Submodule.mem_orthogonal]
      intro v hv
      obtain ⟨r₁, r₂, r₃, rfl⟩ := Submodule.mem_span_triple.mp hv
      have h3 : inner ℝ A (Z - (D / ‖A‖) • A) = 0 := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_comm, h1, real_inner_self_eq_norm_sq]
        field_simp
        ring
      have h4 : inner ℝ X (Z - (D / ‖A‖) • A) = 0 := by
        rw [inner_sub_right, real_inner_smul_right, hX, hX']
        ring
      have h5 : inner ℝ Y (Z - (D / ‖A‖) • A) = 0 := by
        rw [inner_sub_right, real_inner_smul_right, hY, hY']
        ring
      rw [hC]
      simp only [inner_add_left, real_inner_smul_left, h3, h4, h5]
      ring
    · rw [Submodule.orthogonal_orthogonal]
      refine Submodule.mem_span_triple.mpr ⟨s' - D / ‖A‖ * s, t' - D / ‖A‖ * t, D / ‖A‖, ?_⟩
      rw [hC]
      module
    · rw [hW]
      abel
  have h6 : L.mixedCross x θ = ‖Z - (D / ‖A‖) • A‖ := congrArg norm h2
  rw [h6, norm_sub_sq_real, real_inner_smul_right, h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

end NormalData

end SurfaceEmbedding.CrossingControl
