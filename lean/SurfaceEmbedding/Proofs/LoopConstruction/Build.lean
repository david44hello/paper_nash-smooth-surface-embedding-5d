-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LoopConstruction.Family
public import SurfaceEmbedding.Proofs.LoopConstruction.Bounds
public import SurfaceEmbedding.Proofs.LoopConstruction.NormalData

@[expose] public section

/-!
# The velocity loop for a given angle function

The planar loops are placed in the planes `span(G_y, G_yy)ᗮ` with the frame that starts with the
projection of the normal field.
-/

namespace SurfaceEmbedding.LoopConstruction

open Set Topology Filter Manifold
open scoped ContDiff Manifold Real

section Frame

/-- The jets for which the frame is defined. -/
def frameSet (O : Set (E 2)) (ν : E 2 → E 4) : Set PosJet :=
  {j | j.1 ∈ O ∧ 0 < gram2 (j.2 1) (j.2 4) ∧ perp2 (j.2 1) (j.2 4) (ν j.1) ≠ 0}

/-- The first vector of the frame at a jet. -/
noncomputable def ax₁ (ν : E 2 → E 4) (j : PosJet) : E 4 := fr₁ (j.2 1) (j.2 4) (ν j.1)

/-- The second vector of the frame at a jet. -/
noncomputable def ax₂ (ν : E 2 → E 4) (j : PosJet) : E 4 := fr₂ (j.2 1) (j.2 4) (ν j.1)

/-- The coordinates of the mean velocity in the frame. -/
noncomputable def zet (ν : E 2 → E 4) (j : PosJet) : ℂ := coor (ax₁ ν j) (ax₂ ν j) (loopMean j)

variable {O : Set (E 2)} {ν : E 2 → E 4} {j : PosJet}

theorem contDiffAt_frame (hO : IsOpen O) (hν : ContDiffOn ℝ ∞ ν O) (hj : j ∈ frameSet O ν) :
    ContDiffAt ℝ ∞ (ax₁ ν) j ∧ ContDiffAt ℝ ∞ (ax₂ ν) j ∧ ContDiffAt ℝ ∞ (zet ν) j := by
  have h1 : ContDiffAt ℝ ∞ (fun j : PosJet => ν j.1) j :=
    (hν.contDiffAt (hO.mem_nhds hj.1)).comp j contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun j : PosJet => j.2 1) j := by fun_prop
  have h3 : ContDiffAt ℝ ∞ (fun j : PosJet => j.2 4) j := by fun_prop
  have h4 : ContDiffAt ℝ ∞ (ax₁ ν) j := contDiffAt_fr₁ h2 h3 h1 hj.2.1.ne' hj.2.2
  have h5 : ContDiffAt ℝ ∞ (ax₂ ν) j := contDiffAt_fr₂ h2 h3 h1 hj.2.1 hj.2.2
  exact ⟨h4, h5, contDiffAt_coor h4 h5 (contDiffAt_loopMean hj.2.1.ne')⟩

theorem eventually_mem_frameSet (hO : IsOpen O) (hν : ContDiffOn ℝ ∞ ν O) (hj : j ∈ frameSet O ν) :
    ∀ᶠ k in 𝓝 j, k ∈ frameSet O ν := by
  have h1 : ContDiffAt ℝ ∞ (fun j : PosJet => ν j.1) j :=
    (hν.contDiffAt (hO.mem_nhds hj.1)).comp j contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun j : PosJet => gram2 (j.2 1) (j.2 4)) j :=
    contDiffAt_gram2 (by fun_prop) (by fun_prop)
  exact (continuousAt_fst.eventually (hO.mem_nhds hj.1)).and
    ((h2.continuousAt.eventually (lt_mem_nhds hj.2.1)).and
      ((contDiffAt_perp2_jet hj.2.1.ne' h1).continuousAt.eventually_ne hj.2.2))

theorem frame_orthonormal (hj : j ∈ frameSet O ν) : inner ℝ (ax₁ ν j) (ax₁ ν j) = (1 : ℝ) ∧
    inner ℝ (ax₂ ν j) (ax₂ ν j) = (1 : ℝ) ∧ inner ℝ (ax₁ ν j) (ax₂ ν j) = (0 : ℝ) :=
  ⟨fr₁_self hj.2.2, fr₂_self hj.2.1 hj.2.2, inner_fr₂.2.2⟩

theorem norm_emb_frame (hj : j ∈ frameSet O ν) (z : ℂ) : ‖emb (ax₁ ν j) (ax₂ ν j) z‖ = ‖z‖ :=
  norm_emb (frame_orthonormal hj).1 (frame_orthonormal hj).2.1 (frame_orthonormal hj).2.2 z

theorem emb_mem_plane (hj : j ∈ frameSet O ν) (z : ℂ) : emb (ax₁ ν j) (ax₂ ν j) z ∈ loopPlane j := by
  have h1 := inner_fr₁ (m := ν j.1) hj.2.1.ne'
  have h2 := inner_fr₂ (a := j.2 1) (b := j.2 4) (m := ν j.1)
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_span_pair_orthogonal.2 h1))
    (Submodule.smul_mem _ _ (mem_span_pair_orthogonal.2 ⟨h2.1, h2.2.1⟩))

theorem emb_zet (hj : j ∈ frameSet O ν) : emb (ax₁ ν j) (ax₂ ν j) (zet ν j) = loopMean j :=
  emb_coor hj.2.1 hj.2.2 (Submodule.starProjection_apply_mem _ _)

theorem norm_zet (hj : j ∈ frameSet O ν) : ‖zet ν j‖ = ‖loopMean j‖ := by
  rw [← norm_emb_frame hj, emb_zet hj]

theorem rad_zet (hj : j ∈ frameSet O ν) (α h : ℝ) :
    rad (zet ν j, α, h) ^ 2 = ‖loopMean j‖ ^ 2 + α ^ 2 := by
  rw [rad_sq, ← norm_zet hj, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- The linear map with values `emb e₁ e₂ z`. -/
noncomputable def embL (e₁ e₂ : E 4) : ℂ →L[ℝ] E 4 :=
  Complex.reCLM.smulRight e₁ + Complex.imCLM.smulRight e₂

theorem embL_apply (e₁ e₂ : E 4) (z : ℂ) : embL e₁ e₂ z = emb e₁ e₂ z := rfl

end Frame

section Loop

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The data of a loop: a unit normal in the coordinates of the disk and an angle function that vanishes
off the disk. -/
structure LoopData (F : M → E 4) (d : CoordDisk M) (a : M → ℝ) (O : Set (E 2)) (ν : E 2 → E 4)
    (h : E 2 → ℝ) : Prop where
  isOpen : IsOpen O
  subset : O ⊆ d.coord.target
  smooth_ν : ContDiffOn ℝ ∞ ν O
  smooth_a : ContDiffOn ℝ ∞ (amp d a) d.coord.target
  smooth_h : ContDiff ℝ ∞ h
  zero_a : ∀ x, d.coord.symm x ∉ d.carrier → amp d a x = 0
  mem : ∀ p ∈ d.closedDisk, posJet (d.read F) (d.coord p) ∈ frameSet O ν ∧
    (zet ν (posJet (d.read F) (d.coord p)), amp d a (d.coord p), h (d.coord p)) ∈ dom

variable {F : M → E 4} {d : CoordDisk M} {a : M → ℝ} {O : Set (E 2)} {ν : E 2 → E 4} {h : E 2 → ℝ}
  {𝒱 : Par → ℝ → ℂ}

/-- The parameters of the planar loop at a jet. -/
noncomputable def par (d : CoordDisk M) (a : M → ℝ) (ν : E 2 → E 4) (h : E 2 → ℝ) (j : PosJet) : Par :=
  (zet ν j, amp d a j.1, h j.1)

/-- The domain of the loop. -/
def loopN (d : CoordDisk M) (a : M → ℝ) (O : Set (E 2)) (ν : E 2 → E 4) (h : E 2 → ℝ) : Set PosJet :=
  {j | j ∈ frameSet O ν ∧ par d a ν h j ∈ dom}

/-- The loop in space. -/
noncomputable def loopV (𝒱 : Par → ℝ → ℂ) (d : CoordDisk M) (a : M → ℝ) (ν : E 2 → E 4) (h : E 2 → ℝ)
    (j : PosJet) (θ : ℝ) : E 4 :=
  emb (ax₁ ν j) (ax₂ ν j) (𝒱 (par d a ν h j) θ)

theorem LoopData.contDiffAt_par (D : LoopData F d a O ν h) {j : PosJet} (hj : j ∈ frameSet O ν) :
    ContDiffAt ℝ ∞ (par d a ν h) j :=
  (contDiffAt_frame D.isOpen D.smooth_ν hj).2.2.prodMk
    (((D.smooth_a.contDiffAt (d.coord.open_target.mem_nhds (D.subset hj.1))).comp j
      contDiffAt_fst).prodMk (D.smooth_h.contDiffAt.comp j contDiffAt_fst))

theorem LoopData.isOpen_loopN (D : LoopData F d a O ν h) : IsOpen (loopN d a O ν h) := by
  rw [isOpen_iff_eventually]
  intro j hj
  exact (eventually_mem_frameSet D.isOpen D.smooth_ν hj.1).and
    ((D.contDiffAt_par hj.1).continuousAt.eventually (isOpen_dom.mem_nhds hj.2))

theorem IsLoopFamily.continuous (h𝒱 : IsLoopFamily 𝒱) {p : Par} (hp : p ∈ dom) : Continuous (𝒱 p) := by
  refine continuous_iff_continuousAt.2 fun θ => ?_
  exact ContinuousAt.comp (g := fun q : Par × ℝ => 𝒱 q.1 q.2) (f := fun θ => (p, θ))
    (h𝒱.smooth.contDiffAt ((isOpen_dom.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)).continuousAt
    (by fun_prop)

theorem IsLoopFamily.contDiffAt (h𝒱 : IsLoopFamily 𝒱) {p : Par} (hp : p ∈ dom) (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun q : Par × ℝ => 𝒱 q.1 q.2) (p, θ) :=
  h𝒱.smooth.contDiffAt ((isOpen_dom.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)

/-- The velocity loop. -/
noncomputable def mkLoop (h𝒱 : IsLoopFamily 𝒱) (D : LoopData F d a O ν h) : VelocityLoop F d a where
  N := loopN d a O ν h
  isOpen_N := D.isOpen_loopN
  N_subset := fun _ hj => D.subset hj.1.1
  jet_mem := D.mem
  V := loopV 𝒱 d a ν h
  smooth := by
    rintro ⟨j, θ⟩ ⟨hj, -⟩
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨h1, h2, -⟩ := contDiffAt_frame D.isOpen D.smooth_ν hj.1
    refine contDiffAt_emb (h1.comp (j, θ) contDiffAt_fst) (h2.comp (j, θ) contDiffAt_fst) ?_
    exact ContDiffAt.comp (g := fun q : Par × ℝ => 𝒱 q.1 q.2)
      (f := fun q : PosJet × ℝ => (par d a ν h q.1, q.2)) (j, θ) (h𝒱.contDiffAt hj.2 θ)
      (((D.contDiffAt_par hj.1).comp (j, θ) contDiffAt_fst).prodMk contDiffAt_snd)
  periodic := fun j hj θ => congrArg (emb _ _) (h𝒱.periodic _ hj.2 θ)
  independent := fun _ hj => linearIndependent_of_gram2 hj.1.2.1.ne'
  radius_pos := fun j hj => by
    have h1 := rad_zet hj.1 (amp d a j.1) (h j.1)
    have h2 : 0 < rad (zet ν j, amp d a j.1, h j.1) := hj.2.1
    have h3 : 0 < rad (zet ν j, amp d a j.1, h j.1) ^ 2 := by positivity
    rw [h1] at h3
    exact h3
  mem_plane := fun _ hj _ => emb_mem_plane hj.1 _
  norm_sq := fun j hj θ => by
    refine Eq.trans ?_ (rad_zet hj.1 (amp d a j.1) (h j.1))
    exact congrArg (· ^ 2) ((norm_emb_frame hj.1 _).trans (h𝒱.norm_eq _ hj.2 θ))
  average := fun j hj => by
    have h1 := (embL (ax₁ ν j) (ax₂ ν j)).intervalIntegral_comp_comm (a := 0) (b := 2 * π)
      ((h𝒱.continuous hj.2).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * π))
    have h2 := h𝒱.average _ hj.2
    have h3 : ∫ θ in (0 : ℝ)..(2 * π), loopV 𝒱 d a ν h j θ = (2 * π : ℝ) • loopMean j := by
      refine h1.trans ?_
      rw [h2, map_smul, embL_apply]
      exact congrArg _ (emb_zet hj.1)
    rw [h3, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  eq_mean := fun j hj hp θ => by
    have h1 : 𝒱 (par d a ν h j) θ = zet ν j := h𝒱.of_zero _ hj.2 (D.zero_a _ hp) θ
    rw [loopV, h1, emb_zet hj.1]

end Loop

section Flow

variable {ν : E 2 → E 4} {G : E 2 → E 4} {α : E 2 → ℝ} {𝒱 : Par → ℝ → ℂ} {O : Set (E 2)}

/-- The loop along a map as a function of the position, the angle and the phase. -/
noncomputable def flow (𝒱 : Par → ℝ → ℂ) (G : E 2 → E 4) (α : E 2 → ℝ) (ν : E 2 → E 4)
    (q : E 2 × ℝ × ℝ) : E 4 :=
  emb (ax₁ ν (posJet G q.1)) (ax₂ ν (posJet G q.1)) (𝒱 (zet ν (posJet G q.1), α q.1, q.2.1) q.2.2)

/-- The loop is smooth in all variables. -/
theorem contDiffAt_flow (h𝒱 : IsLoopFamily 𝒱) (hO : IsOpen O) (hν : ContDiffOn ℝ ∞ ν O)
    {q : E 2 × ℝ × ℝ} (hG : ContDiffAt ℝ ∞ G q.1) (hα : ContDiffAt ℝ ∞ α q.1)
    (hj : posJet G q.1 ∈ frameSet O ν) (hp : (zet ν (posJet G q.1), α q.1, q.2.1) ∈ dom) :
    ContDiffAt ℝ ∞ (flow 𝒱 G α ν) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : E 2 × ℝ × ℝ => posJet G q.1) q :=
    (contDiffAt_posJet hG).comp q contDiffAt_fst
  obtain ⟨h2, h3, h4⟩ := contDiffAt_frame hO hν hj
  have k2 : ContDiffAt ℝ ∞ (fun q : E 2 × ℝ × ℝ => ax₁ ν (posJet G q.1)) q :=
    ContDiffAt.comp (g := ax₁ ν) (f := fun q : E 2 × ℝ × ℝ => posJet G q.1) q h2 h1
  have k3 : ContDiffAt ℝ ∞ (fun q : E 2 × ℝ × ℝ => ax₂ ν (posJet G q.1)) q :=
    ContDiffAt.comp (g := ax₂ ν) (f := fun q : E 2 × ℝ × ℝ => posJet G q.1) q h3 h1
  have k4 : ContDiffAt ℝ ∞ (fun q : E 2 × ℝ × ℝ => zet ν (posJet G q.1)) q :=
    ContDiffAt.comp (g := zet ν) (f := fun q : E 2 × ℝ × ℝ => posJet G q.1) q h4 h1
  have k5 : ContDiffAt ℝ ∞ (fun q : E 2 × ℝ × ℝ => α q.1) q :=
    ContDiffAt.comp (g := α) (f := fun q : E 2 × ℝ × ℝ => q.1) q hα contDiffAt_fst
  refine contDiffAt_emb k2 k3 ?_
  exact ContDiffAt.comp (g := fun q : Par × ℝ => 𝒱 q.1 q.2)
    (f := fun q : E 2 × ℝ × ℝ => (((zet ν (posJet G q.1), α q.1, q.2.1) : Par), q.2.2)) q
    (h𝒱.contDiffAt hp q.2.2) ((k4.prodMk (k5.prodMk (by fun_prop))).prodMk (by fun_prop))

/-- The frame map commutes with derivatives. -/
theorem hasDerivAt_emb (e₁ e₂ : E 4) {f : ℝ → ℂ} {f' : ℂ} {r : ℝ} (h : HasDerivAt f f' r) :
    HasDerivAt (fun r => emb e₁ e₂ (f r)) (emb e₁ e₂ f') r :=
  HasFDerivAt.comp_hasDerivAt (l := embL e₁ e₂) r (embL e₁ e₂).hasFDerivAt h

theorem IsLoopFamily.hasDerivAt_phase (h𝒱 : IsLoopFamily 𝒱) {p : Par} (hp : p ∈ dom) (θ : ℝ) :
    HasDerivAt (𝒱 p) (deriv (𝒱 p) θ) θ := by
  have h1 : DifferentiableAt ℝ (𝒱 p) θ :=
    DifferentiableAt.comp (g := fun q : Par × ℝ => 𝒱 q.1 q.2) (f := fun r : ℝ => (p, r)) θ
      ((h𝒱.contDiffAt hp θ).differentiableAt (by simp)) (by fun_prop)
  exact h1.hasDerivAt

theorem IsLoopFamily.hasDerivAt_angle (h𝒱 : IsLoopFamily 𝒱) {ζ : ℂ} {b s : ℝ} (hp : (ζ, b, s) ∈ dom)
    (θ : ℝ) :
    HasDerivAt (fun r => 𝒱 (ζ, b, r) θ) (deriv (fun r => 𝒱 (ζ, b, r) θ) s) s := by
  have h1 : DifferentiableAt ℝ (fun r => 𝒱 (ζ, b, r) θ) s :=
    DifferentiableAt.comp (g := fun q : Par × ℝ => 𝒱 q.1 q.2)
      (f := fun r : ℝ => (((ζ, b, r) : Par), θ)) s
      ((h𝒱.contDiffAt hp θ).differentiableAt (by simp)) (by fun_prop)
  exact h1.hasDerivAt

theorem emb_eq_zero {j : PosJet} (hj : j ∈ frameSet O ν) {z : ℂ}
    (hz : emb (ax₁ ν j) (ax₂ ν j) z = 0) : z = 0 := by
  rw [← norm_eq_zero, ← norm_emb_frame hj, hz, norm_zero]

/-- Where the loop is stationary in the phase, it moves with the angle. -/
theorem flow_turn (h𝒱 : IsLoopFamily 𝒱) (hO : IsOpen O) (hν : ContDiffOn ℝ ∞ ν O) {x : E 2} {s θ : ℝ}
    (hG : ContDiffAt ℝ ∞ G x) (hα : ContDiffAt ℝ ∞ α x) (hj : posJet G x ∈ frameSet O ν) (hα0 : α x ≠ 0)
    (h0 : fderiv ℝ (flow 𝒱 G α ν) (x, s, θ) (0, 0, 1) = 0) :
    fderiv ℝ (flow 𝒱 G α ν) (x, s, θ) (0, 1, 0) ≠ 0 := by
  have hp : (zet ν (posJet G x), α x, s) ∈ dom := mem_dom_of_pos hα0 s
  have hd : DifferentiableAt ℝ (flow 𝒱 G α ν) (x, s, θ) :=
    (contDiffAt_flow h𝒱 hO hν (q := (x, s, θ)) hG hα hj hp).differentiableAt (by simp)
  have e1 := (hasDerivAt_phase_var hd).unique (hasDerivAt_emb (ax₁ ν (posJet G x))
    (ax₂ ν (posJet G x)) (h𝒱.hasDerivAt_phase hp θ))
  have e2 := (hasDerivAt_angle_var hd).unique (hasDerivAt_emb (ax₁ ν (posJet G x))
    (ax₂ ν (posJet G x)) (h𝒱.hasDerivAt_angle hp θ))
  intro h2
  exact h𝒱.turn _ hp hα0 θ (emb_eq_zero hj (e1.symm.trans h0)) (emb_eq_zero hj (e2.symm.trans h2))

end Flow

end SurfaceEmbedding.LoopConstruction
