-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Decomposition
public import SurfaceEmbedding.Proofs.LoopConstruction.Collar

@[expose] public section

/-!
# A velocity loop with controlled turns

The loop runs on the circle of radius `R₀ = √(|v|² + a²)` in the plane `span(G_y, G_yy)ᗮ`. It is explicit in
the stereographic coordinate from the direction opposite to the projected normal, and its mean is
`v`. An angle function `h` turns the loop. It vanishes on the later circles near the first circle and has
a large `y`-derivative on them elsewhere.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

namespace LoopConstruction

open scoped Real

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
  {N : ℕ} {F n : M → E 4} {d : Fin (N + 1) → CoordDisk M} {P : Set M} {a : M → ℝ}
  {𝒱 : Par → ℝ → ℂ}

theorem exists_abs_bound {K : Set (E 2)} (hK : IsCompact K) {f : E 2 → ℝ}
    (hf : ∀ x ∈ K, ContinuousAt f x) : ∃ C, ∀ x ∈ K, |f x| ≤ C :=
  hK.exists_bound_of_continuousOn fun x hx => (hf x hx).continuousWithinAt

/-- The bounds for the normal data hold for all loops with one constant. -/
theorem exists_normal_bounds (H : PrimitiveData F n d P a) (h𝒱 : IsLoopFamily 𝒱) :
    ∃ c₀ > 0, ∀ L : VelocityLoop F (d 0) a, ∀ p ∈ (d 0).closedDisk, ∀ θ,
      c₀⁻¹ ≤ ‖L.pureVec ((d 0).coord p) θ‖ ∧ ‖L.pureVec ((d 0).coord p) θ‖ ≤ c₀ ∧
        |L.mixedPure ((d 0).coord p) θ| ≤ c₀ := by
  set G := (d 0).read F with hGdef
  set α := amp (d 0) a with hαdef
  have hK := Oblique.isCompact_coord_image (d 0)
  have hG : ∀ p ∈ (d 0).closedDisk, ContDiffAt ℝ ∞ G ((d 0).coord p) := fun p hp =>
    contDiffAt_read H.imm (d 0) ((d 0).image_subset hp)
  have hα : ∀ p ∈ (d 0).closedDisk, ContDiffAt ℝ ∞ α ((d 0).coord p) := fun p hp => contDiffAt_amp H hp
  have k1 : ∀ p ∈ (d 0).closedDisk, ContinuousAt (fun x => √(sqS G α x)) ((d 0).coord p) := fun p hp =>
    (contDiffAt_sqS (hG p hp) (hα p hp) (detp_ne_zero H hp)).continuousAt.sqrt
  have k0 : ∀ p ∈ (d 0).closedDisk, 0 < √(sqS G α ((d 0).coord p)) := fun p hp =>
    Real.sqrt_pos.2 (sqS_pos' H h𝒱 hp)
  have k2 : ∀ p ∈ (d 0).closedDisk, ContinuousAt (fun x => (√(sqS G α x))⁻¹) ((d 0).coord p) :=
    fun p hp => (k1 p hp).inv₀ (k0 p hp).ne'
  let f : E 2 → ℝ := fun x => (√(sqS G α x))⁻¹ *
    (|mixd G α x| + √(g00 G α x) * ‖pdv 1 (pdv 1 (pdv 1 G)) x‖)
  have k3 : ∀ p ∈ (d 0).closedDisk, ContinuousAt f ((d 0).coord p) := fun p hp =>
    (k2 p hp).mul (((contDiffAt_mixd (hG p hp) (hα p hp) (detp_ne_zero H hp)).continuousAt.abs).add
      (((contDiffAt_g00 (hG p hp) (hα p hp)).continuousAt.sqrt).mul
        (contDiffAt_pdv (contDiffAt_pdv (contDiffAt_pdv (hG p hp) 1) 1) 1).continuousAt.norm))
  obtain ⟨C₁, h1⟩ := exists_abs_bound hK (forall_mem_image.2 k1)
  obtain ⟨C₂, h2⟩ := exists_abs_bound hK (forall_mem_image.2 k2)
  obtain ⟨C₃, h3⟩ := exists_abs_bound hK (forall_mem_image.2 k3)
  refine ⟨1 + |C₁| + |C₂| + |C₃|, by positivity, fun L p hp θ => ?_⟩
  have hx := L.jet_mem p hp
  have hd := detp_ne_zero H hp
  have hmem := mem_image_of_mem (d 0).coord hp
  have e1 := (le_abs_self _).trans ((h1 _ hmem).trans (le_abs_self C₁))
  have e2 := (le_abs_self _).trans ((h2 _ hmem).trans (le_abs_self C₂))
  have e3 := (le_abs_self _).trans ((h3 _ hmem).trans (le_abs_self C₃))
  have a1 := abs_nonneg C₁
  have a2 := abs_nonneg C₂
  have a3 := abs_nonneg C₃
  rw [norm_pureVec L hx hd, mixedPure_eq L (hG p hp) hx hd]
  refine ⟨inv_le_of_inv_le₀ (k0 p hp) (by linarith), by linarith, ?_⟩
  have h4 : ‖L.lead ((d 0).coord p) θ‖ = √(g00 G α ((d 0).coord p)) := by
    rw [← (isLead_lead L hx θ).self, norm_eq_sqrt_real_inner]
  have h5 : |mixd G α ((d 0).coord p) - inner ℝ (L.lead ((d 0).coord p) θ)
      (pdv 1 (pdv 1 (pdv 1 G)) ((d 0).coord p))| ≤ |mixd G α ((d 0).coord p)| +
        √(g00 G α ((d 0).coord p)) * ‖pdv 1 (pdv 1 (pdv 1 G)) ((d 0).coord p)‖ := by
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [← h4]
    exact abs_real_inner_le_norm _ _
  rw [abs_mul, abs_of_pos (inv_pos.2 (k0 p hp))]
  have h6 := mul_le_mul_of_nonneg_left h5 (inv_pos.2 (k0 p hp)).le
  have h7 : f ((d 0).coord p) = (√(sqS G α ((d 0).coord p)))⁻¹ * (|mixd G α ((d 0).coord p)| +
    √(g00 G α ((d 0).coord p)) * ‖pdv 1 (pdv 1 (pdv 1 G)) ((d 0).coord p)‖) := rfl
  linarith

/-- The constants for the turns on a compact part of the open disk. They do not depend on the angle
function. -/
theorem exists_turn_constants (H : PrimitiveData F n d P a) (h𝒱 : IsLoopFamily 𝒱) {K : Set (E 2)}
    (hK : IsCompact K) (hKD : K ⊆ (d 0).coord '' (d 0).carrier) :
    ∃ C C' δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ‖pdv 1 (slow ((d 0).read F)) x‖ ≤ C' ∧ ∀ s θ,
      ‖fderiv ℝ (flow 𝒱 ((d 0).read F) (amp (d 0) a) (nrm (d 0) n)) (x, s, θ) (e 1, 0, 0)‖ ≤ C ∧
        (fderiv ℝ (flow 𝒱 ((d 0).read F) (amp (d 0) a) (nrm (d 0) n)) (x, s, θ) (0, 0, 1) = 0 →
          δ ≤ ‖fderiv ℝ (flow 𝒱 ((d 0).read F) (amp (d 0) a) (nrm (d 0) n)) (x, s, θ)
            (0, 1, 0)‖) := by
  have hsub := Oblique.carrier_subset (d 0)
  have hG : ∀ p ∈ (d 0).carrier, ContDiffAt ℝ ∞ ((d 0).read F) ((d 0).coord p) := fun p hp =>
    contDiffAt_read H.imm (d 0) ((d 0).image_subset (hsub hp))
  have hU : IsOpen ((d 0).coord '' (d 0).carrier) :=
    (d 0).coord.isOpen_image_of_subset_source (isOpen_carrier _) (hsub.trans (d 0).image_subset)
  have k1 : ContDiffOn ℝ ∞ (flow 𝒱 ((d 0).read F) (amp (d 0) a) (nrm (d 0) n))
      (((d 0).coord '' (d 0).carrier) ×ˢ univ) := by
    rintro ⟨x, s, θ⟩ ⟨⟨p, hp, hpx⟩, -⟩
    simp only at hpx
    subst hpx
    exact (contDiffAt_flow h𝒱 (isOpen_baseSet H) (contDiffOn_nrm H) (q := ((d 0).coord p, s, θ))
      (hG p hp) (contDiffAt_amp H (hsub hp)) (frame_mem H (hsub hp))
      (mem_dom_of_pos (amp_ne_zero H hp) s)).contDiffWithinAt
  have k2 : ContinuousOn (pdv 1 (slow ((d 0).read F))) K := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hKD hx
    exact (contDiffAt_pdv (contDiffAt_slow (hG p hp) (frame_mem H (hsub hp)).2.1.ne')
      1).continuousAt.continuousWithinAt
  have k3 : ∀ x ∈ (d 0).coord '' (d 0).carrier, ∀ s θ,
      flow 𝒱 ((d 0).read F) (amp (d 0) a) (nrm (d 0) n) (x, s + 2 * π, θ) =
        flow 𝒱 ((d 0).read F) (amp (d 0) a) (nrm (d 0) n) (x, s, θ) := by
    rintro _ ⟨p, hp, rfl⟩ s θ
    exact congrArg (emb _ _) (h𝒱.angle _ _ s (mem_dom_of_pos (amp_ne_zero H hp) s) θ)
  have k4 : ∀ x ∈ (d 0).coord '' (d 0).carrier, ∀ s θ,
      flow 𝒱 ((d 0).read F) (amp (d 0) a) (nrm (d 0) n) (x, s, θ + 2 * π) =
        flow 𝒱 ((d 0).read F) (amp (d 0) a) (nrm (d 0) n) (x, s, θ) := by
    rintro _ ⟨p, hp, rfl⟩ s θ
    exact congrArg (emb _ _) (h𝒱.periodic _ (mem_dom_of_pos (amp_ne_zero H hp) s) θ)
  obtain ⟨C, δ, hδ, h1⟩ := exists_turn_bounds hU hK hKD k1 k3 k4 fun x hx s θ => by
    obtain ⟨p, hp, rfl⟩ := hKD hx
    exact flow_turn h𝒱 (isOpen_baseSet H) (contDiffOn_nrm H) (hG p hp) (contDiffAt_amp H (hsub hp))
      (frame_mem H (hsub hp)) (amp_ne_zero H hp)
  obtain ⟨C', h2⟩ := hK.exists_bound_of_continuousOn k2
  exact ⟨C, C', δ, hδ, fun x hx => ⟨h2 x hx, h1 x hx⟩⟩

theorem pd_const_mul {h : E 2 → ℝ} {x : E 2} (hh : DifferentiableAt ℝ h x) (B : ℝ) (i : Fin 2) :
    pd i (fun y => B * h y) x = B * pd i h x := by
  simp only [pd]
  rw [fderiv_const_mul hh]
  rfl

end LoopConstruction

open LoopConstruction in
/-- Under the hypotheses of Lemma 2.2 there is a bound `c₀` such that for every threshold `T` there is a
velocity loop over the first disk whose turns are controlled along the later circles. The bound does
not depend on the threshold. Only the restriction of the unit normal to a neighbourhood of the closed
disk is used. -/
theorem exists_controlled_loop {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] {N : ℕ}
    {F n : M → E 4} {d : Fin (N + 1) → CoordDisk M} {P : Set M} {a : M → ℝ}
    (h : PrimitiveData F n d P a) :
    ∃ c₀ > 0, ∀ T : ℝ, ∃ L : VelocityLoop F (d 0) a, LoopControl F d a L c₀ T := by
  obtain ⟨𝒱, h𝒱⟩ := exists_loopFamily
  obtain ⟨c₀, hc₀, hbound⟩ := exists_normal_bounds h h𝒱
  refine ⟨c₀, hc₀, fun T => ?_⟩
  obtain ⟨W₀, hW₀, hCW₀, hcollar⟩ := exists_collar h h𝒱
  obtain ⟨W, η, hW, hCW, hWW₀, hcross, hη, hη0, hηW, hη1⟩ := exists_collar_function h.position hW₀ hCW₀
  -- the part of the later circles off the collar
  have hoff : ∀ i, later d i \ W ⊆ (d 0).carrier := by
    rintro i p ⟨hp, hpW⟩
    have h1 := hp.2
    rw [closedDisk_eq] at h1
    exact h1.resolve_right fun h2 => hpW (hCW h2)
  have hK : IsCompact ((d 0).coord '' ⋃ i, later d i \ W) := by
    refine (isCompact_iUnion fun i => (isCompact_later i).diff hW).image_of_continuousOn ?_
    exact (d 0).coord.continuousOn.mono (iUnion_subset fun i =>
      ((hoff i).trans (Oblique.carrier_subset _)).trans (d 0).image_subset)
  obtain ⟨C, C', δ, hδ, hturn⟩ := exists_turn_constants h h𝒱 hK (image_mono (iUnion_subset hoff))
  let B : ℝ := (|T| + |C| + |C'| + 1) / δ
  have hB : 0 ≤ B := by positivity
  have hD := loopData h (h := fun x => B * η x) (contDiff_const.mul hη) fun p hp => by
    rw [hη0 p hp, mul_zero]
  refine ⟨mkLoop h𝒱 hD, fun p hp θ => (hbound _ p hp θ).1, fun p hp θ => (hbound _ p hp θ).2.1,
    fun p hp θ => (hbound _ p hp θ).2.2, W, hW, hCW, hcross, ?_, ?_⟩
  · intro i p hp θ
    have hp' : p ∈ later d i := hp.1
    have h1 := hcollar i p ⟨hp', hWW₀ hp.2⟩ θ
    have hx := (mkLoop h𝒱 hD).jet_mem p hp'.2
    have hd := detp_ne_zero h hp'.2
    have hl : (mkLoop h𝒱 hD).lead ((d 0).coord p) θ =
        lead0 𝒱 ((d 0).read F) (amp (d 0) a) (nrm (d 0) n) ((d 0).coord p) θ := by
      rw [lead_mkLoop, lead0, hηW i p ⟨hp', hp.2⟩, mul_zero]
    rw [norm_pureVec _ hx hd,
      mixedPure_eq _ (contDiffAt_read h.imm (d 0) ((d 0).image_subset hp'.2)) hx hd, hl]
    exact h1
  · intro i p hp θ hθ
    have hp' : p ∈ later d i \ W := hp
    have hpc := hoff i hp'
    have hpd := Oblique.carrier_subset _ hpc
    obtain ⟨h1, h2⟩ := hturn ((d 0).coord p) (mem_image_of_mem _ (mem_iUnion.2 ⟨i, hp'⟩))
    have h3 : pd 1 (fun x => B * η x) ((d 0).coord p) = B := by
      rw [pd_const_mul ((hη.differentiable (by simp)) _), hη1 i p hp', mul_one]
    have h4 := le_mixedCross h𝒱 hD (contDiffAt_read h.imm (d 0) ((d 0).image_subset hpd))
      (contDiffAt_amp h hpd) (frame_mem h hpd) (amp_ne_zero h hpc) hB h3 h1 (h2 _ θ).1 (h2 _ θ).2 hθ
    have h5 : B * δ = |T| + |C| + |C'| + 1 := div_mul_cancel₀ _ hδ.ne'
    linarith [le_abs_self T, le_abs_self C, le_abs_self C']

end SurfaceEmbedding
