-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.RealizationCq.FastTerms

@[expose] public section

/-!
# The asymptotics of the fast map

For a slow family `G → F` in `C³` the map `f_z = G + ∑ zʲ Uⱼ(G; x/z)` has, on the disk, the first and second
derivatives of the velocity loop up to `o(1)`.
-/

namespace SurfaceEmbedding.RealizationCq

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {d : CoordDisk M} {F : M → E 4}
  {a : M → ℝ}

section Slow

variable {N : Set PosJet} {G : ℝ → M → E 4}

theorem diff_smooth {G F : M → E 4} (hG : Smooth G) (hF : Smooth F) {x : E 2} (hx : x ∈ d.coord.target) :
    ContDiffAt ℝ ∞ (fun y => G (d.coord.symm y) - F (d.coord.symm y)) x :=
  (contDiffAt_read hG d.coord_mem hx).sub (contDiffAt_read hF d.coord_mem hx)

theorem pdv_sub {G F : M → E 4} (hG : Smooth G) (hF : Smooth F) {x : E 2} (hx : x ∈ d.coord.target)
    (i : Fin 2) : pdv i (d.read G) x - pdv i (d.read F) x =
      pdv i (fun y => G (d.coord.symm y) - F (d.coord.symm y)) x := by
  have h1 := fderiv_fun_sub ((contDiffAt_read hG d.coord_mem hx).differentiableAt (by simp))
    ((contDiffAt_read hF d.coord_mem hx).differentiableAt (by simp))
  exact (congrArg (fun L : E 2 →L[ℝ] E 4 => L (e i)) h1).symm

theorem norm_fderiv_e_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (u : E 2 → X) (x : E 2)
    (i : Fin 2) : ‖fderiv ℝ u x (e i)‖ ≤ ‖iteratedFDeriv ℝ 1 u x‖ := by
  rw [norm_iteratedFDeriv_one]
  simpa [Oblique.norm_e] using (fderiv ℝ u x).le_opNorm (e i)

theorem clm_differentiableAt {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (L : V →L[ℝ] X) {f : E 2 → V} {x : E 2}
    (h : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun y => L (f y)) x :=
  L.differentiableAt.comp x h

theorem norm_pdv_le {n : ℕ} (u : E 2 → E n) (x : E 2) (i : Fin 2) :
    ‖pdv i u x‖ ≤ ‖iteratedFDeriv ℝ 1 u x‖ := norm_fderiv_e_le u x i

theorem norm_pdv_pdv_le {n : ℕ} {u : E 2 → E n} {x : E 2} (h : ContDiffAt ℝ ∞ u x) (i k : Fin 2) :
    ‖pdv k (pdv i u) x‖ ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
  rw [pdv_pdv h, ← norm_fderiv_fderiv]
  have h1 := (fderiv ℝ (fderiv ℝ u) x (e k)).le_opNorm (e i)
  have h2 := (fderiv ℝ (fderiv ℝ u) x).le_opNorm (e k)
  rw [Oblique.norm_e, mul_one] at h1 h2
  exact h1.trans h2

/-- The first partial derivatives of two families whose difference is small in `C¹`. -/
theorem unif_pdv {G' : ℝ → M → E 4} {K : Set (E 2)} (hK : K ⊆ d.coord.target)
    (hs : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G z)) (hs' : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G' z))
    (h : TendstoUniformlyOn (fun z x => iteratedFDeriv ℝ 1 (fun y => G z (d.coord.symm y) -
      G' z (d.coord.symm y)) x) 0 (𝓝[>] 0) K) (i : Fin 2) :
    TendstoUniformlyOn (fun z x => pdv i (d.read (G z)) x - pdv i (d.read (G' z)) x) 0 (𝓝[>] 0) K := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [hs, hs', h ε hε] with z h2 h2' h3 x hx
  have h4 := h3 x hx
  rw [dist_comm, dist_eq_norm, Pi.zero_apply, sub_zero] at h4 ⊢
  rw [pdv_sub h2 h2' (hK hx)]
  exact (norm_pdv_le _ x i).trans_lt h4

/-- The second partial derivatives of two families whose difference is small in `C²`. -/
theorem unif_pdv_pdv {G' : ℝ → M → E 4} {K : Set (E 2)} (hK : K ⊆ d.coord.target)
    (hs : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G z)) (hs' : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G' z))
    (h : TendstoUniformlyOn (fun z x => iteratedFDeriv ℝ 2 (fun y => G z (d.coord.symm y) -
      G' z (d.coord.symm y)) x) 0 (𝓝[>] 0) K) (i k : Fin 2) :
    TendstoUniformlyOn (fun z x => pdv k (pdv i (d.read (G z))) x - pdv k (pdv i (d.read (G' z))) x) 0
      (𝓝[>] 0) K := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [hs, hs', h ε hε] with z h2 h2' h3 x hx
  have hxt := hK hx
  have h4 := h3 x hx
  rw [dist_comm, dist_eq_norm, Pi.zero_apply, sub_zero] at h4 ⊢
  have h5 : pdv k (pdv i (d.read (G z))) x - pdv k (pdv i (d.read (G' z))) x =
      pdv k (pdv i fun y => G z (d.coord.symm y) - G' z (d.coord.symm y)) x := by
    have h6 : pdv i (fun y => G z (d.coord.symm y) - G' z (d.coord.symm y)) =ᶠ[𝓝 x]
        fun y => pdv i (d.read (G z)) y - pdv i (d.read (G' z)) y := by
      filter_upwards [d.coord.open_target.mem_nhds hxt] with y hy using (pdv_sub h2 h2' hy i).symm
    rw [pdv_congr h6]
    have h7 := fderiv_fun_sub (differentiableAt_pdv (contDiffAt_read h2 d.coord_mem hxt) i)
      (differentiableAt_pdv (contDiffAt_read h2' d.coord_mem hxt) i)
    exact (congrArg (fun L : E 2 →L[ℝ] E 4 => L (e k)) h7).symm
  rw [h5]
  exact (norm_pdv_pdv_le (diff_smooth h2 h2' hxt) i k).trans_lt h4

theorem slow_pdv (hs : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G z)) (hF : Smooth F) (h : TendstoCq 3 G F univ)
    (B : Box d N F) (i : Fin 2) :
    TendstoUniformlyOn (fun z x => pdv i (d.read (G z)) x - pdv i (d.read F) x) 0 (𝓝[>] 0) B.K :=
  unif_pdv B.K_subset hs (.of_forall fun _ => hF) (by
    simpa using h d.coord d.coord_mem B.K B.K_subset B.isCompact_K 1 (by norm_num)) i

theorem slow_pdv_pdv (hs : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G z)) (hF : Smooth F)
    (h : TendstoCq 3 G F univ) (B : Box d N F) (i k : Fin 2) :
    TendstoUniformlyOn (fun z x => pdv k (pdv i (d.read (G z))) x - pdv k (pdv i (d.read F)) x) 0
      (𝓝[>] 0) B.K :=
  unif_pdv_pdv B.K_subset hs (.of_forall fun _ => hF) (by
    simpa using h d.coord d.coord_mem B.K B.K_subset B.isCompact_K 2 (by norm_num)) i k

/-- The 2-jets and their derivatives in the direction `y` converge uniformly. -/
theorem jet_conv (hs : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G z)) (hF : Smooth F) (h : TendstoCq 3 G F univ)
    (B : Box d N F) :
    TendstoUniformlyOn (fun z x => jet (d.read (G z)) x - jet (d.read F) x) 0 (𝓝[>] 0) B.K ∧
    TendstoUniformlyOn (fun z x => fderiv ℝ (jet (d.read (G z))) x (e 1) -
      fderiv ℝ (jet (d.read F)) x (e 1)) 0 (𝓝[>] 0) B.K := by
  obtain ⟨C₁, hC₁, hL₁⟩ := clm_bound jetL₁
  obtain ⟨C₂, hC₂, hL₂⟩ := clm_bound (V := E 2 →L[ℝ] E 2 →L[ℝ] E 4) (X := Fin 5 → E 4) jetL₂
  have hC0 : 0 < C₁ + C₂ := by positivity
  have hc := h d.coord d.coord_mem B.K B.K_subset B.isCompact_K
  constructor
  · have h1 := hc 1 (by norm_num)
    have h2 := hc 2 (by norm_num)
    rw [Metric.tendstoUniformlyOn_iff] at h1 h2 ⊢
    intro ε hε
    have hδ : 0 < ε / (C₁ + C₂) := div_pos hε hC0
    filter_upwards [hs, h1 _ hδ, h2 _ hδ] with z h3 h4 h5 x hx
    have hxt := B.K_subset hx
    have h6 := h4 x ⟨hx, mem_univ _⟩
    have h7 := h5 x ⟨hx, mem_univ _⟩
    rw [dist_comm, dist_eq_norm, Pi.zero_apply, sub_zero] at h6 h7 ⊢
    have h8 := (jet_sub_eq (contDiffAt_read h3 d.coord_mem hxt)
      (contDiffAt_read hF d.coord_mem hxt)).eq_of_nhds
    rw [norm_iteratedFDeriv_one] at h6
    rw [← norm_fderiv_fderiv] at h7
    change ‖jet (fun y => G z (d.coord.symm y)) x - jet (fun y => F (d.coord.symm y)) x‖ < ε
    rw [h8]
    calc _ ≤ C₁ * _ + C₂ * _ := (norm_add_le _ _).trans (add_le_add (hL₁ _) (hL₂ _))
      _ < C₁ * (ε / (C₁ + C₂)) + C₂ * (ε / (C₁ + C₂)) :=
          add_lt_add (mul_lt_mul_of_pos_left h6 hC₁) (mul_lt_mul_of_pos_left h7 hC₂)
      _ = ε := by field_simp
  · have h1 := hc 2 (by norm_num)
    have h2 := hc 3 le_rfl
    rw [Metric.tendstoUniformlyOn_iff] at h1 h2 ⊢
    intro ε hε
    have hδ : 0 < ε / (C₁ + C₂) := div_pos hε hC0
    filter_upwards [hs, h1 _ hδ, h2 _ hδ] with z h3 h4 h5 x hx
    have hxt := B.K_subset hx
    have h6 := h4 x ⟨hx, mem_univ _⟩
    have h7 := h5 x ⟨hx, mem_univ _⟩
    rw [dist_comm, dist_eq_norm, Pi.zero_apply, sub_zero] at h6 h7 ⊢
    have hu := diff_smooth h3 hF hxt
    have hG' := contDiffAt_read h3 d.coord_mem hxt
    have hF' := contDiffAt_read hF d.coord_mem hxt
    have h8 := (jet_sub_eq hG' hF').fderiv_eq (𝕜 := ℝ)
    have h9 := contDiffAt_fderiv hu
    have h10 := contDiffAt_fderiv2 hu
    have h11 := (jetL₁.hasFDerivAt.comp x (h9.differentiableAt (by simp)).hasFDerivAt).add
      (jetL₂.hasFDerivAt.comp x (h10.differentiableAt (by simp)).hasFDerivAt)
    have h12 : fderiv ℝ (fun y => jetL₁ (fderiv ℝ (fun y => G z (d.coord.symm y) -
        F (d.coord.symm y)) y) + jetL₂ (fderiv ℝ (fderiv ℝ fun y => G z (d.coord.symm y) -
        F (d.coord.symm y)) y)) x = _ := h11.fderiv
    have hjd : ∀ {H : E 2 → E 4}, ContDiffAt ℝ ∞ H x → DifferentiableAt ℝ (jet H) x := by
      intro H hH
      have h13 : jet H =ᶠ[𝓝 x] fun y => jetL₁ (fderiv ℝ H y) + jetL₂ (fderiv ℝ (fderiv ℝ H) y) := by
        filter_upwards [eventually_differentiableAt_fderiv hH] with y hy using jet_eq hy
      refine DifferentiableAt.congr_of_eventuallyEq ?_ h13
      exact (clm_differentiableAt jetL₁ ((contDiffAt_fderiv hH).differentiableAt (by simp))).add
        (clm_differentiableAt (V := E 2 →L[ℝ] E 2 →L[ℝ] E 4) (X := Fin 5 → E 4) jetL₂
          ((contDiffAt_fderiv2 hH).differentiableAt (by simp)))
    have h14 := fderiv_fun_sub (hjd hG') (hjd hF')
    rw [h14, h12] at h8
    have h15 := congrArg (fun L : E 2 →L[ℝ] (Fin 5 → E 4) => L (e 1)) h8
    change ‖(fderiv ℝ (jet fun y => G z (d.coord.symm y)) x - fderiv ℝ (jet fun y =>
      F (d.coord.symm y)) x) (e 1)‖ < ε
    refine (congrArg norm h15).trans_lt ?_
    set u := fun y => G z (d.coord.symm y) - F (d.coord.symm y)
    have h16 : ‖fderiv ℝ (fderiv ℝ u) x (e 1)‖ ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
      rw [← norm_iteratedFDeriv_fderiv]
      exact norm_fderiv_e_le _ x 1
    have h17 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (e 1)‖ ≤ ‖iteratedFDeriv ℝ 3 u x‖ := by
      rw [← norm_iteratedFDeriv_fderiv (n := 2), ← norm_iteratedFDeriv_fderiv (n := 1)]
      exact norm_fderiv_e_le (X := E 2 →L[ℝ] E 2 →L[ℝ] E 4) _ x 1
    calc _ ≤ C₁ * _ + C₂ * _ := (norm_add_le _ _).trans (add_le_add (hL₁ _) (hL₂ _))
      _ < C₁ * (ε / (C₁ + C₂)) + C₂ * (ε / (C₁ + C₂)) :=
          add_lt_add (mul_lt_mul_of_pos_left (h16.trans_lt h6) hC₁)
            (mul_lt_mul_of_pos_left (h17.trans_lt h7) hC₂)
      _ = ε := by field_simp

end Slow

end SurfaceEmbedding.RealizationCq
