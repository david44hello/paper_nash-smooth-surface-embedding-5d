-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CodazziSystem.Family

@[expose] public section

/-!
# The parametric local existence theorem for the diagonal system
-/

namespace SurfaceEmbedding.CodazziSystem

open Set Topology Filter
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The linear map `(δ, x) ↦ (x₁, (x₀, δ))`. -/
noncomputable def rot : ℝ × E 2 →L[ℝ] ℝ × E 2 :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ (E 2))).prod
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ (E 2))).smulRight (e 0)) +
      (ContinuousLinearMap.fst ℝ ℝ (E 2)).smulRight (e 1))

theorem rot_apply (q : ℝ × E 2) : rot q = (q.2 1, pt (q.2 0) q.1) := rfl

theorem rot_e_one : rot (0, e 1) = (1, 0) := by
  rw [rot_apply]
  simp [pt, e]

theorem rot_e_zero : rot (0, e 0) = (0, e 0) := by
  rw [rot_apply]
  simp [pt, e]

/-- The linear map `z ↦ (z₀, 0)`. -/
noncomputable def flat : E 2 →L[ℝ] E 2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (e 0)

theorem flat_apply (z : E 2) : flat z = pt (z 0) 0 := by
  rw [pt, zero_smul, add_zero]
  rfl

theorem flat_e_zero : flat (e 0) = e 0 := by
  rw [flat_apply]
  simp [pt, e]

/-- The restriction of a solution to `z₁ = 0`, extended constantly, is a solution. -/
theorem isSolution_flat {p : F × E 2 → E 2} {hp : ContDiff ℝ ∞ p} {C C' : Coef F} {T : ℝ}
    {u : ℝ → E 2 → E 2} (hu : (sys p hp C).IsSolution (Ioo (-T) T) u)
    (hCC : ∀ t z, C'.c t z = C.c t (flat z)) :
    (sys p hp C').IsSolution (Ioo (-T) T) fun t z => u t (flat z) where
  smooth := by
    refine hu.smooth.comp (g := fun q : ℝ × E 2 => u q.1 q.2) (f := fun q : ℝ × E 2 => (q.1, flat q.2))
      (contDiff_fst.prodMk (flat.contDiff.comp contDiff_snd)).contDiffOn fun q hq => ⟨hq.1, mem_univ _⟩
  periodic t ht z i := by
    dsimp only
    fin_cases i
    · have h1 : flat (z + EuclideanSpace.single 0 1) = flat z + EuclideanSpace.single 0 1 := by
        rw [map_add]
        congr 1
        exact flat_e_zero
      exact (congrArg (u t) h1).trans (hu.periodic t ht (flat z) 0)
    · have h1 : flat (z + EuclideanSpace.single 1 1) = flat z := by
        rw [flat_apply, flat_apply]
        simp
      exact congrArg (u t) h1
  equation t ht z := by
    have hd : DifferentiableAt ℝ (u t) (flat z) := by
      have h1 := (contDiffAt_uncurry isOpen_Ioo hu.smooth (q := (t, flat z)) ht).comp (flat z)
        (contDiffAt_const.prodMk contDiffAt_id)
      exact h1.differentiableAt (by simp)
    have h2 : fderiv ℝ (fun z => u t (flat z)) z = _ := (hd.hasFDerivAt.comp z flat.hasFDerivAt).fderiv
    have h3 := hu.equation t ht (flat z)
    rw [Fin.sum_univ_two] at h3 ⊢
    rw [h3, h2]
    have h4 : (sys p hp C').g t z (u t (flat z)) = (sys p hp C).g t (flat z) (u t (flat z)) := by
      change p (C'.c t z, _) = p (C.c t (flat z), _)
      rw [hCC]
    have h5 (v : E 2) : (sys p hp C').A 1 t z (u t (flat z)) v = 0 := rfl
    have h6 (v : E 2) : (sys p hp C).A 1 t (flat z) (u t (flat z)) v = 0 := rfl
    have h7 : (sys p hp C').A 0 t z (u t (flat z)) = (sys p hp C).A 0 t (flat z) (u t (flat z)) := rfl
    have h8 : flat (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := flat_e_zero
    rw [h4, h5, h6, h7, ContinuousLinearMap.comp_apply, h8]

/-- Local solutions of `∂₁U₀ = U₁ ∂₀U₀ + p₀(C, U)`, `∂₁U₁ = U₀ ∂₀U₁ + p₁(C, U)` with a parameter. -/
theorem exists_family [ProperSpace F] (hE : HyperbolicExistence) (hU : HyperbolicUniqueness)
    (hC : HyperbolicContinuation) {p : F × E 2 → E 2} (hp : ContDiff ℝ ∞ p) {D : F → E 2} (hD : ContDiff ℝ ∞ D)
    {R : ℝ} (hR : 0 < R) {C₀ : E 2 → F} (hC₀ : ContDiffOn ℝ ∞ C₀ (Metric.ball 0 R)) {W : Set (E 2)}
    (hW : IsOpen W) (hW₀ : ∀ x ∈ Metric.ball (0 : E 2) R, D (C₀ x) ∈ W) :
    ∃ r > 0, r < R ∧ ∃ U₀ : E 2 → E 2, ∀ (V : Set (ℝ × E 2)) (C : ℝ × E 2 → F), IsOpen V →
      ContDiffOn ℝ ∞ C V → (∀ x ∈ Metric.ball (0 : E 2) R, (0, x) ∈ V ∧ C (0, x) = C₀ x) →
      ∃ δ₀ > 0, ∃ U : ℝ × E 2 → E 2, ContDiffOn ℝ ∞ U (Ioo (-δ₀) δ₀ ×ˢ Metric.ball 0 r) ∧
        (∀ x ∈ Metric.ball (0 : E 2) r, U (0, x) = U₀ x) ∧
        ∀ δ ∈ Ioo (-δ₀) δ₀, ∀ x ∈ Metric.ball (0 : E 2) r, (δ, x) ∈ V ∧ U (δ, x) ∈ W ∧
          (x 1 = 0 → U (δ, x) = D (C (δ, x))) ∧
          ∀ i, fderiv ℝ U (δ, x) (0, e 1) i = U (δ, x) (sw i) * fderiv ℝ U (δ, x) (0, e 0) i +
            p (C (δ, x), U (δ, x)) i := by
  set η : ℝ := R / 2 with hη
  have hη0 : 0 < η := half_pos hR
  have hKc : IsCompact (square η) := isCompact_square hR
  have hKR : square η ⊆ Metric.ball 0 R := square_subset_ball hR
  obtain ⟨ψ, hψ, hψp, hψb, ρ, hρ, hρ'⟩ := exists_periodic_id hη0
  -- bounds at parameter `0`
  obtain ⟨B₁, hB₁⟩ := hKc.exists_bound_of_continuousOn (hC₀.continuousOn.mono hKR)
  obtain ⟨B₂, hB₂⟩ := hKc.exists_bound_of_continuousOn (f := fun x => fderiv ℝ C₀ x (e 0))
    (((hC₀.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).mono hKR).clm_apply continuousOn_const)
  set B : ℝ := max B₁ B₂ ⊔ 0 + 1 with hBdef
  have hB : 0 < B := by positivity
  have hb₁ : B₁ < B := by have := le_max_left B₁ B₂; have := le_max_left (max B₁ B₂) 0; linarith
  have hb₂ : B₂ < B := by have := le_max_right B₁ B₂; have := le_max_left (max B₁ B₂) 0; linarith
  -- the values of the data
  set S : Set (E 2) := (fun x => D (C₀ x)) '' square η with hS
  have hSc : IsCompact S := hKc.image_of_continuousOn (hD.continuous.comp_continuousOn (hC₀.continuousOn.mono hKR))
  have hSW : S ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact hW₀ x (hKR hx)
  obtain ⟨ε, hε, hεW⟩ := hSc.exists_thickening_subset_open hW hSW
  set N : Set F := D ⁻¹' Metric.thickening (ε / 2) S with hN
  have hNo : IsOpen N := Metric.isOpen_thickening.preimage hD.continuous
  have hNW {c : F} (hc : c ∈ N) {v : E 2} (hv : ∀ i, |v i - D c i| ≤ ε / 4) : v ∈ W := by
    obtain ⟨y, hy, hy'⟩ := Metric.mem_thickening_iff.1 hc
    refine hεW (Metric.mem_thickening_iff.2 ⟨y, hy, ?_⟩)
    have h1 : dist v (D c) ≤ ε / 2 := by
      rw [dist_eq_norm]
      refine (norm_le_add_abs _).trans ?_
      have := hv 0
      have := hv 1
      simp only [PiLp.sub_apply]
      linarith
    calc dist v y ≤ dist v (D c) + dist (D c) y := dist_triangle _ _ _
      _ < ε := by linarith
  have hgood (V : Set (ℝ × E 2)) (C : ℝ × E 2 → F) (hV : IsOpen V) (hCs : ContDiffOn ℝ ∞ C V)
      (h0 : ∀ x ∈ Metric.ball (0 : E 2) R, (0, x) ∈ V ∧ C (0, x) = C₀ x) :
      ∃ φ : ℝ → ℝ, Good η B V C φ ∧ (∀ τ, ∀ x ∈ square η, C (φ τ, x) ∈ N) ∧
        ∃ ρ > 0, ∀ s, |s| < ρ → φ s = s := by
    refine exists_good hKc hV hCs (fun x hx => (h0 x (hKR hx)).1) (fun x hx => ?_) (fun x hx => ?_) hNo
      (fun x hx => ?_)
    · rw [(h0 x (hKR hx)).2]
      exact (hB₁ x hx).trans_lt hb₁
    · have h1 := (hCs.contDiffAt (hV.mem_nhds (h0 x (hKR hx)).1)).differentiableAt (by simp)
      have h2 : HasFDerivAt (fun y => C (0, y)) _ x := h1.hasFDerivAt.comp x (hasFDerivAt_prodMk_right 0 x)
      have h3 : (fun y => C (0, y)) =ᶠ[𝓝 x] C₀ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (hKR hx)] with y hy
        exact (h0 y hy).2
      have h4 : fderiv ℝ C (0, x) (0, e 0) = fderiv ℝ C₀ x (e 0) := by
        rw [← h3.fderiv_eq, h2.fderiv]
        rfl
      rw [h4]
      exact (hB₂ x hx).trans_lt hb₂
    · rw [(h0 x (hKR hx)).2]
      exact Metric.self_subset_thickening (by positivity) S ⟨x, hx, rfl⟩
  obtain ⟨T, hT, hsol⟩ := exists_solution_good hE hU hC hp hD hψ hψp hψb hB (by positivity : 0 < ε / 4)
  -- the solution at parameter `0`
  obtain ⟨φ₀, hφ₀, -, -⟩ := hgood (univ ×ˢ Metric.ball 0 R) (fun q => C₀ q.2)
    (isOpen_univ.prod Metric.isOpen_ball) (hC₀.comp contDiffOn_snd fun q hq => hq.2)
    (fun x hx => ⟨⟨mem_univ _, hx⟩, rfl⟩)
  obtain ⟨u₀, hu₀, hu₀0, -⟩ := hsol _ _ _ hφ₀
  refine ⟨min (min ρ T) η, by positivity, (min_le_right _ _).trans_lt (half_lt_self hR),
    fun x => u₀ (x 1) (flat x), fun V C hV hCs h0 => ?_⟩
  obtain ⟨φ, hφ, hφN, δ₀, hδ₀, hδ₀'⟩ := hgood V C hV hCs h0
  obtain ⟨u, hu, hu0, huε⟩ := hsol _ _ _ hφ
  have hcoord {x : E 2} (hx : x ∈ Metric.ball (0 : E 2) (min (min ρ T) η)) (i : Fin 2) :
      |x i| < ρ ∧ |x i| < T ∧ |x i| < η := by
    have h1 := (abs_apply_le_norm x i).trans_lt (mem_ball_zero_iff.1 hx)
    exact ⟨h1.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      h1.trans_le ((min_le_left _ _).trans (min_le_right _ _)), h1.trans_le (min_le_right _ _)⟩
  have htime {x : E 2} (hx : x ∈ Metric.ball (0 : E 2) (min (min ρ T) η)) : x 1 ∈ Ioo (-T) T :=
    abs_lt.1 (hcoord hx 1).2.1
  have hsub {δ : ℝ} (hδ : δ ∈ Ioo (-δ₀) δ₀) {x : E 2} (hx : x ∈ Metric.ball (0 : E 2) (min (min ρ T) η)) :
      subst φ ψ (rot (δ, x)) = (δ, x) := by
    rw [rot_apply, subst]
    simp only [pt_zero, pt_one]
    rw [hδ₀' δ (abs_lt.2 hδ), hρ' _ (hcoord hx 0).1, hρ' _ (hcoord hx 1).1, pt_eta]
  refine ⟨δ₀, hδ₀, fun q => u (rot q).1 (rot q).2, ?_, fun x hx => ?_, fun δ hδ x hx => ?_⟩
  · exact hu.smooth.comp (g := fun q : ℝ × E 2 => u q.1 q.2) rot.contDiff.contDiffOn
      fun q hq => ⟨htime hq.2, mem_univ _⟩
  · have h1 := isSolution_flat (C' := hφ₀.coef hψ hψp hψb) hu (fun t z => by
      have hφ0 : φ 0 = 0 := hδ₀' 0 (by simpa using hδ₀)
      have h2 := (h0 (subst φ₀ ψ (t, z)).2 (hKR (subst_mem_square hψb _))).2
      change C₀ _ = C _
      rw [← h2, flat_apply]
      simp [subst, hφ0])
    have h2 := hU 2 2 _ (-T) T _ _ (by linarith) hT h1 hu₀ (by
      have hφ0 : φ 0 = 0 := hδ₀' 0 (by simpa using hδ₀)
      rw [hu₀0]
      funext z
      have h2 := (h0 (subst φ₀ ψ (0, z)).2 (hKR (subst_mem_square hψb _))).2
      rw [hu0]
      change D (C _) = D (C₀ _)
      rw [← h2, flat_apply]
      simp [subst, hφ0]) (x 1) (htime hx)
    have h3 := congrFun h2 (flat x)
    dsimp only at h3 ⊢
    rw [← h3, rot_apply]
    congr 1
    simp [flat_apply]
  · have hV' : (δ, x) ∈ V := by
      rw [← hsub hδ hx]
      exact hφ.subst_mem hψb _
    have hc : (hφ.coef hψ hψp hψb).c (rot (δ, x)).1 (rot (δ, x)).2 = C (δ, x) := by
      change C (subst φ ψ (rot (δ, x))) = _
      rw [hsub hδ hx]
    have ht : (rot (δ, x)).1 ∈ Ioo (-T) T := htime hx
    refine ⟨hV', ?_, fun hx1 => ?_, fun i => ?_⟩
    · refine hNW (hφN ((rot (δ, x)).2 1) _ (subst_mem_square (φ := φ) hψb (0, (rot (δ, x)).2))) fun i => ?_
      exact huε _ ht (rot (δ, x)).2 i
    · have h1 : (rot (δ, x)).1 = 0 := hx1
      change u (rot (δ, x)).1 (rot (δ, x)).2 = _
      rw [← hc, h1, hu0]
    · have hd := (contDiffAt_uncurry isOpen_Ioo hu.smooth (q := rot (δ, x)) ht).differentiableAt (by simp)
      have h1 : fderiv ℝ (fun q => u (rot q).1 (rot q).2) (δ, x) = _ :=
        (hd.hasFDerivAt.comp (δ, x) rot.hasFDerivAt).fderiv
      rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, rot_e_one, rot_e_zero,
        ← fderiv_cmp isOpen_Ioo hu.smooth ht, ← fderiv_cmp isOpen_Ioo hu.smooth ht,
        time_cmp isOpen_Ioo hu ht, hc]
      rfl

end SurfaceEmbedding.CodazziSystem
