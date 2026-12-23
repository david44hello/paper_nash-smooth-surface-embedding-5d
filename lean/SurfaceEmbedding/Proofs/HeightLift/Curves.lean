-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.HeightLift.ArcLength
public import SurfaceEmbedding.Proofs.HeightLift.Lines

@[expose] public section

/-!
# Curves on a surface, lifted to `M × ℝ`

A compact set `K` in `M × ℝ` that is locally the lift of a smooth curve of `M` is a finite union of
circles with smooth parametrizations. The factor `ℝ` separates the two branches of a level at a saddle.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- Near `P` the set `K` is the lift `c` of a smooth curve with a smooth inverse `g`. -/
def LocalLine (K : Set (M × ℝ)) (P : M × ℝ) : Prop :=
  ∃ (c : ℝ → M × ℝ) (g : M → ℝ), c 0 = P ∧
    (∀ᶠ x in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun x => (c x).1) x) ∧
    (∀ᶠ x in 𝓝 0, ContinuousAt c x) ∧ (∀ᶠ x in 𝓝 0, c x ∈ K) ∧
    (∀ᶠ q in 𝓝 P.1, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ g q) ∧ (∀ᶠ x in 𝓝 0, g (c x).1 = x) ∧
    ∀ᶠ Q in 𝓝 P, Q ∈ K → c (g Q.1) = Q

section Unit

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Germs of parametrizations of `K` by the arc length of `J`. -/
def UnitGerm (K : Set (M × ℝ)) (J : M → W) (γ : ℝ → M × ℝ) : Prop :=
  (∀ᶠ x in 𝓝 0, γ x ∈ K) ∧ (∀ᶠ x in 𝓝 0, ContinuousAt γ x) ∧
    (∀ᶠ x in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun x => (γ x).1) x) ∧
    ∀ᶠ x in 𝓝 0, ‖deriv (fun y => J (γ y).1) x‖ = 1

variable {K : Set (M × ℝ)} {J : M → W}

theorem UnitGerm.congr {γ γ' : ℝ → M × ℝ} (h : UnitGerm K J γ) (h' : γ =ᶠ[𝓝 0] γ') :
    UnitGerm K J γ' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 := h'.eventuallyEq_nhds
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [h1, h'] with x a b using b ▸ a
  · filter_upwards [h2, h5] with x a b using a.congr b
  · filter_upwards [h3, h5] with x a b
    exact a.congr_of_eventuallyEq (b.symm.fun_comp Prod.fst)
  · filter_upwards [h4, h5] with x a b
    rw [← a]
    exact congrArg _ (EventuallyEq.deriv_eq (b.symm.fun_comp fun P => J P.1))

theorem UnitGerm.shift {γ : ℝ → M × ℝ} (h : UnitGerm K J γ) :
    ∀ᶠ x in 𝓝 (0 : ℝ), UnitGerm K J fun y => γ (x + y) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  filter_upwards [h1.eventually_nhds, h2.eventually_nhds, h3.eventually_nhds, h4.eventually_nhds]
    with x a b c d
  refine ⟨(eventually_add_left x).mpr a, ?_, ?_, ?_⟩
  · filter_upwards [(eventually_add_left x).mpr b] with y hy
    exact ContinuousAt.comp (f := fun y => x + y) hy (by fun_prop)
  · filter_upwards [(eventually_add_left x).mpr c] with y hy
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) y (g := fun x => (γ x).1) (f := fun y => x + y) hy
      (contDiffAt_const.add contDiffAt_id).contMDiffAt
  · filter_upwards [(eventually_add_left x).mpr d] with y hy
    rw [← hy]
    exact congrArg _ (deriv_comp_const_add (f := fun y => J (γ y).1) x y)

theorem UnitGerm.neg {γ : ℝ → M × ℝ} (h : UnitGerm K J γ) : UnitGerm K J fun y => γ (-y) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hn : Tendsto (fun y : ℝ => -y) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  refine ⟨hn.eventually h1, ?_, ?_, ?_⟩
  · filter_upwards [hn.eventually h2] with y hy
    exact ContinuousAt.comp (f := fun y : ℝ => -y) hy (by fun_prop)
  · filter_upwards [hn.eventually h3] with y hy
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) y (g := fun x => (γ x).1) (f := fun y => -y) hy
      contDiffAt_id.neg.contMDiffAt
  · filter_upwards [hn.eventually h4] with y hy
    rw [← hy]
    have := deriv_comp_neg (f := fun y => J (γ y).1) y
    rw [show (fun y => J (γ (-y)).1) = fun y => (fun y => J (γ y).1) (-y) from rfl, this, norm_neg]

/-- An arc length coordinate near a point of `K`. -/
structure ArcCoord (K : Set (M × ℝ)) (J : M → W) (P : M × ℝ) (σ : ℝ → M × ℝ) (L : M → ℝ) : Prop where
  unit : UnitGerm K J σ
  zero : σ 0 = P
  smooth : ∀ᶠ q in 𝓝 P.1, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ L q
  left : ∀ᶠ x in 𝓝 0, L (σ x).1 = x
  right : ∀ᶠ Q in 𝓝 P, Q ∈ K → σ (L Q.1) = Q
  all : ∀ γ, UnitGerm K J γ → γ 0 = P →
    (∀ᶠ x in 𝓝 0, L (γ x).1 = x) ∨ ∀ᶠ x in 𝓝 0, L (γ x).1 = -x

/-- `J` is an immersion near `p`. -/
def ImmAt (J : M → W) (p : M) : Prop :=
  (∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 2) 𝓘(ℝ, W) ∞ J q) ∧ ∃ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M,
    p ∈ φ.source ∧ ∃ G : W → E 2, ContDiffAt ℝ ∞ G (J p) ∧ ∀ᶠ q in 𝓝 p, G (J q) = φ q

theorem exists_arcCoord [IsManifold (𝓡 2) ∞ M] {P : M × ℝ} (hP : LocalLine K P) (hJ : ImmAt J P.1) :
    ∃ σ L, ArcCoord K J P σ L := by
  obtain ⟨c, g, hc0, hcs, hcc, hcK, hgs, hgc, hcg⟩ := hP
  obtain ⟨hJs, φ, hφ, hPφ, G, hG, hGJ⟩ := hJ
  set j : ℝ → W := fun x => J (c x).1 with hj
  have hcM : ContinuousAt (fun x => (c x).1) 0 := hcs.self_of_nhds.continuousAt
  have hcM' : Tendsto (fun x => (c x).1) (𝓝 0) (𝓝 P.1) := by
    have := hcM.tendsto
    rwa [hc0] at this
  have hjs : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ j x := by
    filter_upwards [hcs, hcM'.eventually hJs] with x a b
    exact (ContMDiffAt.comp x (g := J) (f := fun x => (c x).1) b a).contDiffAt
  -- the velocity does not vanish
  have hv0 : deriv j 0 ≠ 0 := by
    intro h0
    have hj0 : HasDerivAt j 0 0 := h0 ▸ (hjs.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    have hJ0 : j 0 = J P.1 := by simp [hj, hc0]
    have d1 : HasDerivAt (fun x => G (j x)) 0 0 := by
      have h1 : HasFDerivAt G (fderiv ℝ G (j 0)) (j 0) :=
        ((hJ0 ▸ hG).differentiableAt (by simp)).hasFDerivAt
      have h2 := h1.comp_hasDerivAt 0 hj0
      rw [map_zero] at h2
      exact h2
    have hg1 : ContDiffAt ℝ ∞ (g ∘ φ.symm) (φ P.1) := by
      have h2 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ φ.symm (φ P.1) :=
        (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
          (φ.open_target.mem_nhds (φ.map_source hPφ))
      have h3 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ g (φ.symm (φ P.1)) := by
        rw [φ.left_inv hPφ]; exact hgs.self_of_nhds
      exact (ContMDiffAt.comp (φ P.1) h3 h2).contDiffAt
    have hGj : G (j 0) = φ P.1 := by rw [hJ0]; exact hGJ.self_of_nhds
    have d2 : HasDerivAt (fun x => (g ∘ φ.symm) (G (j x))) 0 0 := by
      have h1 := (hg1.differentiableAt (by simp)).hasFDerivAt
      rw [← hGj] at h1
      have h2 := h1.comp_hasDerivAt 0 d1
      rw [map_zero] at h2
      exact h2
    have d3 : HasDerivAt (fun x : ℝ => x) 0 0 := by
      refine d2.congr_of_eventuallyEq ?_
      filter_upwards [hgc, hcM'.eventually hGJ,
        hcM'.eventually (φ.open_source.mem_nhds hPφ)] with x a b d
      simp only [Function.comp_apply, hj]
      rw [b, φ.left_inv d, a]
    exact one_ne_zero ((hasDerivAt_id (0 : ℝ)).unique d3)
  set v : ℝ → ℝ := fun x => ‖deriv j x‖ with hv
  have hdj : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (deriv j) x := by
    filter_upwards [hjs] with x hx
    exact (hx.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hdj0 : ∀ᶠ x in 𝓝 0, deriv j x ≠ 0 :=
    hdj.self_of_nhds.continuousAt.eventually_ne hv0
  have hvs : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ v x := by
    filter_upwards [hdj, hdj0] with x a b using a.norm ℝ b
  have hvpos : ∀ᶠ x in 𝓝 0, 0 < v x := hdj0.mono fun x hx => norm_pos_iff.mpr hx
  obtain ⟨Λ, hΛ0, hΛs, hΛd⟩ := exists_primitive hvs
  obtain ⟨e, he, he0, hes, hes'⟩ := exists_local_inverse _ hΛs
    (hΛd.self_of_nhds.hasFDerivAt_equiv hvpos.self_of_nhds.ne')
  have he00 : e 0 = 0 := by rw [he, hΛ0]
  have h0t : (0 : ℝ) ∈ e.target := by rw [← he00]; exact e.map_source he0
  have hes0 : e.symm 0 = 0 := by
    conv_lhs => rw [← he00]
    exact e.left_inv he0
  have hect : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    have := (e.continuousAt_symm h0t).tendsto
    rwa [hes0] at this
  have hg0 : g P.1 = 0 := by
    have := hgc.self_of_nhds
    rwa [hc0] at this
  have hgt : Tendsto g (𝓝 P.1) (𝓝 0) := by
    have := hgs.self_of_nhds.continuousAt.tendsto
    rwa [hg0] at this
  have hfst : Tendsto (fun Q : M × ℝ => Q.1) (𝓝 P) (𝓝 P.1) := continuous_fst.continuousAt
  refine ⟨fun x => c (e.symm x), fun q => Λ (g q), ⟨?_, ?_, ?_, ?_⟩, by simp [hes0, hc0],
    ?_, ?_, ?_, ?_⟩
  · exact hect.eventually hcK
  · filter_upwards [hect.eventually hcc, e.open_target.mem_nhds h0t] with x a b
    exact ContinuousAt.comp (g := c) (f := e.symm) a (e.continuousAt_symm b)
  · filter_upwards [hect.eventually hcs, e.open_target.mem_nhds h0t] with x a b
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) x (g := fun x => (c x).1) (f := e.symm) a
      (hes' x b).contMDiffAt
  · filter_upwards [hect.eventually hjs, e.open_target.mem_nhds h0t, hect.eventually hΛd,
      hect.eventually hvpos] with x a b d f
    have d1 : HasDerivAt e.symm (v (e.symm x))⁻¹ x :=
      e.hasDerivAt_symm b f.ne' (by rw [he]; exact d)
    have d2 : HasDerivAt (fun y => j (e.symm y)) ((v (e.symm x))⁻¹ • deriv j (e.symm x)) x :=
      HasDerivAt.scomp x (a.differentiableAt (by simp)).hasDerivAt d1
    have d3 : deriv (fun y => J (c (e.symm y)).1) x = (v (e.symm x))⁻¹ • deriv j (e.symm x) := d2.deriv
    rw [d3, norm_smul, norm_inv, Real.norm_of_nonneg f.le]
    exact inv_mul_cancel₀ f.ne'
  · filter_upwards [hgs, hgt.eventually hΛs] with q a b
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) q (g := Λ) (f := g) b.contMDiffAt a
  · filter_upwards [hect.eventually hgc, e.open_target.mem_nhds h0t] with x a b
    rw [a, ← he, e.right_inv b]
  · filter_upwards [hcg, (hgt.comp hfst).eventually (e.open_source.mem_nhds he0)] with Q a b hQ
    simp only [Function.comp_apply] at b
    rw [← he, e.left_inv b, a hQ]
  · rintro γ ⟨h1, h2, h3, h4⟩ h0
    have hγt : Tendsto γ (𝓝 0) (𝓝 P) := by
      have := h2.self_of_nhds.tendsto
      rwa [h0] at this
    have hγM : Tendsto (fun x => (γ x).1) (𝓝 0) (𝓝 P.1) := hfst.comp hγt
    set y : ℝ → ℝ := fun x => g (γ x).1 with hy
    have hys : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ y x := by
      filter_upwards [h3, hγM.eventually hgs] with x a b
      exact (ContMDiffAt.comp x (g := g) (f := fun x => (γ x).1) b a).contDiffAt
    have hyt : Tendsto y (𝓝 0) (𝓝 0) := hgt.comp hγM
    have hγc : ∀ᶠ x in 𝓝 0, c (y x) = γ x := by
      filter_upwards [h1, hγt.eventually hcg] with x a b using b a
    refine eq_or_neg_of_abs_deriv (l := fun x => Λ (y x)) ?_ ?_ ?_
    · filter_upwards [hys, hyt.eventually hΛs] with x a b using b.comp x a
    · simp [hy, h0, hg0, hΛ0]
    · filter_upwards [hys, hyt.eventually hΛd, hyt.eventually hjs, hγc.eventually_nhds, h4]
        with x a b d f k
      have d1 := (a.differentiableAt (by simp)).hasDerivAt
      have d2 : HasDerivAt (fun x => Λ (y x)) (v (y x) * deriv y x) x := b.comp x d1
      have d3 : HasDerivAt (fun x => j (y x)) (deriv y x • deriv j (y x)) x :=
        HasDerivAt.scomp x (d.differentiableAt (by simp)).hasDerivAt d1
      have d4 : HasDerivAt (fun x => J (γ x).1) (deriv y x • deriv j (y x)) x := by
        refine d3.congr_of_eventuallyEq ?_
        filter_upwards [f] with z hz
        simp [hj, hz]
      rw [d4.deriv, norm_smul, Real.norm_eq_abs] at k
      rw [d2.deriv, abs_mul, abs_of_pos (show 0 < v (y x) from ?_), mul_comm]
      · exact k
      · refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
        rw [show ‖deriv j (y x)‖ = 0 from h.symm, mul_zero] at k
        exact zero_ne_one k

theorem UnitGerm.arc_eq {P : M × ℝ} {σ : ℝ → M × ℝ} {L : M → ℝ} (h : ArcCoord K J P σ L)
    {γ : ℝ → M × ℝ} (hγ : UnitGerm K J γ) (h0 : γ 0 = P) :
    (∀ᶠ x in 𝓝 0, γ x = σ x) ∨ ∀ᶠ x in 𝓝 0, γ x = σ (-x) := by
  have hγt : Tendsto γ (𝓝 0) (𝓝 P) := by
    have := hγ.2.1.self_of_nhds.tendsto
    rwa [h0] at this
  have h1 : ∀ᶠ x in 𝓝 0, σ (L (γ x).1) = γ x := by
    filter_upwards [hγ.1, hγt.eventually h.right] with x a b using b a
  rcases h.all γ hγ h0 with h2 | h2
  · left
    filter_upwards [h1, h2] with x a b
    rw [← a, b]
  · right
    filter_upwards [h1, h2] with x a b
    rw [← a, b]

/-- The unit speed parametrizations of a set that is locally a curve. -/
theorem lineSys [IsManifold (𝓡 2) ∞ M] (hK : ∀ P ∈ K, LocalLine K P) (hJ : ∀ P ∈ K, ImmAt J P.1) :
    LineSys K (UnitGerm K J) := by
  have hn : Tendsto (fun y : ℝ => -y) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  refine ⟨fun γ γ' => UnitGerm.congr, fun γ => UnitGerm.shift, fun γ => UnitGerm.neg, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro P hP
    obtain ⟨σ, L, h⟩ := exists_arcCoord (hK P hP) (hJ P hP)
    exact ⟨σ, h.unit, h.zero⟩
  · intro γ γ' h h' h0
    have hP := h.1.self_of_nhds
    obtain ⟨σ, L, hs⟩ := exists_arcCoord (hK _ hP) (hJ _ hP)
    rcases UnitGerm.arc_eq hs h rfl with h1 | h1 <;>
      rcases UnitGerm.arc_eq hs h' h0.symm with h2 | h2
    · left; filter_upwards [h1, h2] with x a b using b.trans a.symm
    · right; filter_upwards [hn.eventually h1, h2] with x a b using b.trans a.symm
    · right; filter_upwards [hn.eventually h1, h2] with x a b
      rw [a, b, neg_neg]
    · left; filter_upwards [h1, h2] with x a b using b.trans a.symm
  · intro γ h
    have hP := h.1.self_of_nhds
    obtain ⟨σ, L, hs⟩ := exists_arcCoord (hK _ hP) (hJ _ hP)
    have key : ∀ᶠ x in 𝓝 0, L (γ x).1 = x ∨ L (γ x).1 = -x := by
      rcases hs.all γ h rfl with h1 | h1
      · exact h1.mono fun x => Or.inl
      · exact h1.mono fun x => Or.inr
    rcases hs.all γ h rfl with h1 | h1 <;>
    · obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.mp h1
      refine ⟨r, hr, fun x hx y hy hxy => ?_⟩
      have hx' := h2 (show dist x 0 < r by rw [Real.dist_eq, sub_zero]; exact abs_lt.mpr hx)
      have hy' := h2 (show dist y 0 < r by rw [Real.dist_eq, sub_zero]; exact abs_lt.mpr hy)
      rw [hxy, hy'] at hx'
      linarith
  · exact fun γ h => h.2.1.self_of_nhds
  · exact fun γ h => h.1.self_of_nhds
  · intro γ h V hV
    have hP := h.1.self_of_nhds
    obtain ⟨σ, L, hs⟩ := exists_arcCoord (hK _ hP) (hJ _ hP)
    have hL0 : L (γ 0).1 = 0 := by
      have := hs.left.self_of_nhds
      rwa [hs.zero] at this
    have hLt : Tendsto (fun Q : M × ℝ => L Q.1) (𝓝 (γ 0)) (𝓝 0) := by
      have h1 := hs.smooth.self_of_nhds.continuousAt.tendsto
      rw [hL0] at h1
      exact h1.comp continuous_fst.continuousAt
    have hV' : ∀ᶠ x in 𝓝 0, γ x ∈ V := hV
    rw [mem_nhdsWithin_iff_eventually]
    rcases UnitGerm.arc_eq hs h rfl with h1 | h1
    · filter_upwards [hs.right, hLt.eventually h1, hLt.eventually hV'] with Q a b d hQ
      rwa [b, a hQ] at d
    · filter_upwards [hs.right, (hn.comp hLt).eventually h1, (hn.comp hLt).eventually hV'] with Q a b d hQ
      simp only [Function.comp_apply, neg_neg] at b d
      rwa [b, a hQ] at d

end Unit

/-- `K` is the disjoint union of the circles `γ i`, with periods `T i`. -/
structure Circles (K : Set (M × ℝ)) (ι : Type u) (γ : ι → ℝ → M × ℝ) (T : ι → ℝ) : Prop where
  pos : ∀ i, 0 < T i
  smooth : ∀ i x, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun x => (γ i x).1) x
  cont : ∀ i, Continuous (γ i)
  mem : ∀ i x, γ i x ∈ K
  cover : ∀ P ∈ K, ∃ i x, γ i x = P
  periodic : ∀ i (k : ℤ) x, γ i (x + k * T i) = γ i x
  inj : ∀ i j x y, γ i x = γ j y → i = j ∧ ∃ k : ℤ, y = x + k * T i
  inverse : ∀ i x₀, ∃ g : M → ℝ, (∀ᶠ q in 𝓝 (γ i x₀).1, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ g q) ∧
    (∀ᶠ x in 𝓝 x₀, g (γ i x).1 = x) ∧ ∀ᶠ Q in 𝓝 (γ i x₀), Q ∈ K → γ i (g Q.1) = Q

section Exists

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

/-- An immersion near a compact set. -/
theorem exists_immAt {A : Set M} (hA : IsCompact A) :
    ∃ (t : Finset M) (J : M → PiLp 2 fun _ : t => E 2), ∀ p ∈ A, ImmAt J p := by
  have f : ∀ p : M, SmoothBumpFunction (𝓡 2) p := fun p => Classical.arbitrary _
  obtain ⟨t, -, hAt⟩ := hA.elim_nhds_subcover (fun p => {q | f p =ᶠ[𝓝 q] 1})
    fun p _ => eventually_eventually_nhds.mpr (f p).eventuallyEq_one
  refine ⟨t, fun q => WithLp.toLp 2 fun i => f i q • extChartAt (𝓡 2) (i : M) q, fun p hp => ?_⟩
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ, PiLp 2 fun _ : t => E 2) ∞
      (fun q => WithLp.toLp 2 fun i : t => f i q • extChartAt (𝓡 2) (i : M) q) := by
    have h1 : ContMDiff (𝓡 2) 𝓘(ℝ, ∀ _ : t, E 2) ∞
        (fun q => fun i : t => f i q • extChartAt (𝓡 2) (i : M) q) := by
      refine contMDiff_pi_space.mpr fun i => ?_
      exact (f i).contMDiff_smul contMDiffOn_extChartAt
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : t => E 2).symm.contDiff.contMDiff).comp h1
  have hp' := hAt hp
  simp only [mem_iUnion] at hp'
  obtain ⟨i, hi, hpi⟩ := hp'
  have hpi' : f i =ᶠ[𝓝 p] 1 := hpi
  have hsrc : p ∈ (chartAt (E 2) i).source :=
    (f i).support_subset_source (by rw [Function.mem_support, hpi'.self_of_nhds]; exact one_ne_zero)
  refine ⟨Eventually.of_forall fun q => hs q, chartAt (E 2) i, IsManifold.chart_mem_maximalAtlas i,
    hsrc, fun w => w ⟨i, hi⟩, ?_, ?_⟩
  · exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : t => E 2) ⟨i, hi⟩).contDiff.contDiffAt
  · filter_upwards [hpi'] with q hq
    simp [hq]

theorem exists_circles_of_localLine {K : Set (M × ℝ)} (hK : IsCompact K)
    (hl : ∀ P ∈ K, LocalLine K P) :
    ∃ (ι : Type u) (_ : Finite ι) (γ : ι → ℝ → M × ℝ) (T : ι → ℝ), Circles K ι γ T := by
  obtain ⟨t, J, hJ⟩ := exists_immAt (hK.image continuous_fst)
  have hJ' : ∀ P ∈ K, ImmAt J P.1 := fun P hP => hJ _ ⟨P, hP, rfl⟩
  have S := lineSys hl hJ'
  obtain ⟨ι, hι, γ, T, h1, h2, h3, h4, h5⟩ := S.exists_circles hK
  refine ⟨ι, hι, γ, T, h1, ?_, ?_, ?_, h3, h4, h5, ?_⟩
  · intro i x
    have h6 := (h2 i x).2.2.1.self_of_nhds
    have h7 := ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) x (g := fun y => (γ i (x + y)).1)
      (f := fun y => y - x) (by rw [sub_self]; exact h6) (contDiffAt_id.sub contDiffAt_const).contMDiffAt
    refine h7.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp
  · exact fun i => continuous_iff_continuousAt.mpr fun x => S.at_cont (h2 i x)
  · exact fun i x => S.at_mem (h2 i x)
  · intro i x₀
    have hP : γ i x₀ ∈ K := S.at_mem (h2 i x₀)
    obtain ⟨σ, L, hs⟩ := exists_arcCoord (hl _ hP) (hJ' _ hP)
    have h0 : (fun y => γ i (x₀ + y)) 0 = γ i x₀ := by simp
    have hγt : ContinuousAt (γ i) x₀ := S.at_cont (h2 i x₀)
    have hL0 : L (γ i x₀).1 = 0 := by
      have := hs.left.self_of_nhds
      rwa [hs.zero] at this
    have hLt : Tendsto (fun Q : M × ℝ => L Q.1) (𝓝 (γ i x₀)) (𝓝 0) := by
      have h1 := hs.smooth.self_of_nhds.continuousAt.tendsto
      rw [hL0] at h1
      exact h1.comp continuous_fst.continuousAt
    have hn : Tendsto (fun y : ℝ => -y) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    have hsign : ∃ s : ℝ, s * s = 1 ∧ ∀ᶠ x in 𝓝 0, L (γ i (x₀ + x)).1 = s * x := by
      rcases hs.all _ (h2 i x₀) h0 with h6 | h6
      · exact ⟨1, by norm_num, by simpa using h6⟩
      · exact ⟨-1, by norm_num, by simpa using h6⟩
    obtain ⟨s, hs1, hs2⟩ := hsign
    refine ⟨fun q => x₀ + s * L q, ?_, ?_, ?_⟩
    · filter_upwards [hs.smooth] with q hq
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) q (g := fun y => x₀ + s * y) (f := L)
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).contMDiffAt hq
    · rw [← eventually_add_left x₀]
      filter_upwards [hs2] with x hx
      rw [hx, ← mul_assoc, hs1, one_mul]
    · have h7 : Tendsto (fun Q : M × ℝ => s * L Q.1) (𝓝 (γ i x₀)) (𝓝 0) := by
        simpa using hLt.const_mul s
      have h8 : ∀ᶠ x in 𝓝 0, UnitGerm K J (fun y => γ i (x₀ + y)) → γ i (x₀ + x) = σ (s * x) := by
        have hγ0 : Tendsto (fun x => γ i (x₀ + x)) (𝓝 0) (𝓝 (γ i x₀)) := by
          have h9 : Tendsto (fun x : ℝ => x₀ + x) (𝓝 0) (𝓝 x₀) := by
            simpa using (continuous_const.add continuous_id).tendsto (0 : ℝ) (f := fun x : ℝ => x₀ + x)
          exact hγt.tendsto.comp h9
        filter_upwards [hs2, hγ0.eventually hs.right] with x a b _
        rw [← a]
        exact (b (S.at_mem (h2 i _))).symm
      filter_upwards [hs.right, h7.eventually h8] with Q a b hQ
      rw [b (h2 i x₀), ← mul_assoc, hs1, one_mul, a hQ]

end Exists

end SurfaceEmbedding.HeightLift
