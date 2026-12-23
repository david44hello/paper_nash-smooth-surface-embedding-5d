-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.HeightLift.Strips

@[expose] public section

/-!
# The component of a level at a saddle

It is described by coordinates `(x, y)` at the saddle in which it is the union of the two axes, and by
two arcs with parameters in `(0, 1)`. Near the ends the parameters agree with the coordinates. There
are two ways to join the four half axes, up to a change of the sign of one coordinate.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The part `K₀` of the level `c` at the saddle `s`, with coordinates and arcs. -/
structure SadData (h : M → ℝ) (c : ℝ) (s : M) (x y : M → ℝ) (A B : ℝ → ℝ) (σ : ℝ) (K₀ : Set M)
    (β : Fin 2 → ℝ → M) : Prop where
  level : h s = c
  x0 : x s = 0
  y0 : y s = 0
  xs : ∀ᶠ q in 𝓝 s, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ x q
  ys : ∀ᶠ q in 𝓝 s, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ y q
  chart : ∃ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, s ∈ φ.source ∧ ∃ G : ℝ × ℝ → E 2,
    (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ G z) ∧ ∀ᶠ q in 𝓝 s, G (x q, y q) = φ q
  As : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ A t
  A0 : A 0 = 0
  Ad : 0 < deriv A 0
  Bs : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ B t
  B0 : B 0 = 0
  Bd : 0 < deriv B 0
  sgn : σ = 1 ∨ σ = -1
  height : ∀ᶠ q in 𝓝 s, h q - c = σ * (A (x q) * B (y q))
  compact : IsCompact K₀
  sub : ∀ q ∈ K₀, h q = c
  mem : s ∈ K₀
  βs : ∀ k t, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (β k) t
  βmem : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, β k t ∈ K₀ ∧ β k t ≠ s
  βinj : ∀ k l, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1, β k t = β l t' → k = l ∧ t = t'
  cover : ∀ q ∈ K₀, q ≠ s → ∃ k, ∃ t ∈ Ioo (0 : ℝ) 1, β k t = q
  inverse : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ g : M → ℝ,
    (∀ᶠ q in 𝓝 (β k t), ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ g q) ∧
      ∀ᶠ q in 𝓝 (β k t), h q = c → g q ∈ Ioo (0 : ℝ) 1 ∧ β k (g q) = q

/-- The arcs join a half axis of one coordinate to a half axis of the other one. -/
def NearI (h : M → ℝ) (c : ℝ) (s : M) (x y : M → ℝ) (β : Fin 2 → ℝ → M) : Prop :=
  ∀ᶠ q in 𝓝 s, h q = c → q ≠ s →
    (y q = 0 ∧ x q ∈ Ioo (0 : ℝ) 1 ∧ β 0 (x q) = q) ∨
    (y q = 0 ∧ x q ∈ Ioo (-1 : ℝ) 0 ∧ β 1 (1 + x q) = q) ∨
    (x q = 0 ∧ y q ∈ Ioo (0 : ℝ) 1 ∧ β 1 (y q) = q) ∨
    (x q = 0 ∧ y q ∈ Ioo (-1 : ℝ) 0 ∧ β 0 (1 + y q) = q)

/-- Each arc joins the two halves of one axis. -/
def NearII (h : M → ℝ) (c : ℝ) (s : M) (x y : M → ℝ) (β : Fin 2 → ℝ → M) : Prop :=
  ∀ᶠ q in 𝓝 s, h q = c → q ≠ s →
    (y q = 0 ∧ x q ∈ Ioo (0 : ℝ) 1 ∧ β 0 (x q) = q) ∨
    (y q = 0 ∧ x q ∈ Ioo (-1 : ℝ) 0 ∧ β 0 (1 + x q) = q) ∨
    (x q = 0 ∧ y q ∈ Ioo (0 : ℝ) 1 ∧ β 1 (y q) = q) ∨
    (x q = 0 ∧ y q ∈ Ioo (-1 : ℝ) 0 ∧ β 1 (1 + y q) = q)

/-- The coordinate of a curve through `s` as a function of its parameter, and the inverse function. -/
theorem exists_axis [IsManifold (𝓡 2) ∞ M] {s : M} {δ : ℝ → M} {a g : M → ℝ} {j : ℝ → M} {θ Λ : ℝ}
    (hΛ : 0 < Λ) (h0 : δ 0 = s) (ha0 : a s = 0)
    (hδ : ∀ t, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ δ t)
    (ha : ∀ᶠ q in 𝓝 s, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ a q)
    (hg : ∀ᶠ q in 𝓝 s, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ g q)
    (hj : ∀ᶠ u in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ j u) (hja : ∀ᶠ t in 𝓝 0, j (a (δ t)) = δ t)
    (hgδ : ∀ᶠ t in 𝓝 0, g (δ t) = θ + Λ * t) :
    ∃ (σ : ℝ) (A D : ℝ → ℝ), (σ = 1 ∨ σ = -1) ∧ (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ A t) ∧
      (∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ D u) ∧ A 0 = 0 ∧ D 0 = 0 ∧ 0 < deriv A 0 ∧
      (∀ᶠ t in 𝓝 0, a (δ t) = σ * A t) ∧ ∀ᶠ u in 𝓝 0, σ * A (D u) = u := by
  have hδt : Tendsto δ (𝓝 0) (𝓝 s) := by
    have := (hδ 0).continuousAt.tendsto
    rwa [h0] at this
  set F : ℝ → ℝ := fun t => a (δ t) with hF
  have hF0 : F 0 = 0 := by simp [hF, h0, ha0]
  have hFs : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ F t := by
    filter_upwards [hδt.eventually ha] with t h1
    exact (ContMDiffAt.comp t (g := a) (f := δ) h1 (hδ t)).contDiffAt
  have hFd := (hFs.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have hne : deriv F 0 ≠ 0 := by
    intro h1
    rw [h1] at hFd
    have hj0 : j 0 = s := by
      have := hja.self_of_nhds
      rwa [h0, ha0] at this
    have hgj : ContDiffAt ℝ ∞ (fun u => g (j u)) 0 := by
      refine (ContMDiffAt.comp (0 : ℝ) (g := g) (f := j) ?_ hj.self_of_nhds).contDiffAt
      rw [hj0]; exact hg.self_of_nhds
    have h2 := (hgj.differentiableAt (by simp)).hasDerivAt
    rw [← hF0] at h2
    have h3 : HasDerivAt (fun t => g (j (F t))) 0 0 := by
      have := HasDerivAt.comp (0 : ℝ) h2 hFd
      rw [mul_zero] at this
      exact this
    have h4 : HasDerivAt (fun t : ℝ => θ + Λ * t) 0 0 := by
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [hja, hgδ] with t h5 h6
      simp only [hF, h5, h6]
    have h5 : HasDerivAt (fun t : ℝ => θ + Λ * t) Λ 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul Λ).const_add θ
      rw [mul_one] at this
      exact this
    exact hΛ.ne (h4.unique h5)
  obtain ⟨σ, hσ, hσF⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * deriv F 0 := by
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  obtain ⟨e, he, he0, -, hes⟩ := exists_local_inverse _ hFs (hFd.hasFDerivAt_equiv hne)
  have h0t : (0 : ℝ) ∈ e.target := by
    rw [← hF0, ← he]; exact e.map_source he0
  have hD0 : e.symm 0 = 0 := by
    conv_lhs => rw [← hF0, ← he]
    exact e.left_inv he0
  refine ⟨σ, fun t => σ * F t, e.symm, hσ, ?_, ?_, by simp [hF0], hD0, ?_, ?_, ?_⟩
  · filter_upwards [hFs] with t h1 using contDiffAt_const.mul h1
  · filter_upwards [e.open_target.mem_nhds h0t] with u hu using hes u hu
  · rw [deriv_const_mul _ (hFs.self_of_nhds.differentiableAt (by simp))]
    exact hσF
  · refine Eventually.of_forall fun t => ?_
    simp only [hF]
    linear_combination (-a (δ t)) * hσσ
  · filter_upwards [e.open_target.mem_nhds h0t] with u hu
    have : F (e.symm u) = u := by rw [← he]; exact e.right_inv hu
    rw [this]
    linear_combination u * hσσ

section Main

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] {h : M → ℝ} {c : ℝ} {s : M} {a b : M → ℝ}
  {ψ : ℝ × ℝ → M} {K : Set (M × ℝ)}

/-- The data at a saddle from two arcs of the lifted level. -/
theorem mkData (H : SadCh h c s a b ψ) (HK : Lifted h c s a b ψ K) {ι : Type u}
    {γ : ι → ℝ → M × ℝ} {T : ι → ℝ} (C : Circles K ι γ T) {i j : ι} {θ η θ' η' Λ : ℝ}
    (hi : γ i θ = (s, 1)) (hj : γ j η = (s, 0)) (h1 : θ < θ') (h1T : θ' ≤ θ + T i) (h1Λ : θ' - θ ≤ Λ)
    (h2 : η < η') (h2T : η' ≤ η + T j) (h2Λ : η' - η ≤ Λ)
    (s1 : ∀ x ∈ Ioo θ θ', (γ i x).1 ≠ s) (s2 : ∀ x ∈ Ioo η η', (γ j x).1 ≠ s)
    (hd : ∀ x ∈ Ioo θ θ', ∀ x' ∈ Ioo η η', (γ i x).1 ≠ (γ j x').1)
    (hcov : ∀ q ∈ Prod.fst '' (range (γ i) ∪ range (γ j)), q ≠ s →
      (∃ x ∈ Ioo θ θ', (γ i x).1 = q) ∨ ∃ x ∈ Ioo η η', (γ j x).1 = q) :
    ∃ x y A B σ β, SadData h c s x y A B σ (Prod.fst '' (range (γ i) ∪ range (γ j))) β ∧
      (((∀ t, γ i (θ' + t) = γ j (η + t)) ∧ (∀ t, γ j (η' + t) = γ i (θ + t)) → NearI h c s x y β) ∧
        ((∀ t, γ i (θ' + t) = γ i (θ + t)) ∧ (∀ t, γ j (η' + t) = γ j (η + t)) →
          NearII h c s x y β)) := by
  have hΛ : 0 < Λ := by linarith
  have i1 : Tendsto (fun x : ℝ => ((x, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : ℝ)).continuousAt
  have i2 : Tendsto (fun x : ℝ => ((0, x) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_right (0 : ℝ)).continuousAt
  have hγs : ∀ k (ρ t : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t => (γ k (ρ + Λ * t)).1) t := by
    intro k ρ t
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) t (g := fun x => (γ k x).1) (f := fun t => ρ + Λ * t)
      (C.smooth k _) ?_
    exact (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).contMDiffAt
  have hlin : ∀ ρ : ℝ, Tendsto (fun t : ℝ => ρ + Λ * t) (𝓝 0) (𝓝 ρ) := by
    intro ρ
    have : ContinuousAt (fun t : ℝ => ρ + Λ * t) 0 := by fun_prop
    simpa [ContinuousAt] using this
  have hγt : ∀ k (ρ : ℝ), Tendsto (fun t : ℝ => γ k (ρ + Λ * t)) (𝓝 0) (𝓝 (γ k ρ)) := fun k ρ =>
    ((C.cont k).tendsto ρ).comp (hlin ρ)
  -- the two axes
  have b1 : ∀ᶠ t in 𝓝 0, b (γ i (θ + Λ * t)).1 = 0 := by
    obtain ⟨z, -, -, -, h3⟩ := HK.topLine
    filter_upwards [(hi ▸ hγt i θ).eventually h3] with t h4 using (h4 (C.mem i _)).1
  have a1 : ∀ᶠ t in 𝓝 0, a (γ j (η + Λ * t)).1 = 0 := by
    filter_upwards [(hj ▸ hγt j η).eventually HK.botLine.2] with t h4 using (h4 (C.mem j _)).1
  have hγM : ∀ k (ρ : ℝ) {z : ℝ}, γ k ρ = (s, z) →
      Tendsto (fun t : ℝ => (γ k (ρ + Λ * t)).1) (𝓝 0) (𝓝 s) := by
    intro k ρ z hz
    have := (continuous_fst.tendsto (γ k ρ)).comp (hγt k ρ)
    rwa [hz] at this
  obtain ⟨g₁, g1s, g1x, -⟩ := C.inverse i θ
  obtain ⟨g₂, g2s, g2x, -⟩ := C.inverse j η
  rw [hi] at g1s
  rw [hj] at g2s
  obtain ⟨σ₁, A, D₁, hσ₁, hAs, hD1s, hA0, hD10, hAd, hAa, hAD⟩ := exists_axis (s := s)
    (δ := fun t => (γ i (θ + Λ * t)).1) (a := a) (g := g₁) (j := fun u => ψ (u, 0)) (θ := θ) hΛ
    (by simp [hi]) H.a0 (hγs i θ) H.as g1s
    (by
      filter_upwards [i1.eventually H.ψs] with u hu
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) u (g := ψ) (f := fun x : ℝ => ((x, 0) : ℝ × ℝ)) hu
        (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt)
    (by
      filter_upwards [b1, (hγM i θ hi).eventually H.left] with t h3 h4
      rwa [h3] at h4)
    ((hlin θ).eventually g1x)
  obtain ⟨σ₂, B, D₂, hσ₂, hBs, hD2s, hB0, hD20, hBd, hBb, hBD⟩ := exists_axis (s := s)
    (δ := fun t => (γ j (η + Λ * t)).1) (a := b) (g := g₂) (j := fun u => ψ (0, u)) (θ := η) hΛ
    (by simp [hj]) H.b0 (hγs j η) H.bs g2s
    (by
      filter_upwards [i2.eventually H.ψs] with u hu
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) u (g := ψ) (f := fun x : ℝ => ((0, x) : ℝ × ℝ)) hu
        (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt)
    (by
      filter_upwards [a1, (hγM j η hj).eventually H.left] with t h3 h4
      rwa [h3] at h4)
    ((hlin η).eventually g2x)
  have hat : Tendsto a (𝓝 s) (𝓝 0) := by
    have := H.as.self_of_nhds.continuousAt.tendsto
    rwa [H.a0] at this
  have hbt : Tendsto b (𝓝 s) (𝓝 0) := by
    have := H.bs.self_of_nhds.continuousAt.tendsto
    rwa [H.b0] at this
  have hD1t : Tendsto D₁ (𝓝 0) (𝓝 0) := by
    have := hD1s.self_of_nhds.continuousAt.tendsto
    rwa [hD10] at this
  have hD2t : Tendsto D₂ (𝓝 0) (𝓝 0) := by
    have := hD2s.self_of_nhds.continuousAt.tendsto
    rwa [hD20] at this
  -- points of the level near the saddle are on the axes
  have ax1 : ∀ᶠ q in 𝓝 s, b q = 0 → (γ i (θ + Λ * D₁ (a q))).1 = q := by
    filter_upwards [(hD1t.comp hat).eventually hAa, hat.eventually hAD, H.left,
      (hD1t.comp hat).eventually b1, ((hγM i θ hi).comp (hD1t.comp hat)).eventually H.left]
      with q k1 k2 k3 k4 k5 k6
    simp only [Function.comp_apply] at k1 k4 k5
    rw [k4, k1, k2] at k5
    rw [← k5, ← k6, k3]
  have ax2 : ∀ᶠ q in 𝓝 s, a q = 0 → (γ j (η + Λ * D₂ (b q))).1 = q := by
    filter_upwards [(hD2t.comp hbt).eventually hBb, hbt.eventually hBD, H.left,
      (hD2t.comp hbt).eventually a1, ((hγM j η hj).comp (hD2t.comp hbt)).eventually H.left]
      with q k1 k2 k3 k4 k5 k6
    simp only [Function.comp_apply] at k1 k4 k5
    rw [k4, k1, k2] at k5
    rw [← k5, ← k6, k3]
  obtain ⟨β₀, ε₀, e0, e0', u1, u2, u3, u4, u5, u6, u7⟩ := exists_strip HK C h1 h1T h1Λ s1
  obtain ⟨β₁, ε₁, e1, e1', w1, w2, w3, w4, w5, w6, w7⟩ := exists_strip HK C h2 h2T h2Λ s2
  have hσσ₁ : σ₁ * σ₁ = 1 := by rcases hσ₁ with h | h <;> rw [h] <;> norm_num
  have hσσ₂ : σ₂ * σ₂ = 1 := by rcases hσ₂ with h | h <;> rw [h] <;> norm_num
  have hcompact : IsCompact (Prod.fst '' (range (γ i) ∪ range (γ j))) := by
    have hr : ∀ k, IsCompact (range (γ k)) := by
      intro k
      have : range (γ k) = γ k '' Icc 0 (T k) := by
        refine Subset.antisymm ?_ (image_subset_range _ _)
        rintro _ ⟨x, rfl⟩
        obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico (C.pos k) x 0
        refine ⟨x + m • T k, ⟨hm.1, by linarith [hm.2]⟩, ?_⟩
        rw [zsmul_eq_mul]
        exact C.periodic k m x
      rw [this]
      exact isCompact_Icc.image (C.cont k)
    exact ((hr i).union (hr j)).image continuous_fst
  have hαc : ∀ᶠ q in 𝓝 s, D₁ (a q) ∈ Ioo (-ε₀) ε₀ ∧ D₁ (a q) ∈ Ioo (-ε₁) ε₁ :=
    ((hD1t.comp hat).eventually (Ioo_mem_nhds (neg_lt_zero.mpr e0) e0)).and
      ((hD1t.comp hat).eventually (Ioo_mem_nhds (neg_lt_zero.mpr e1) e1))
  have hβc : ∀ᶠ q in 𝓝 s, D₂ (b q) ∈ Ioo (-ε₀) ε₀ ∧ D₂ (b q) ∈ Ioo (-ε₁) ε₁ :=
    ((hD2t.comp hbt).eventually (Ioo_mem_nhds (neg_lt_zero.mpr e0) e0)).and
      ((hD2t.comp hbt).eventually (Ioo_mem_nhds (neg_lt_zero.mpr e1) e1))
  refine ⟨fun q => D₁ (a q), fun q => D₂ (b q), A, B, σ₁ * σ₂, ![β₀, β₁], ?_, ?_, ?_⟩
  · refine ⟨H.level, by simp [H.a0, hD10], by simp [H.b0, hD20], ?_, ?_, ?_, hAs, hA0, hAd, hBs, hB0,
      hBd, ?_, ?_, hcompact, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [H.as, hat.eventually hD1s] with q k1 k2
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) q (g := D₁) (f := a) k2.contMDiffAt k1
    · filter_upwards [H.bs, hbt.eventually hD2s] with q k1 k2
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) q (g := D₂) (f := b) k2.contMDiffAt k1
    · refine ⟨chartAt (E 2) s, IsManifold.chart_mem_maximalAtlas s, mem_chart_source _ s,
        fun z => chartAt (E 2) s (ψ (σ₁ * A z.1, σ₂ * B z.2)), ?_, ?_⟩
      · have hψ0 : ψ 0 = s := by
          have := H.left.self_of_nhds
          rwa [H.a0, H.b0] at this
        have m1 : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (σ₁ * A z.1, σ₂ * B z.2)) z := by
          filter_upwards [(continuous_fst.tendsto (0 : ℝ × ℝ)).eventually hAs,
            (continuous_snd.tendsto (0 : ℝ × ℝ)).eventually hBs] with z k1 k2
          exact (contDiffAt_const.mul (k1.comp z contDiffAt_fst)).prodMk
            (contDiffAt_const.mul (k2.comp z contDiffAt_snd))
        have m2 : Tendsto (fun z : ℝ × ℝ => (σ₁ * A z.1, σ₂ * B z.2)) (𝓝 0) (𝓝 0) := by
          have := m1.self_of_nhds.continuousAt.tendsto
          simp only [Prod.fst_zero, Prod.snd_zero, hA0, hB0, mul_zero] at this
          exact this
        have m3 : ∀ᶠ z in 𝓝 0, ψ z ∈ (chartAt (E 2) s).source :=
          H.ψs.self_of_nhds.continuousAt.eventually_mem
            ((chartAt (E 2) s).open_source.mem_nhds (by rw [hψ0]; exact mem_chart_source _ s))
        filter_upwards [m1, m2.eventually H.ψs, m2.eventually m3] with z k1 k2 k3
        have k4 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt (E 2) s) (ψ (σ₁ * A z.1, σ₂ * B z.2)) :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas s)).contMDiffAt
            ((chartAt (E 2) s).open_source.mem_nhds k3)
        have k5 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun z : ℝ × ℝ => ψ (σ₁ * A z.1, σ₂ * B z.2)) z :=
          ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) z (g := ψ)
            (f := fun z : ℝ × ℝ => (σ₁ * A z.1, σ₂ * B z.2)) k2 k1.contMDiffAt
        exact (ContMDiffAt.comp (I' := 𝓡 2) z (g := chartAt (E 2) s) k4 k5).contDiffAt
      · filter_upwards [hat.eventually hAD, hbt.eventually hBD, H.left] with q k1 k2 k3
        simp only [k1, k2, k3]
    · rcases hσ₁ with k | k <;> rcases hσ₂ with k' | k' <;> simp [k, k']
    · filter_upwards [hat.eventually hAD, hbt.eventually hBD, H.height] with q k1 k2 k3
      rw [k3]
      conv_lhs => rw [← k1, ← k2]
      ring
    · rintro _ ⟨P, hP, rfl⟩
      rcases hP with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact HK.level _ (C.mem i x)
      · exact HK.level _ (C.mem j x)
    · exact ⟨γ i θ, Or.inl ⟨θ, rfl⟩, by rw [hi]⟩
    · intro k t
      fin_cases k
      · exact u1 t
      · exact w1 t
    · intro k t ht
      fin_cases k
      · obtain ⟨x, hx, hxe⟩ := u2 t ht
        change β₀ t ∈ _ ∧ β₀ t ≠ s
        rw [hxe]
        exact ⟨⟨γ i x, Or.inl ⟨x, rfl⟩, rfl⟩, s1 x hx⟩
      · obtain ⟨x, hx, hxe⟩ := w2 t ht
        change β₁ t ∈ _ ∧ β₁ t ≠ s
        rw [hxe]
        exact ⟨⟨γ j x, Or.inr ⟨x, rfl⟩, rfl⟩, s2 x hx⟩
    · intro k l t ht t' ht' he
      fin_cases k <;> fin_cases l
      · exact ⟨rfl, u4 ht ht' he⟩
      · exfalso
        obtain ⟨x, hx, hxe⟩ := u2 t ht
        obtain ⟨x', hx', hxe'⟩ := w2 t' ht'
        exact hd x hx x' hx' (hxe.symm.trans (he.trans hxe'))
      · exfalso
        obtain ⟨x, hx, hxe⟩ := w2 t ht
        obtain ⟨x', hx', hxe'⟩ := u2 t' ht'
        exact hd x' hx' x hx (hxe'.symm.trans (he.symm.trans hxe))
      · exact ⟨rfl, w4 ht ht' he⟩
    · intro q hq hqs
      rcases hcov q hq hqs with ⟨x, hx, hxe⟩ | ⟨x, hx, hxe⟩
      · obtain ⟨t, ht, hte⟩ := u3 x hx
        exact ⟨0, t, ht, hte.trans hxe⟩
      · obtain ⟨t, ht, hte⟩ := w3 x hx
        exact ⟨1, t, ht, hte.trans hxe⟩
    · intro k t ht
      fin_cases k
      · exact u5 t ht
      · exact w5 t ht
  · rintro ⟨p1, p2⟩
    filter_upwards [ax1, ax2, H.height, hαc, hβc] with q k1 k2 k3 k4 k5 k6 k7
    have hab : a q * b q = 0 := by rw [← k3, k6, sub_self]
    rcases mul_eq_zero.mp hab with k8 | k8
    · -- on the second axis
      have k9 := k2 k8
      have hx0 : D₁ (a q) = 0 := by rw [k8, hD10]
      rcases lt_trichotomy (D₂ (b q)) 0 with k10 | k10 | k10
      · refine Or.inr (Or.inr (Or.inr ⟨hx0, ⟨by linarith [k5.1.1], k10⟩, ?_⟩))
        change β₀ (1 + D₂ (b q)) = q
        rw [u7 _ (by linarith [k5.1.1]), show θ' + Λ * (1 + D₂ (b q) - 1) = θ' + Λ * D₂ (b q) by ring, p1]
        exact k9
      · exfalso
        rw [k10, mul_zero, add_zero, hj] at k9
        exact k7 k9.symm
      · refine Or.inr (Or.inr (Or.inl ⟨hx0, ⟨k10, by linarith [k5.2.2]⟩, ?_⟩))
        change β₁ (D₂ (b q)) = q
        rw [w6 _ k5.2.2.le]
        exact k9
    · -- on the first axis
      have k9 := k1 k8
      have hy0 : D₂ (b q) = 0 := by rw [k8, hD20]
      rcases lt_trichotomy (D₁ (a q)) 0 with k10 | k10 | k10
      · refine Or.inr (Or.inl ⟨hy0, ⟨by linarith [k4.2.1], k10⟩, ?_⟩)
        change β₁ (1 + D₁ (a q)) = q
        rw [w7 _ (by linarith [k4.2.1]), show η' + Λ * (1 + D₁ (a q) - 1) = η' + Λ * D₁ (a q) by ring, p2]
        exact k9
      · exfalso
        rw [k10, mul_zero, add_zero, hi] at k9
        exact k7 k9.symm
      · refine Or.inl ⟨hy0, ⟨k10, by linarith [k4.1.2]⟩, ?_⟩
        change β₀ (D₁ (a q)) = q
        rw [u6 _ k4.1.2.le]
        exact k9
  · rintro ⟨p1, p2⟩
    filter_upwards [ax1, ax2, H.height, hαc, hβc] with q k1 k2 k3 k4 k5 k6 k7
    have hab : a q * b q = 0 := by rw [← k3, k6, sub_self]
    rcases mul_eq_zero.mp hab with k8 | k8
    · have k9 := k2 k8
      have hx0 : D₁ (a q) = 0 := by rw [k8, hD10]
      rcases lt_trichotomy (D₂ (b q)) 0 with k10 | k10 | k10
      · refine Or.inr (Or.inr (Or.inr ⟨hx0, ⟨by linarith [k5.1.1], k10⟩, ?_⟩))
        change β₁ (1 + D₂ (b q)) = q
        rw [w7 _ (by linarith [k5.2.1]), show η' + Λ * (1 + D₂ (b q) - 1) = η' + Λ * D₂ (b q) by ring, p2]
        exact k9
      · exfalso
        rw [k10, mul_zero, add_zero, hj] at k9
        exact k7 k9.symm
      · refine Or.inr (Or.inr (Or.inl ⟨hx0, ⟨k10, by linarith [k5.2.2]⟩, ?_⟩))
        change β₁ (D₂ (b q)) = q
        rw [w6 _ k5.2.2.le]
        exact k9
    · have k9 := k1 k8
      have hy0 : D₂ (b q) = 0 := by rw [k8, hD20]
      rcases lt_trichotomy (D₁ (a q)) 0 with k10 | k10 | k10
      · refine Or.inr (Or.inl ⟨hy0, ⟨by linarith [k4.1.1], k10⟩, ?_⟩)
        change β₀ (1 + D₁ (a q)) = q
        rw [u7 _ (by linarith [k4.1.1]), show θ' + Λ * (1 + D₁ (a q) - 1) = θ' + Λ * D₁ (a q) by ring, p1]
        exact k9
      · exfalso
        rw [k10, mul_zero, add_zero, hi] at k9
        exact k7 k9.symm
      · refine Or.inl ⟨hy0, ⟨k10, by linarith [k4.1.2]⟩, ?_⟩
        change β₀ (D₁ (a q)) = q
        rw [u6 _ k4.1.2.le]
        exact k9

theorem int_eq_zero_of_lt {x y T : ℝ} {k : ℤ} (hT : 0 < T) (h : y = x + k * T) (h1 : |y - x| < T) :
    k = 0 := by
  obtain ⟨h2, h3⟩ := abs_lt.mp h1
  have h4 : (k : ℝ) < 1 := by
    by_contra h5; nlinarith [not_lt.mp h5]
  have h5 : (-1 : ℝ) < k := by
    by_contra h5; nlinarith [not_lt.mp h5]
  have h6 : k < 1 := by exact_mod_cast h4
  have h7 : -1 < k := by exact_mod_cast h5
  omega

/-- The level of a saddle is the union of the part at the saddle and of regular circles. -/
theorem exists_sadData (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) (hK : IsCompact (h ⁻¹' {c}))
    (H : SadCh h c s a b ψ) (hreg : ∀ q, h q = c → q ≠ s → Reg h q) :
    ∃ (x y : M → ℝ) (A B : ℝ → ℝ) (σ : ℝ) (β : Fin 2 → ℝ → M) (K₀ K₁ : Set M),
      SadData h c s x y A B σ K₀ β ∧ h ⁻¹' {c} = K₀ ∪ K₁ ∧ Disjoint K₀ K₁ ∧ RegCurve h K₁ c ∧
        (NearI h c s x y β ∨ NearII h c s x y β) := by
  obtain ⟨K, HK⟩ := exists_lifted hh.continuous hK H
  obtain ⟨ι, hι, γ, T, C⟩ := exists_circles_of_localLine HK.compact
    fun P hP => HK.localLine H hh hreg hP
  obtain ⟨i, θ, hi⟩ := C.cover _ HK.top
  obtain ⟨j, η₀, hj₀⟩ := C.cover _ HK.bot
  have hTi := C.pos i
  -- points over the saddle
  have hs : ∀ k x, (γ k x).1 = s → (k = i ∧ ∃ m : ℤ, x = θ + m * T i) ∨
      (k = j ∧ ∃ m : ℤ, x = η₀ + m * T j) := by
    intro k x hx
    have h1 : γ k x = (s, (γ k x).2) := Prod.ext hx rfl
    have h2 := C.mem k x
    rw [h1] at h2
    rcases HK.only _ h2 with h3 | h3
    · right
      obtain ⟨h4, h5⟩ := C.inj j k η₀ x (by rw [hj₀, h1, h3])
      exact ⟨h4.symm, h5⟩
    · left
      obtain ⟨h4, h5⟩ := C.inj i k θ x (by rw [hi, h1, h3])
      exact ⟨h4.symm, h5⟩
  have hlev : ∀ q, h q = c → q ≠ s → ∃ k x, (γ k x).1 = q := by
    intro q hq hqs
    obtain ⟨ζ, -, h2, -⟩ := HK.lift q hq hqs
    obtain ⟨k, x, hx⟩ := C.cover _ (h2.self_of_nhds hq)
    exact ⟨k, x, by rw [hx]⟩
  -- the regular circles
  have hrest : ∀ i j, (γ i θ).1 = s → i = i → ∀ (hij : ∀ k x, (γ k x).1 = s → k = i ∨ k = j)
      (hc₀ : IsCompact (Prod.fst '' (range (γ i) ∪ range (γ j)))),
      h ⁻¹' {c} = Prod.fst '' (range (γ i) ∪ range (γ j)) ∪
        (h ⁻¹' {c} \ Prod.fst '' (range (γ i) ∪ range (γ j))) ∧
      Disjoint (Prod.fst '' (range (γ i) ∪ range (γ j)))
        (h ⁻¹' {c} \ Prod.fst '' (range (γ i) ∪ range (γ j))) ∧
      RegCurve h (h ⁻¹' {c} \ Prod.fst '' (range (γ i) ∪ range (γ j))) c := by
    intro i j hsi _ hij hc₀
    have hsub : Prod.fst '' (range (γ i) ∪ range (γ j)) ⊆ h ⁻¹' {c} := by
      rintro _ ⟨P, hP, rfl⟩
      rcases hP with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact HK.level _ (C.mem i x)
      · exact HK.level _ (C.mem j x)
    refine ⟨(union_diff_cancel hsub).symm, disjoint_sdiff_right, ?_, fun p hp => hp.1, ?_, ?_⟩
    · have hr : ∀ k, IsCompact (range (γ k)) := by
        intro k
        have : range (γ k) = γ k '' Icc 0 (T k) := by
          refine Subset.antisymm ?_ (image_subset_range _ _)
          rintro _ ⟨x, rfl⟩
          obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico (C.pos k) x 0
          refine ⟨x + m • T k, ⟨hm.1, by linarith [hm.2]⟩, ?_⟩
          rw [zsmul_eq_mul]
          exact C.periodic k m x
        rw [this]
        exact isCompact_Icc.image (C.cont k)
      have hU : h ⁻¹' {c} \ Prod.fst '' (range (γ i) ∪ range (γ j)) =
          ⋃ k : {k // k ≠ i ∧ k ≠ j}, Prod.fst '' range (γ k) := by
        ext q
        simp only [mem_diff, mem_iUnion]
        constructor
        · rintro ⟨h1, h2⟩
          have hqs : q ≠ s := by
            rintro rfl
            exact h2 ⟨γ i θ, Or.inl ⟨θ, rfl⟩, hsi⟩
          obtain ⟨k, x, hx⟩ := hlev q h1 hqs
          refine ⟨⟨k, ?_, ?_⟩, γ k x, ⟨x, rfl⟩, hx⟩
          · rintro rfl; exact h2 ⟨γ k x, Or.inl ⟨x, rfl⟩, hx⟩
          · rintro rfl; exact h2 ⟨γ k x, Or.inr ⟨x, rfl⟩, hx⟩
        · rintro ⟨⟨k, hk1, hk2⟩, _, ⟨x, rfl⟩, rfl⟩
          refine ⟨HK.level _ (C.mem k x), ?_⟩
          rintro ⟨P, hP, hPe⟩
          have hns : (γ k x).1 ≠ s := by
            intro h1
            rcases hij k x h1 with h2 | h2
            · exact hk1 h2
            · exact hk2 h2
          rcases hP with ⟨x', rfl⟩ | ⟨x', rfl⟩
          · exact hk1 (C.inj _ _ _ _ (HK.ext_fst (C.mem k x) (C.mem i x') hPe.symm hns)).1
          · exact hk2 (C.inj _ _ _ _ (HK.ext_fst (C.mem k x) (C.mem j x') hPe.symm hns)).1
      rw [hU]
      exact isCompact_iUnion fun k => (hr k).image continuous_fst
    · intro p hp
      refine hreg p hp.1 ?_
      rintro rfl
      exact hp.2 ⟨γ i θ, Or.inl ⟨θ, rfl⟩, hsi⟩
    · intro p hp
      filter_upwards [hc₀.isClosed.isOpen_compl.mem_nhds hp.2] with q h1 h2 using ⟨h2, h1⟩
  by_cases hij : i = j
  · -- both branches lie on one circle
    subst hij
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hTi η₀ θ
    set η := η₀ + m • T i with hη
    have hj : γ i η = (s, 0) := by rw [hη, zsmul_eq_mul, C.periodic]; exact hj₀
    have hne : θ ≠ η := by
      intro h1
      rw [← h1, hi] at hj
      exact one_ne_zero (congrArg Prod.snd hj)
    have h1 : θ < η := lt_of_le_of_ne hm.1 hne
    have h2 : η < θ + T i := hm.2
    have hs' : ∀ x ∈ Ioo θ (θ + T i), (γ i x).1 = s → x = η := by
      intro x hx hxs
      rcases hs i x hxs with ⟨-, k, hk⟩ | ⟨-, k, hk⟩
      · have := int_eq_zero_of_lt hTi hk (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
        rw [this] at hk
        simp only [Int.cast_zero, zero_mul, add_zero] at hk
        exact absurd hk hx.1.ne'
      · have h3 : x = η + (k - m : ℤ) * T i := by
          rw [hη, zsmul_eq_mul, hk]; push_cast; ring
        have := int_eq_zero_of_lt hTi h3 (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
        rw [this] at h3
        simpa using h3
    obtain ⟨x, y, A, B, σ, β, D, N1, -⟩ := mkData H HK C (i := i) (j := i) (θ := θ) (η := η) (θ' := η)
      (η' := θ + T i) (Λ := T i) hi hj h1 h2.le (by linarith) h2 (by linarith) (by linarith)
      (fun x hx hxs => absurd (hs' x ⟨hx.1, by linarith [hx.2]⟩ hxs) hx.2.ne)
      (fun x hx hxs => absurd (hs' x ⟨by linarith [hx.1], hx.2⟩ hxs) hx.1.ne')
      (fun x hx x' hx' he => by
        have hns : (γ i x).1 ≠ s := fun hxs => absurd (hs' x ⟨hx.1, by linarith [hx.2]⟩ hxs) hx.2.ne
        obtain ⟨-, k, hk⟩ := C.inj _ _ _ _ (HK.ext_fst (C.mem i x) (C.mem i x') he hns)
        have := int_eq_zero_of_lt hTi hk (by
          rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2])
        rw [this] at hk
        simp only [Int.cast_zero, zero_mul, add_zero] at hk
        linarith [hx.2, hx'.1])
      (fun q hq hqs => by
        rw [union_self] at hq
        obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hq
        obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico hTi x θ
        have h3 : γ i (x + k • T i) = γ i x := by rw [zsmul_eq_mul]; exact C.periodic i k x
        rw [← h3] at hqs ⊢
        set x' := x + k • T i
        rcases hk.1.eq_or_lt with h4 | h4
        · rw [← h4, hi] at hqs; exact absurd rfl hqs
        rcases lt_trichotomy x' η with h5 | h5 | h5
        · exact Or.inl ⟨x', ⟨h4, h5⟩, rfl⟩
        · rw [h5, hj] at hqs; exact absurd rfl hqs
        · exact Or.inr ⟨x', ⟨h5, hk.2⟩, rfl⟩)
    obtain ⟨r1, r2, r3⟩ := hrest i i (by rw [hi]) rfl (fun k x hx => by
      rcases hs k x hx with h | h
      · exact Or.inl h.1
      · exact Or.inl h.1) D.compact
    refine ⟨x, y, A, B, σ, β, _, _, D, r1, r2, r3, Or.inl (N1 ⟨fun t => rfl, fun t => ?_⟩)⟩
    have := C.periodic i 1 (θ + t)
    simp only [Int.cast_one, one_mul] at this
    rw [← this]
    congr 1
    ring
  · -- the branches lie on different circles
    have hTj := C.pos j
    have hs1 : ∀ x ∈ Ioo θ (θ + T i), (γ i x).1 ≠ s := by
      intro x hx hxs
      rcases hs i x hxs with ⟨-, k, hk⟩ | ⟨h1, -⟩
      · have := int_eq_zero_of_lt hTi hk (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
        rw [this] at hk
        simp only [Int.cast_zero, zero_mul, add_zero] at hk
        exact hx.1.ne' hk
      · exact hij h1
    have hs2 : ∀ x ∈ Ioo η₀ (η₀ + T j), (γ j x).1 ≠ s := by
      intro x hx hxs
      rcases hs j x hxs with ⟨h1, -⟩ | ⟨-, k, hk⟩
      · exact hij h1.symm
      · have := int_eq_zero_of_lt hTj hk (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
        rw [this] at hk
        simp only [Int.cast_zero, zero_mul, add_zero] at hk
        exact hx.1.ne' hk
    have hcirc : ∀ k ρ z, γ k ρ = (s, z) → ∀ x, (γ k x).1 ≠ s →
        ∃ x' ∈ Ioo ρ (ρ + T k), (γ k x').1 = (γ k x).1 := by
      intro k ρ z hρ x hx
      obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico (C.pos k) x ρ
      have h3 : γ k (x + m • T k) = γ k x := by rw [zsmul_eq_mul]; exact C.periodic k m x
      refine ⟨x + m • T k, ⟨lt_of_le_of_ne hm.1 ?_, hm.2⟩, by rw [h3]⟩
      intro h4
      rw [← h4, hρ] at h3
      exact hx (by rw [← h3])
    obtain ⟨x, y, A, B, σ, β, D, -, N2⟩ := mkData H HK C (i := i) (j := j) (θ := θ) (η := η₀)
      (θ' := θ + T i) (η' := η₀ + T j) (Λ := max (T i) (T j)) hi hj₀ (by linarith) le_rfl
      (by linarith [le_max_left (T i) (T j)]) (by linarith) le_rfl
      (by linarith [le_max_right (T i) (T j)]) hs1 hs2
      (fun x hx x' hx' he => hij (C.inj _ _ _ _ (HK.ext_fst (C.mem i x) (C.mem j x') he (hs1 x hx))).1)
      (fun q hq hqs => by
        obtain ⟨_, ⟨x, rfl⟩ | ⟨x, rfl⟩, rfl⟩ := hq
        · exact Or.inl (hcirc i θ 1 hi x hqs)
        · exact Or.inr (hcirc j η₀ 0 hj₀ x hqs))
    obtain ⟨r1, r2, r3⟩ := hrest i j (by rw [hi]) rfl (fun k x hx => by
      rcases hs k x hx with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1) D.compact
    refine ⟨x, y, A, B, σ, β, _, _, D, r1, r2, r3, Or.inr (N2 ⟨fun t => ?_, fun t => ?_⟩)⟩
    · have := C.periodic i 1 (θ + t)
      simp only [Int.cast_one, one_mul] at this
      rw [← this]
      congr 1
      ring
    · have := C.periodic j 1 (η₀ + t)
      simp only [Int.cast_one, one_mul] at this
      rw [← this]
      congr 1
      ring

end Main

end SurfaceEmbedding.HeightLift
