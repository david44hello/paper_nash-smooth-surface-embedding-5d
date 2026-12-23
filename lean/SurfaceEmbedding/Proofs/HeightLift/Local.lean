-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# Families of maps that are immersions along the levels of a function

`Nice h F τ p` says that the family `F` is smooth near `(τ, p)` and that a chart near `p` is a smooth
function of the parameter, the height `h` and the value of `F`. So `(h, F τ)` is an immersion at `p`.
This form needs no derivatives. It is open, and it is stable under changes of the parameter.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

section Inverse

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The inverse function theorem, with smoothness near the point. -/
theorem exists_local_inverse {f : X → Y} {a : X} (e : X ≃L[ℝ] Y)
    (hs : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x) (hf : HasFDerivAt f (e : X →L[ℝ] Y) a) :
    ∃ g : OpenPartialHomeomorph X Y, (g : X → Y) = f ∧ a ∈ g.source ∧
      (∀ x ∈ g.source, ContDiffAt ℝ ∞ g x) ∧ ∀ y ∈ g.target, ContDiffAt ℝ ∞ g.symm y := by
  have h0 : ContDiffAt ℝ ∞ f a := hs.self_of_nhds
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set g₀ := h0.toOpenPartialHomeomorph f hf hn with hg₀
  have ha : a ∈ g₀.source := h0.mem_toOpenPartialHomeomorph_source hf hn
  have hcoe : (g₀ : X → Y) = f := rfl
  have hinv : ∀ᶠ x in 𝓝 a, fderiv ℝ f x ∈ range ((↑) : (X ≃L[ℝ] Y) → X →L[ℝ] Y) := by
    have h1 : ContinuousAt (fderiv ℝ f) a :=
      (h0.fderiv_right (m := ∞) (by simp)).continuousAt
    refine h1.eventually_mem (ContinuousLinearEquiv.isOpen.mem_nhds ?_)
    rw [hf.fderiv]
    exact ⟨e, rfl⟩
  obtain ⟨U, hU, hUo, haU⟩ := eventually_nhds_iff.mp (hs.and hinv)
  refine ⟨g₀.restrOpen U hUo, hcoe, ⟨ha, haU⟩, ?_, ?_⟩
  · intro x hx
    exact (hU x hx.2).1
  · intro y hy
    have hy' : y ∈ g₀.target ∧ g₀.symm y ∈ U := by simpa using hy
    obtain ⟨h1, e', he'⟩ := hU _ hy'.2
    have h2 : HasFDerivAt g₀ (e' : X →L[ℝ] Y) (g₀.symm y) := by
      rw [he', hcoe]
      exact (h1.differentiableAt (by simp)).hasFDerivAt
    exact g₀.contDiffAt_symm hy'.1 h2 (by rw [hcoe]; exact h1)

end Inverse

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `F` is smooth near `(τ, p)`. -/
def SmF (F : ℝ → M → V) (τ : ℝ) (p : M) : Prop :=
  ∀ᶠ z : ℝ × M in 𝓝 (τ, p),
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, V) ∞ (fun z : ℝ × M => F z.1 z.2) z

/-- The family `F` is smooth near `(τ, p)`, and a chart near `p` is a smooth function of the parameter,
the height and the value of `F`. -/
def Nice (h : M → ℝ) (F : ℝ → M → V) (τ : ℝ) (p : M) : Prop :=
  SmF F τ p ∧ ∃ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M, p ∈ φ.source ∧ ∃ G : ℝ × ℝ × V → E 2,
    (∀ᶠ y in 𝓝 (τ, h p, F τ p), ContDiffAt ℝ ∞ G y) ∧
      ∀ᶠ z : ℝ × M in 𝓝 (τ, p), G (z.1, h z.2, F z.1 z.2) = φ z.2

section Basic

variable {h : M → ℝ} {F F' : ℝ → M → V} {τ : ℝ} {p : M}

theorem SmF.continuousAt (hF : SmF F τ p) : ContinuousAt (fun z : ℝ × M => F z.1 z.2) (τ, p) :=
  hF.self_of_nhds.continuousAt

theorem SmF.eventually (hF : SmF F τ p) : ∀ᶠ z : ℝ × M in 𝓝 (τ, p), SmF F z.1 z.2 :=
  hF.eventually_nhds

theorem SmF.congr (hF : SmF F τ p) (h' : ∀ᶠ z : ℝ × M in 𝓝 (τ, p), F z.1 z.2 = F' z.1 z.2) :
    SmF F' τ p := by
  filter_upwards [hF, h'.eventually_nhds] with z hz hz'
  exact hz.congr_of_eventuallyEq (hz'.mono fun _ hw => hw.symm)

theorem tendsto_graph (hh : Continuous h) (hF : SmF F τ p) :
    Tendsto (fun z : ℝ × M => (z.1, h z.2, F z.1 z.2)) (𝓝 (τ, p)) (𝓝 (τ, h p, F τ p)) :=
  (continuous_fst.continuousAt (x := (τ, p))).prodMk
    ((hh.comp continuous_snd).continuousAt.prodMk hF.continuousAt)

theorem Nice.eventually (hh : Continuous h) (hF : Nice h F τ p) :
    ∀ᶠ z : ℝ × M in 𝓝 (τ, p), Nice h F z.1 z.2 := by
  obtain ⟨h1, φ, hφ, hp, G, hG, hz⟩ := hF
  have h2 : ∀ᶠ z : ℝ × M in 𝓝 (τ, p), z.2 ∈ φ.source :=
    continuous_snd.continuousAt.eventually_mem (φ.open_source.mem_nhds hp)
  have h3 := (tendsto_graph hh h1).eventually hG.eventually_nhds
  filter_upwards [h1.eventually, h2, h3, hz.eventually_nhds] with z a b c d
  exact ⟨a, φ, hφ, b, G, c, d⟩

theorem Nice.congr (hF : Nice h F τ p) (h' : ∀ᶠ z : ℝ × M in 𝓝 (τ, p), F z.1 z.2 = F' z.1 z.2) :
    Nice h F' τ p := by
  obtain ⟨h1, φ, hφ, hp, G, hG, hz⟩ := hF
  refine ⟨h1.congr h', φ, hφ, hp, G, ?_, ?_⟩
  · have := h'.self_of_nhds
    simp only at this
    rwa [← this]
  · filter_upwards [hz, h'] with z a b
    rw [← b, a]

theorem smF_const {X : M → V} (hX : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 2) 𝓘(ℝ, V) ∞ X q) :
    SmF (fun _ => X) τ p := by
  have h1 := (continuous_snd.continuousAt (x := (τ, p))).eventually hX
  filter_upwards [h1] with z hz
  exact ContMDiffAt.comp z hz contMDiffAt_snd

theorem SmF.of_const {X : M → V} (hX : SmF (fun _ => X) τ p) :
    ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 2) 𝓘(ℝ, V) ∞ X q := by
  have h1 : Tendsto (fun q : M => (τ, q)) (𝓝 p) (𝓝 (τ, p)) :=
    (Continuous.prodMk_right τ).continuousAt
  filter_upwards [h1.eventually hX] with q hq
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod (𝓡 2)) q (g := fun z : ℝ × M => X z.2)
    (f := fun q : M => (τ, q)) hq (contMDiffAt_const.prodMk contMDiffAt_id)

/-- Change of the parameter by a smooth function of the parameter and the height. -/
theorem SmF.subst (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) {σ : ℝ × ℝ → ℝ}
    (hσ : ∀ᶠ y in 𝓝 (τ, h p), ContDiffAt ℝ ∞ σ y) (hF : SmF F (σ (τ, h p)) p) :
    SmF (fun τ q => F (σ (τ, h q)) q) τ p := by
  have c1 : Tendsto (fun z : ℝ × M => (z.1, h z.2)) (𝓝 (τ, p)) (𝓝 (τ, h p)) :=
    (continuous_fst.prodMk (hh.continuous.comp continuous_snd)).continuousAt
  have c2 : Tendsto (fun z : ℝ × M => (σ (z.1, h z.2), z.2)) (𝓝 (τ, p)) (𝓝 (σ (τ, h p), p)) :=
    (hσ.self_of_nhds.continuousAt.tendsto.comp c1).prodMk_nhds continuous_snd.continuousAt
  filter_upwards [c1.eventually hσ, c2.eventually hF] with z a b
  have d1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => (z.1, h z.2)) z :=
    contMDiffAt_fst.prodMk_space (hh.contMDiffAt.comp z contMDiffAt_snd)
  have d2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => σ (z.1, h z.2)) z :=
    a.contMDiffAt.comp z d1
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod (𝓡 2)) z (g := fun z : ℝ × M => F z.1 z.2)
    (f := fun z : ℝ × M => (σ (z.1, h z.2), z.2)) b (d2.prodMk contMDiffAt_snd)

theorem Nice.subst (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) {σ : ℝ × ℝ → ℝ}
    (hσ : ∀ᶠ y in 𝓝 (τ, h p), ContDiffAt ℝ ∞ σ y) (hF : Nice h F (σ (τ, h p)) p) :
    Nice h (fun τ q => F (σ (τ, h q)) q) τ p := by
  obtain ⟨h1, φ, hφ, hp, G, hG, hz⟩ := hF
  have h1' := h1.subst hh hσ
  refine ⟨h1', φ, hφ, hp, fun y => G (σ (y.1, y.2.1), y.2.1, y.2.2), ?_, ?_⟩
  · have c1 : Tendsto (fun y : ℝ × ℝ × V => (y.1, y.2.1)) (𝓝 (τ, h p, F (σ (τ, h p)) p))
        (𝓝 (τ, h p)) := (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
    have c2 : Tendsto (fun y : ℝ × ℝ × V => (σ (y.1, y.2.1), y.2.1, y.2.2))
        (𝓝 (τ, h p, F (σ (τ, h p)) p)) (𝓝 (σ (τ, h p), h p, F (σ (τ, h p)) p)) :=
      (hσ.self_of_nhds.continuousAt.tendsto.comp c1).prodMk_nhds continuous_snd.continuousAt
    filter_upwards [c1.eventually hσ, c2.eventually hG] with y a b
    refine ContDiffAt.comp y (g := G) b (ContDiffAt.prodMk ?_ contDiffAt_snd)
    exact ContDiffAt.comp y (g := σ) a (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  · have c1 : Tendsto (fun z : ℝ × M => (z.1, h z.2)) (𝓝 (τ, p)) (𝓝 (τ, h p)) :=
      (continuous_fst.prodMk (hh.continuous.comp continuous_snd)).continuousAt
    have c2 : Tendsto (fun z : ℝ × M => (σ (z.1, h z.2), z.2)) (𝓝 (τ, p)) (𝓝 (σ (τ, h p), p)) :=
      (hσ.self_of_nhds.continuousAt.tendsto.comp c1).prodMk_nhds continuous_snd.continuousAt
    exact c2.eventually hz

/-- If a nice family `E` is a smooth function of the parameter, the height and `F`, then `F` is nice. -/
theorem Nice.recover {e : ℝ → M → W} (he : Nice h e τ p) (hF : SmF F τ p)
    {R : ℝ × ℝ × V → W} (hR : ∀ᶠ y in 𝓝 (τ, h p, F τ p), ContDiffAt ℝ ∞ R y)
    (hRe : ∀ᶠ z : ℝ × M in 𝓝 (τ, p), R (z.1, h z.2, F z.1 z.2) = e z.1 z.2) : Nice h F τ p := by
  obtain ⟨h1, φ, hφ, hp, G, hG, hz⟩ := he
  refine ⟨hF, φ, hφ, hp, fun y => G (y.1, y.2.1, R y), ?_, ?_⟩
  · have h0 : R (τ, h p, F τ p) = e τ p := hRe.self_of_nhds
    have c2 : Tendsto (fun y : ℝ × ℝ × V => (y.1, y.2.1, R y))
        (𝓝 (τ, h p, F τ p)) (𝓝 (τ, h p, e τ p)) := by
      rw [← h0]
      exact continuous_fst.continuousAt.prodMk
        ((continuous_fst.comp continuous_snd).continuousAt.prodMk hR.self_of_nhds.continuousAt)
    filter_upwards [hR, c2.eventually hG] with y a b
    exact ContDiffAt.comp y (g := G) b (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk a))
  · filter_upwards [hz, hRe] with z a b
    simp only [b, a]

theorem Nice.locally_inj (hF : Nice h F τ p) : ∀ᶠ x : ℝ × M × M in 𝓝 (τ, p, p),
    h x.2.1 = h x.2.2 → F x.1 x.2.1 = F x.1 x.2.2 → x.2.1 = x.2.2 := by
  obtain ⟨h1, φ, hφ, hp, G, hG, hz⟩ := hF
  have c1 : Tendsto (fun x : ℝ × M × M => (x.1, x.2.1)) (𝓝 (τ, p, p)) (𝓝 (τ, p)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
  have c2 : Tendsto (fun x : ℝ × M × M => (x.1, x.2.2)) (𝓝 (τ, p, p)) (𝓝 (τ, p)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  have hs : ∀ᶠ z : ℝ × M in 𝓝 (τ, p), z.2 ∈ φ.source :=
    continuous_snd.continuousAt.eventually_mem (φ.open_source.mem_nhds hp)
  filter_upwards [c1.eventually (hz.and hs), c2.eventually (hz.and hs)] with x a b e1 e2
  refine φ.injOn a.2 b.2 ?_
  rw [← a.1, ← b.1]
  simp only [e1, e2]

theorem Nice.const_any {X : M → V} (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    (hX : Nice h (fun _ => X) τ p) (τ' : ℝ) : Nice h (fun _ => X) τ' p :=
  Nice.subst (F := fun _ => X) (σ := fun _ => τ) hh (Eventually.of_forall fun _ => contDiffAt_const) hX

theorem Nice.slice (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) (hF : Nice h F τ p) :
    Nice h (fun _ => F τ) 0 p :=
  Nice.subst (F := F) (σ := fun _ => τ) (τ := 0) hh
    (Eventually.of_forall fun _ => contDiffAt_const) hF

end Basic

section Compact

variable {h : M → ℝ} {F : ℝ → M → V}

/-- A family that is nice on `[0, 1] × K` and injective on the levels in the compact set `K` keeps these
properties on a neighbourhood of `K`. -/
theorem exists_open_nice [T2Space M] (hh : Continuous h) {K : Set M} (hK : IsCompact K)
    (hF : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, Nice h F τ p)
    (hi : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ q ∈ K, h p = h q → F τ p = F τ q → p = q) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ (∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ O, Nice h F τ p) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ O, ∀ q ∈ O, h p = h q → F τ p = F τ q → p = q := by
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have h1 : ∀ᶠ z in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ K), Nice h F z.1 z.2 :=
    eventually_nhdsSet_iff_forall.mpr fun z hz => (hF z.1 hz.1 z.2 hz.2).eventually hh
  have h2 : ∀ᶠ x : ℝ × M × M in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ (K ×ˢ K)),
      h x.2.1 = h x.2.2 → F x.1 x.2.1 = F x.1 x.2.2 → x.2.1 = x.2.2 := by
    refine eventually_nhdsSet_iff_forall.mpr ?_
    rintro ⟨τ, p, q⟩ ⟨hτ, hp, hq⟩
    simp only at hτ hp hq
    by_cases hpq : p = q
    · subst hpq
      exact (hF τ hτ p hp).locally_inj
    by_cases h3 : h p = h q
    · have h4 : F τ p ≠ F τ q := fun h5 => hpq (hi τ hτ p hp q hq h3 h5)
      have c1 : ContinuousAt (fun x : ℝ × M × M => F x.1 x.2.1) (τ, p, q) :=
        ContinuousAt.comp (g := fun z : ℝ × M => F z.1 z.2) (f := fun x : ℝ × M × M => (x.1, x.2.1))
          (hF τ hτ p hp).1.continuousAt
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
      have c2 : ContinuousAt (fun x : ℝ × M × M => F x.1 x.2.2) (τ, p, q) :=
        ContinuousAt.comp (g := fun z : ℝ × M => F z.1 z.2) (f := fun x : ℝ × M × M => (x.1, x.2.2))
          (hF τ hτ q hq).1.continuousAt
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
      filter_upwards [(c1.sub c2).eventually_ne (sub_ne_zero.mpr h4)] with x hx _ e2
      exact absurd (sub_eq_zero.mpr e2) hx
    · have c1 : Continuous (fun x : ℝ × M × M => h x.2.1) :=
        hh.comp (continuous_fst.comp continuous_snd)
      have c2 : Continuous (fun x : ℝ × M × M => h x.2.2) :=
        hh.comp (continuous_snd.comp continuous_snd)
      filter_upwards [(isOpen_ne_fun c1 c2).mem_nhds h3] with x hx e1
      exact absurd e1 hx
  obtain ⟨W₁, hW₁, hs₁, hp₁⟩ := eventually_nhdsSet_iff_exists.mp h1
  obtain ⟨W₂, hW₂, hs₂, hp₂⟩ := eventually_nhdsSet_iff_exists.mp h2
  obtain ⟨A₁, O₁, -, hO₁, hA₁, hK₁, hAO₁⟩ := generalized_tube_lemma hI hK hW₁ hs₁
  obtain ⟨A₂, P₂, -, hP₂, hA₂, hK₂, hAP₂⟩ := generalized_tube_lemma hI (hK.prod hK) hW₂ hs₂
  obtain ⟨O₂, O₃, hO₂, hO₃, hK₃, hK₄, hOO⟩ := generalized_tube_lemma hK hK hP₂ hK₂
  refine ⟨O₁ ∩ (O₂ ∩ O₃), hO₁.inter (hO₂.inter hO₃), fun p hp => ⟨hK₁ hp, hK₃ hp, hK₄ hp⟩, ?_, ?_⟩
  · intro τ hτ p hp
    exact hp₁ (τ, p) (hAO₁ ⟨hA₁ hτ, hp.1⟩)
  · intro τ hτ p hp q hq
    exact hp₂ (τ, p, q) (hAP₂ ⟨hA₂ hτ, hOO ⟨hp.2.1, hq.2.2⟩⟩)

end Compact

section Derivative

variable {h : M → ℝ} {F : ℝ → M → V} {τ : ℝ} {p : M}

/-- A smooth family read in a chart. -/
theorem SmF.read [IsManifold (𝓡 2) ∞ M] {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ φ.source) (hF : SmF F τ p) :
    ∀ᶠ y : ℝ × E 2 in 𝓝 (τ, φ p),
      ContDiffAt ℝ ∞ (fun y : ℝ × E 2 => F y.1 (φ.symm y.2)) y := by
  have hT : φ p ∈ φ.target := φ.map_source hp
  have c1 : Tendsto (fun y : ℝ × E 2 => (y.1, φ.symm y.2)) (𝓝 (τ, φ p)) (𝓝 (τ, p)) := by
    have : ContinuousAt (fun y : ℝ × E 2 => (y.1, φ.symm y.2)) (τ, φ p) :=
      continuousAt_fst.prodMk
        (ContinuousAt.comp (g := φ.symm) (φ.continuousAt_symm hT) continuousAt_snd)
    simpa [ContinuousAt, φ.left_inv hp] using this
  have c2 : ∀ᶠ y : ℝ × E 2 in 𝓝 (τ, φ p), y.2 ∈ φ.target :=
    continuousAt_snd.eventually_mem (φ.open_target.mem_nhds hT)
  filter_upwards [c1.eventually hF, c2] with y a b
  rw [← contMDiffAt_iff_contDiffAt]
  have d1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ φ.symm y.2 :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_target.mem_nhds b)
  have d2 : ContMDiffAt 𝓘(ℝ, ℝ × E 2) (𝓡 2) ∞ (fun y : ℝ × E 2 => φ.symm y.2) y :=
    ContMDiffAt.comp y d1 contDiffAt_snd.contMDiffAt
  have d3 : ContMDiffAt 𝓘(ℝ, ℝ × E 2) 𝓘(ℝ, ℝ) ∞ (fun y : ℝ × E 2 => y.1) y :=
    contDiffAt_fst.contMDiffAt
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod (𝓡 2)) y (g := fun z : ℝ × M => F z.1 z.2)
    (f := fun y : ℝ × E 2 => (y.1, φ.symm y.2)) a (d3.prodMk d2)

theorem SmF.differentiableAt_slice [IsManifold (𝓡 2) ∞ M] {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ φ.source) (hF : SmF F τ p) :
    DifferentiableAt ℝ (F τ ∘ φ.symm) (φ p) := by
  have h1 := (hF.read hφ hp).self_of_nhds.differentiableAt (by simp)
  exact DifferentiableAt.comp (φ p) (g := fun y : ℝ × E 2 => F y.1 (φ.symm y.2))
    (f := fun x => (τ, x)) h1 (by fun_prop)

/-- A smooth family is nice at a point where `(h, F τ)` has injective derivative in a chart. -/
theorem nice_of_injective [IsManifold (𝓡 2) ∞ M] (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    [FiniteDimensional ℝ V] {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ φ.source) (hF : SmF F τ p)
    (hinj : ∀ v, fderiv ℝ (h ∘ φ.symm) (φ p) v = 0 → fderiv ℝ (F τ ∘ φ.symm) (φ p) v = 0 → v = 0) :
    Nice h F τ p := by
  set H : ℝ × E 2 → ℝ × V := fun y => (h (φ.symm y.2), F y.1 (φ.symm y.2)) with hH
  have hhF : SmF (fun _ => h) τ p := smF_const (Eventually.of_forall fun q => hh q)
  have hHs : ∀ᶠ y : ℝ × E 2 in 𝓝 (τ, φ p), ContDiffAt ℝ ∞ H y := by
    filter_upwards [hhF.read hφ hp, hF.read hφ hp] with y a b using a.prodMk b
  set D := fderiv ℝ H (τ, φ p) with hD
  have hH0 : HasFDerivAt H D (τ, φ p) := (hHs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  set A : E 2 →L[ℝ] ℝ × V := D.comp (ContinuousLinearMap.inr ℝ ℝ (E 2)) with hA
  have hslice : HasFDerivAt (fun x : E 2 => H (τ, x)) A (φ p) :=
    hH0.comp (φ p) (hasFDerivAt_prodMk_right τ (φ p))
  have hAinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have e1 : HasFDerivAt (h ∘ φ.symm) ((ContinuousLinearMap.fst ℝ ℝ V).comp A) (φ p) :=
      hasFDerivAt_fst.comp (φ p) hslice
    have e2 : HasFDerivAt (F τ ∘ φ.symm) ((ContinuousLinearMap.snd ℝ ℝ V).comp A) (φ p) :=
      hasFDerivAt_snd.comp (φ p) hslice
    refine hinj v ?_ ?_
    · rw [e1.fderiv]; simp [hv]
    · rw [e2.fderiv]; simp [hv]
  obtain ⟨L, hL⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hAinj)
  set L' : ℝ × V →L[ℝ] E 2 := LinearMap.toContinuousLinearMap L with hL'
  have hLA : ∀ v, L' (A v) = v := fun v => by
    have := LinearMap.congr_fun hL v
    simpa [hL'] using this
  set B : ℝ →L[ℝ] E 2 := L'.comp (D.comp (ContinuousLinearMap.inl ℝ ℝ (E 2))) with hB
  have hDsplit : ∀ y : ℝ × E 2, L' (D y) = B y.1 + y.2 := by
    intro y
    have : y = (y.1, 0) + (0, y.2) := by simp
    conv_lhs => rw [this, map_add, map_add]
    congr 1
    exact hLA y.2
  set e : (ℝ × E 2) ≃L[ℝ] ℝ × E 2 := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ (E 2)).prod (L'.comp D))
    ((ContinuousLinearMap.fst ℝ ℝ (E 2)).prod (ContinuousLinearMap.snd ℝ ℝ (E 2) -
      B.comp (ContinuousLinearMap.fst ℝ ℝ (E 2))))
    (fun y => by ext1 <;> simp [hDsplit]) (fun y => by ext1 <;> simp [hDsplit]) with he
  set T : ℝ × E 2 → ℝ × E 2 := fun y => (y.1, L' (H y)) with hT
  have hTs : ∀ᶠ y : ℝ × E 2 in 𝓝 (τ, φ p), ContDiffAt ℝ ∞ T y := by
    filter_upwards [hHs] with y a
    exact contDiffAt_fst.prodMk (L'.contDiff.contDiffAt.comp y a)
  have hT0 : HasFDerivAt T (e : (ℝ × E 2) →L[ℝ] ℝ × E 2) (τ, φ p) :=
    hasFDerivAt_fst.prodMk (L'.hasFDerivAt.comp (τ, φ p) hH0)
  obtain ⟨g, hg, hag, -, hgs⟩ := exists_local_inverse e hTs hT0
  refine ⟨hF, φ, hφ, hp, fun y => (g.symm (y.1, L' y.2)).2, ?_, ?_⟩
  · have c1 : Tendsto (fun y : ℝ × ℝ × V => (y.1, L' y.2)) (𝓝 (τ, h p, F τ p))
        (𝓝 (T (τ, φ p))) := by
      have : ContinuousAt (fun y : ℝ × ℝ × V => (y.1, L' y.2)) (τ, h p, F τ p) := by fun_prop
      simpa [ContinuousAt, hT, hH, φ.left_inv hp] using this
    have c2 : ∀ᶠ y in 𝓝 (T (τ, φ p)), y ∈ g.target := by
      refine g.open_target.mem_nhds ?_
      rw [← hg]
      exact g.map_source hag
    filter_upwards [c1.eventually c2] with y a
    refine ContDiffAt.snd (ContDiffAt.comp y (g := g.symm) (hgs _ a) ?_)
    exact contDiffAt_fst.prodMk (L'.contDiff.contDiffAt.comp y contDiffAt_snd)
  · have c1 : Tendsto (fun z : ℝ × M => (z.1, φ z.2)) (𝓝 (τ, p)) (𝓝 (τ, φ p)) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := φ) (φ.continuousAt hp) continuousAt_snd)
    have c2 : ∀ᶠ z : ℝ × M in 𝓝 (τ, p), z.2 ∈ φ.source :=
      continuousAt_snd.eventually_mem (φ.open_source.mem_nhds hp)
    filter_upwards [c1.eventually (g.open_source.mem_nhds hag), c2] with z a b
    have : g (z.1, φ z.2) = (z.1, L' (h z.2, F z.1 z.2)) := by
      rw [hg]
      simp [hT, hH, φ.left_inv b]
    rw [← this, g.left_inv a]

/-- `h` has nonzero derivative at `p`, in the preferred chart. -/
def Reg (h : M → ℝ) (p : M) : Prop :=
  fderiv ℝ (h ∘ (chartAt (E 2) p).symm) (chartAt (E 2) p p) ≠ 0

/-- Two vectors in the kernel of a nonzero linear form on the plane are proportional. -/
theorem exists_smul_of_ker {l : E 2 →L[ℝ] ℝ} (hl : l ≠ 0) {v w : E 2} (hv : l v = 0) (hw : l w = 0)
    (hw0 : w ≠ 0) : ∃ c : ℝ, v = c • w := by
  have hx : ∀ u : E 2, l u = u 0 * l (e 0) + u 1 * l (e 1) := by
    intro u
    have h1 : u = u 0 • e 0 + u 1 • e 1 := by
      ext i; fin_cases i <;> simp [e]
    conv_lhs => rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hx] at hv hw
  have hne : l (e 0) ≠ 0 ∨ l (e 1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hl (by ext u; rw [hx, hcon.1, hcon.2]; simp)
  have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw0 (by ext i; fin_cases i <;> simp [hcon.1, hcon.2])
  have hdet : v 0 * w 1 = v 1 * w 0 := by
    rcases hne with h0 | h0
    · exact mul_right_cancel₀ h0 (by linear_combination w 1 * hv - v 1 * hw)
    · exact mul_right_cancel₀ h0 (by linear_combination v 0 * hw - w 0 * hv)
  rcases hw' with h0 | h0
  · refine ⟨v 0 / w 0, ?_⟩
    ext i; fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
      field_simp
      linarith
  · refine ⟨v 1 / w 1, ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
      field_simp
      linarith
    · simp [h0]

/-- A smooth family is nice at a regular point if it moves along a curve in the level. -/
theorem nice_of_curve [IsManifold (𝓡 2) ∞ M] (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    [FiniteDimensional ℝ V] (hr : Reg h p) (hF : SmF F τ p) {γ : ℝ → M} {x₀ : ℝ} (hγ0 : γ x₀ = p)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ x₀) (hhγ : ∀ᶠ x in 𝓝 x₀, h (γ x) = h p)
    (hd : deriv (fun x => F τ (γ x)) x₀ ≠ 0) : Nice h F τ p := by
  set φ := chartAt (E 2) p with hφd
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ φ.source := mem_chart_source _ p
  have hc : ContDiffAt ℝ ∞ (φ ∘ γ) x₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    refine ContMDiffAt.comp x₀ (I' := 𝓡 2) ?_ hγ
    exact (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds (hγ0 ▸ hp))
  have hc' := (hc.differentiableAt (by simp)).hasDerivAt
  set w := deriv (φ ∘ γ) x₀ with hw
  have hx : (φ ∘ γ) x₀ = φ p := by simp [hγ0]
  have hsrc : ∀ᶠ x in 𝓝 x₀, γ x ∈ φ.source :=
    hγ.continuousAt.eventually_mem (φ.open_source.mem_nhds (hγ0 ▸ hp))
  have hhF : SmF (fun _ => h) τ p := smF_const (Eventually.of_forall fun q => hh q)
  have d1 : HasDerivAt (fun x => h (γ x)) (fderiv ℝ (h ∘ φ.symm) (φ p) w) x₀ := by
    have h1 := (hhF.differentiableAt_slice hφ hp).hasFDerivAt
    rw [← hx] at h1
    have h2 := h1.comp_hasDerivAt x₀ hc'
    rw [hx] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with x hx
    simp [φ.left_inv hx]
  have d2 : HasDerivAt (fun x => F τ (γ x)) (fderiv ℝ (F τ ∘ φ.symm) (φ p) w) x₀ := by
    have h1 := (hF.differentiableAt_slice hφ hp).hasFDerivAt
    rw [← hx] at h1
    have h2 := h1.comp_hasDerivAt x₀ hc'
    rw [hx] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with x hx
    simp [φ.left_inv hx]
  have e1 : fderiv ℝ (h ∘ φ.symm) (φ p) w = 0 := by
    have h3 : HasDerivAt (fun x => h (γ x)) 0 x₀ :=
      (hasDerivAt_const x₀ (h p)).congr_of_eventuallyEq hhγ
    exact d1.unique h3
  rw [d2.deriv] at hd
  have hw0 : w ≠ 0 := by
    intro h0
    exact hd (by rw [h0, map_zero])
  refine nice_of_injective hh hφ hp hF fun v hv1 hv2 => ?_
  obtain ⟨c, rfl⟩ := exists_smul_of_ker hr hv1 e1 hw0
  rw [map_smul] at hv2
  rcases smul_eq_zero.mp hv2 with h0 | h0
  · simp [h0]
  · exact absurd h0 hd

end Derivative

end SurfaceEmbedding.HeightLift
