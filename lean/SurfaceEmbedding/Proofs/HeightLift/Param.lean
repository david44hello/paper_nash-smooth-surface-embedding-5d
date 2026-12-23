-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.HeightLift.Curves
public import SurfaceEmbedding.Proofs.HeightLift.Levels

@[expose] public section

/-!
# Maps on regular level curves, given by their values along periodic parametrizations
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- A compact part of a level of `h` without critical points, open in the level. -/
structure RegCurve (h : M → ℝ) (K : Set M) (t : ℝ) : Prop where
  compact : IsCompact K
  level : ∀ p ∈ K, h p = t
  reg : ∀ p ∈ K, Reg h p
  isOpen : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, h q = t → q ∈ K

/-- `K` is the disjoint union of the smooth circles `δ i`, with periods `T i`. -/
structure Param (K : Set M) (ι : Type u) (δ : ι → ℝ → M) (T : ι → ℝ) : Prop where
  pos : ∀ i, 0 < T i
  smooth : ∀ i x, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (δ i) x
  mem : ∀ i x, δ i x ∈ K
  cover : ∀ p ∈ K, ∃ i x, δ i x = p
  periodic : ∀ i (k : ℤ) x, δ i (x + k * T i) = δ i x
  inj : ∀ i j x y, δ i x = δ j y → i = j ∧ ∃ k : ℤ, y = x + k * T i
  inverse : ∀ i x₀, ∃ g : M → ℝ, (∀ᶠ q in 𝓝 (δ i x₀), ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ g q) ∧
    (∀ᶠ x in 𝓝 x₀, g (δ i x) = x) ∧ ∀ᶠ q in 𝓝 (δ i x₀), q ∈ K → δ i (g q) = q

/-- Near a regular point the level is a smooth curve. -/
theorem exists_level_line [IsManifold (𝓡 2) ∞ M] {h : M → ℝ} (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    {p : M} (hr : Reg h p) : ∃ (c : ℝ → M) (g : M → ℝ), c 0 = p ∧
      (∀ᶠ x in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ c x) ∧ (∀ᶠ x in 𝓝 0, h (c x) = h p) ∧
      (∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ g q) ∧ (∀ᶠ x in 𝓝 0, g (c x) = x) ∧
      ∀ᶠ q in 𝓝 p, h q = h p → c (g q) = q := by
  set φ := chartAt (E 2) p with hφd
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ φ.source := mem_chart_source _ p
  set l := fderiv ℝ (h ∘ φ.symm) (φ p) with hl
  have hl0 : l ≠ 0 := hr
  set m : E 2 →L[ℝ] ℝ := (-l (e 1)) • EuclideanSpace.proj 0 + l (e 0) • EuclideanSpace.proj 1 with hm
  have hlu : ∀ u : E 2, l u = u 0 * l (e 0) + u 1 * l (e 1) := by
    intro u
    have h1 : u = u 0 • e 0 + u 1 • e 1 := by
      ext i; fin_cases i <;> simp [e]
    conv_lhs => rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hmu : ∀ u : E 2, m u = -l (e 1) * u 0 + l (e 0) * u 1 := fun u => by simp [hm]
  have hinj : Function.Injective (l.prod m).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h1 : l u = 0 := congrArg Prod.fst hu
    have h2 : m u = 0 := congrArg Prod.snd hu
    rw [hlu] at h1
    rw [hmu] at h2
    have hpos : l (e 0) ^ 2 + l (e 1) ^ 2 ≠ 0 := by
      intro h0
      have h3 : l (e 0) = 0 := by nlinarith [sq_nonneg (l (e 0)), sq_nonneg (l (e 1))]
      have h4 : l (e 1) = 0 := by nlinarith [sq_nonneg (l (e 0)), sq_nonneg (l (e 1))]
      exact hl0 (by ext u; rw [hlu, h3, h4]; simp)
    ext i; fin_cases i
    · exact (mul_eq_zero.mp (by linear_combination l (e 0) * h1 - l (e 1) * h2 :
        (l (e 0) ^ 2 + l (e 1) ^ 2) * u 0 = 0)).resolve_left hpos
    · exact (mul_eq_zero.mp (by linear_combination l (e 1) * h1 + l (e 0) * h2 :
        (l (e 0) ^ 2 + l (e 1) ^ 2) * u 1 = 0)).resolve_left hpos
  set eq : E 2 ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofInjectiveOfFinrankEq (l.prod m).toLinearMap hinj
    (by simp)).toContinuousLinearEquiv with heq
  have hs : ∀ᶠ x in 𝓝 (φ p), ContDiffAt ℝ ∞ (h ∘ φ.symm) x := by
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hp)] with x hx
    exact (ContMDiffAt.comp x (hh _)
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_target.mem_nhds hx))).contDiffAt
  have hΘs : ∀ᶠ x in 𝓝 (φ p), ContDiffAt ℝ ∞ (fun x => ((h ∘ φ.symm) x, m x)) x := by
    filter_upwards [hs] with x hx using hx.prodMk m.contDiff.contDiffAt
  have hΘd : HasFDerivAt (fun x => ((h ∘ φ.symm) x, m x)) (eq : E 2 →L[ℝ] ℝ × ℝ) (φ p) := by
    have h1 : HasFDerivAt (h ∘ φ.symm) l (φ p) :=
      (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    exact h1.prodMk m.hasFDerivAt
  obtain ⟨Φ, hΦ, hΦ0, -, hΦs⟩ := exists_local_inverse eq hΘs hΘd
  set y₀ := m (φ p) with hy₀
  have hΦp : Φ (φ p) = (h p, y₀) := by
    rw [hΦ]
    simp only [Function.comp_apply, φ.left_inv hp, hy₀]
  have ht : (h p, y₀) ∈ Φ.target := by rw [← hΦp]; exact Φ.map_source hΦ0
  have hinv : Φ.symm (h p, y₀) = φ p := by rw [← hΦp, Φ.left_inv hΦ0]
  set a : ℝ → ℝ × ℝ := fun x => (h p, y₀ + x) with ha
  have hac : Tendsto a (𝓝 0) (𝓝 (h p, y₀)) := by
    have : ContinuousAt a 0 := by fun_prop
    simpa [ContinuousAt, ha] using this
  have hat : ∀ᶠ x in 𝓝 0, a x ∈ Φ.target := hac.eventually (Φ.open_target.mem_nhds ht)
  have hΦc : Tendsto (fun x => Φ.symm (a x)) (𝓝 0) (𝓝 (φ p)) := by
    have := (Φ.continuousAt_symm ht).tendsto
    rw [hinv] at this
    exact this.comp hac
  have hΦt : ∀ᶠ x in 𝓝 0, Φ.symm (a x) ∈ φ.target :=
    hΦc.eventually (φ.open_target.mem_nhds (φ.map_source hp))
  have hval : ∀ x, a x ∈ Φ.target → h (φ.symm (Φ.symm (a x))) = h p ∧ m (Φ.symm (a x)) = y₀ + x := by
    intro x hx
    have h1 := Φ.right_inv hx
    rw [hΦ] at h1
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  refine ⟨fun x => φ.symm (Φ.symm (a x)), fun q => m (φ q) - y₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ha, add_zero, hinv, φ.left_inv hp]
  · filter_upwards [hat, hΦt] with x h1 h2
    refine ContMDiffAt.comp x ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds h2)) (ContDiffAt.contMDiffAt ?_)
    exact ContDiffAt.comp x (g := Φ.symm) (hΦs _ h1) (by simp only [ha]; fun_prop)
  · filter_upwards [hat] with x h1 using (hval x h1).1
  · filter_upwards [φ.open_source.mem_nhds hp] with q hq
    have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ φ q :=
      (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hq)
    exact ContMDiffAt.comp (I' := 𝓡 2) q (g := fun x => m x - y₀) (f := φ)
      (m.contDiff.contDiffAt.sub contDiffAt_const).contMDiffAt h1
  · filter_upwards [hat, hΦt] with x h1 h2
    simp only [φ.right_inv h2, (hval x h1).2]
    ring
  · filter_upwards [φ.open_source.mem_nhds hp,
      (φ.continuousAt hp).eventually (Φ.open_source.mem_nhds hΦ0)] with q h1 h2 h3
    have h4 : a (m (φ q) - y₀) = Φ (φ q) := by
      rw [hΦ]
      simp [ha, φ.left_inv h1, h3]
    rw [h4, Φ.left_inv h2, φ.left_inv h1]

section Main

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] {h : M → ℝ} (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
  {K : Set M} {t : ℝ}

include hh

theorem RegCurve.localLine (hK : RegCurve h K t) {P : M × ℝ} (hP : P ∈ K ×ˢ {(0 : ℝ)}) :
    LocalLine (K ×ˢ {(0 : ℝ)}) P := by
  obtain ⟨p, z⟩ := P
  obtain ⟨hp, rfl⟩ : p ∈ K ∧ z = 0 := hP
  obtain ⟨c, g, h0, hc, hlev, hg, hgc, hcg⟩ := exists_level_line hh (hK.reg p hp)
  have hct : Tendsto c (𝓝 0) (𝓝 p) := by
    have := hc.self_of_nhds.continuousAt.tendsto
    rwa [h0] at this
  refine ⟨fun x => (c x, 0), g, by simp [h0], hc, ?_, ?_, hg, hgc, ?_⟩
  · filter_upwards [hc] with x hx using hx.continuousAt.prodMk continuousAt_const
  · filter_upwards [hlev, hct.eventually (hK.isOpen p hp)] with x h1 h2
    exact ⟨h2 (h1.trans (hK.level p hp)), rfl⟩
  · have h1 : ∀ᶠ Q : M × ℝ in 𝓝 (p, 0), h Q.1 = h p → c (g Q.1) = Q.1 :=
      (continuous_fst.tendsto (p, (0 : ℝ))).eventually (p := fun q => h q = h p → c (g q) = q) hcg
    filter_upwards [h1] with Q h2 hQ
    refine Prod.ext (h2 ((hK.level _ hQ.1).trans (hK.level p hp).symm)) ?_
    exact (show Q.2 = 0 from hQ.2).symm

theorem RegCurve.exists_param (hK : RegCurve h K t) :
    ∃ (ι : Type u) (_ : Finite ι) (δ : ι → ℝ → M) (T : ι → ℝ), Param K ι δ T := by
  obtain ⟨ι, hι, γ, T, H⟩ := exists_circles_of_localLine (hK.compact.prod isCompact_singleton)
    fun P hP => hK.localLine hh hP
  have h0 : ∀ i x, (γ i x).2 = 0 := fun i x => (H.mem i x).2
  have hγ : ∀ i x, γ i x = ((γ i x).1, 0) := fun i x => Prod.ext rfl (h0 i x)
  refine ⟨ι, hι, fun i x => (γ i x).1, T, H.pos, H.smooth, fun i x => (H.mem i x).1, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, x, hx⟩ := H.cover (p, 0) ⟨hp, rfl⟩
    exact ⟨i, x, by simp [hx]⟩
  · intro i k x
    simp only [H.periodic]
  · intro i j x y hxy
    refine H.inj i j x y ?_
    rw [hγ i x, hγ j y]
    exact Prod.ext hxy rfl
  · intro i x₀
    obtain ⟨g, h1, h2, h3⟩ := H.inverse i x₀
    refine ⟨g, h1, h2, ?_⟩
    have h4 : Tendsto (fun q : M => (q, (0 : ℝ))) (𝓝 (γ i x₀).1) (𝓝 (γ i x₀)) := by
      conv_rhs => rw [hγ i x₀]
      exact (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [h4.eventually h3] with q hq hqK
    rw [hq ⟨hqK, rfl⟩]

end Main

section Extension

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Set M} {ι : Type u} {δ : ι → ℝ → M} {T : ι → ℝ}

/-- Periodic functions along the parametrizations come from smooth functions on `M`. -/
theorem Param.exists_family (P : Param K ι δ T) (hK : IsClosed K) {f : ι → ℝ → ℝ → V}
    (hf : ∀ i, ContDiff ℝ ∞ fun y : ℝ × ℝ => f i y.1 y.2)
    (hper : ∀ i τ (k : ℤ) x, f i τ (x + k * T i) = f i τ x) :
    ∃ F : ℝ → M → V, (∀ τ p, SmF F τ p) ∧ ∀ i τ x, F τ (δ i x) = f i τ x := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E 2) M
  haveI : SigmaCompactSpace (ℝ × M) := inferInstance
  set s : ℝ × M → Set V := fun z => {v | ∀ i x, δ i x = z.2 → v = f i z.1 x} with hs
  have hconv : ∀ z, Convex ℝ (s z) := by
    intro z v hv w hw a b _ _ hab i x hx
    rw [hv i x hx, hw i x hx, ← add_smul, hab, one_smul]
  have hloc : ∀ z : ℝ × M, ∃ U ∈ 𝓝 z, ∃ g : ℝ × M → V,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, V) ∞ g U ∧ ∀ y ∈ U, g y ∈ s y := by
    rintro ⟨τ, q⟩
    by_cases hq : q ∈ K
    · obtain ⟨i, x₀, rfl⟩ := P.cover q hq
      obtain ⟨g, h1, h2, h3⟩ := P.inverse i x₀
      have h4 : ∀ᶠ z : ℝ × M in 𝓝 (τ, δ i x₀),
          ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ g z.2 ∧ (z.2 ∈ K → δ i (g z.2) = z.2) :=
        (continuous_snd.tendsto (τ, δ i x₀)).eventually
          (p := fun q => ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ g q ∧ (q ∈ K → δ i (g q) = q)) (h1.and h3)
      refine ⟨_, h4, fun z => f i z.1 (g z.2), ?_, ?_⟩
      · intro z hz
        refine ContMDiffAt.contMDiffWithinAt ?_
        exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) z (g := fun y : ℝ × ℝ => f i y.1 y.2)
          (f := fun z : ℝ × M => (z.1, g z.2)) (hf i).contDiffAt.contMDiffAt
          (contMDiffAt_fst.prodMk_space (ContMDiffAt.comp z hz.1 contMDiffAt_snd))
      · rintro z ⟨-, hz⟩ j x hx
        have h5 := hz (hx ▸ P.mem j x)
        obtain ⟨rfl, k, hk⟩ := P.inj i j _ _ (h5.trans hx.symm)
        rw [hk, hper]
    · refine ⟨univ ×ˢ Kᶜ, (isOpen_univ.prod hK.isOpen_compl).mem_nhds ⟨mem_univ _, hq⟩,
        fun _ => 0, contMDiffOn_const, ?_⟩
      rintro z ⟨-, hz⟩ j x hx
      exact absurd (hx ▸ P.mem j x) hz
  obtain ⟨F, hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (𝓘(ℝ, ℝ).prod (𝓡 2)) (n := (⊤ : ℕ∞)) hconv hloc
  exact ⟨fun τ q => F (τ, q), fun τ p => Eventually.of_forall fun z => F.contMDiff z,
    fun i τ x => hF (τ, δ i x) i x rfl⟩

theorem Param.exists_map (P : Param K ι δ T) (hK : IsClosed K) {f : ι → ℝ → V}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hper : ∀ i (k : ℤ) x, f i (x + k * T i) = f i x) :
    ∃ X : M → V, (∀ p, SmF (fun _ => X) 0 p) ∧ ∀ i x, X (δ i x) = f i x := by
  obtain ⟨F, h1, h2⟩ := P.exists_family hK (f := fun i _ x => f i x)
    (fun i => (hf i).comp contDiff_snd) fun i _ => hper i
  refine ⟨F 0, fun p => ?_, fun i x => h2 i 0 x⟩
  have h3 : Tendsto (fun z : ℝ × M => ((0 : ℝ), z.2)) (𝓝 (0, p)) (𝓝 (0, p)) :=
    (continuous_const.prodMk continuous_snd).continuousAt
  filter_upwards [h3.eventually (h1 0 p)] with z hz
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod (𝓡 2)) z (g := fun z : ℝ × M => F z.1 z.2)
    (f := fun z : ℝ × M => ((0 : ℝ), z.2)) hz (contMDiffAt_const.prodMk contMDiffAt_snd)

end Extension

section Path

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] {h : M → ℝ} (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {K : Set M} {t : ℝ} {ι : Type u} {δ : ι → ℝ → M} {T : ι → ℝ}

include hh

theorem Param.nice (P : Param K ι δ T) (hK : RegCurve h K t) {F : ℝ → M → V} {τ : ℝ} {i : ι} {x : ℝ}
    (hF : SmF F τ (δ i x)) (hd : deriv (fun x => F τ (δ i x)) x ≠ 0) : Nice h F τ (δ i x) := by
  refine nice_of_curve hh (hK.reg _ (P.mem i x)) hF rfl (P.smooth i x) ?_ hd
  exact Eventually.of_forall fun y => (hK.level _ (P.mem i y)).trans (hK.level _ (P.mem i x)).symm

omit [T2Space M] [FiniteDimensional ℝ V] hh in
theorem Param.deriv_ne (P : Param K ι δ T) (hK : RegCurve h K t) {F : ℝ → M → V} {τ : ℝ} {i : ι}
    {x : ℝ} (hF : Nice h F τ (δ i x)) : deriv (fun x => F τ (δ i x)) x ≠ 0 := by
  obtain ⟨hs, φ, hφ, hp, G, hG, hz⟩ := hF
  intro h0
  have hδ := P.smooth i x
  have hδ' : Tendsto (fun y => (τ, δ i y)) (𝓝 x) (𝓝 (τ, δ i x)) :=
    continuousAt_const.prodMk hδ.continuousAt
  have hf : ContDiffAt ℝ ∞ (fun y => F τ (δ i y)) x := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (fun y => (τ, δ i y)) x :=
      contMDiffAt_const.prodMk hδ
    exact (ContMDiffAt.comp x (g := fun z : ℝ × M => F z.1 z.2) (f := fun y => (τ, δ i y))
      hs.self_of_nhds h1).contDiffAt
  have hf0 : HasDerivAt (fun y => F τ (δ i y)) 0 x :=
    h0 ▸ (hf.differentiableAt (by simp)).hasDerivAt
  have d1 : HasDerivAt (fun y => (τ, t, F τ (δ i y))) (0, 0, 0) x :=
    (hasDerivAt_const x τ).prodMk ((hasDerivAt_const x t).prodMk hf0)
  have hG' : DifferentiableAt ℝ G (τ, t, F τ (δ i x)) := by
    have := hG.self_of_nhds
    rw [hK.level _ (P.mem i x)] at this
    exact this.differentiableAt (by simp)
  have d2 : HasDerivAt (fun y => G (τ, t, F τ (δ i y))) 0 x := by
    have h2 := hG'.hasFDerivAt.comp_hasDerivAt x d1
    have h3 : ((0, 0, 0) : ℝ × ℝ × V) = 0 := rfl
    rw [h3, map_zero] at h2
    exact h2
  have d3 : HasDerivAt (fun y => φ (δ i y)) 0 x := by
    refine d2.congr_of_eventuallyEq ?_
    filter_upwards [hδ'.eventually hz] with y hy
    rw [← hy, hK.level _ (P.mem i y)]
  obtain ⟨g, hg1, hg2, -⟩ := P.inverse i x
  have hT : φ (δ i x) ∈ φ.target := φ.map_source hp
  have hg3 : ContDiffAt ℝ ∞ (g ∘ φ.symm) (φ (δ i x)) := by
    have h2 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ g (φ.symm (φ (δ i x))) := by
      rw [φ.left_inv hp]; exact hg1.self_of_nhds
    exact (ContMDiffAt.comp (φ (δ i x)) h2 ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds hT))).contDiffAt
  have d4 : HasDerivAt (fun y => (g ∘ φ.symm) (φ (δ i y))) 0 x := by
    have h2 := (hg3.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x d3
    rw [map_zero] at h2
    exact h2
  have d5 : HasDerivAt (fun y : ℝ => y) 0 x := by
    refine d4.congr_of_eventuallyEq ?_
    filter_upwards [hg2, hδ.continuousAt.eventually (φ.open_source.mem_nhds hp)] with y h1 h2
    simp only [Function.comp_apply, φ.left_inv h2, h1]
  exact one_ne_zero ((hasDerivAt_id x).unique d5)

/-- Two maps with the same values on `K` are joined. -/
theorem Param.isoOn_of_eqOn (P : Param K ι δ T) (hK : RegCurve h K t) {X Y : M → V}
    (hX : ∀ p ∈ K, Nice h (fun _ => X) 0 p) (hi : InjOn X K) (hY : ∀ p ∈ K, SmF (fun _ => Y) 0 p)
    (he : ∀ p ∈ K, X p = Y p) : IsoOn h K X Y := by
  have hval : ∀ τ : ℝ, ∀ p ∈ K, X p + τ • (Y p - X p) = X p := fun τ p hp => by
    rw [he p hp]; simp
  refine ⟨fun τ p => X p + τ • (Y p - X p), fun τ _ p hp => ?_, fun τ _ p hp q hq hpq => ?_,
    fun p _ => Eventually.of_forall fun q => by simp, fun p _ => Eventually.of_forall fun q => by simp⟩
  · obtain ⟨i, x, rfl⟩ := P.cover p hp
    refine P.nice hh hK ?_ ?_
    · have h1 : SmF (fun _ => X) τ (δ i x) := ((hX _ hp).const_any hh τ).1
      have h2 : SmF (fun _ => Y) τ (δ i x) := smF_const (hY _ hp).of_const
      filter_upwards [h1, h2] with z a b
      exact a.add (contMDiffAt_fst.smul (b.sub a))
    · have h3 : (fun x => X (δ i x) + τ • (Y (δ i x) - X (δ i x))) = fun x => X (δ i x) :=
        funext fun y => hval τ _ (P.mem i y)
      rw [h3]
      exact P.deriv_ne hK (F := fun _ => X) (hX _ hp)
  · exact hi hp hq ((hval τ p hp).symm.trans (hpq.trans (hval τ q hq)))

/-- Two maps are joined if their values along the parametrizations are joined. -/
theorem Param.isoOn [SecondCountableTopology M] (P : Param K ι δ T) (hK : RegCurve h K t)
    {X Y : M → V} (hX : ∀ p ∈ K, SmF (fun _ => X) 0 p) (hY : ∀ p ∈ K, SmF (fun _ => Y) 0 p)
    {f : ι → ℝ → ℝ → V} (hf : ∀ i, ContDiff ℝ ∞ fun y : ℝ × ℝ => f i y.1 y.2)
    (hper : ∀ i τ (k : ℤ) x, f i τ (x + k * T i) = f i τ x)
    (hd : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, deriv (f i τ) x ≠ 0)
    (hi : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i j x y, f i τ x = f j τ y → i = j ∧ ∃ k : ℤ, y = x + k * T i)
    (h0 : ∀ i x, X (δ i x) = f i 0 x) (h1 : ∀ i x, Y (δ i x) = f i 1 x) : IsoOn h K X Y := by
  obtain ⟨F, hF1, hF2⟩ := P.exists_family hK.compact.isClosed hf hper
  have hN : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, Nice h F τ p := by
    intro τ hτ p hp
    obtain ⟨i, x, rfl⟩ := P.cover p hp
    refine P.nice hh hK (hF1 τ _) ?_
    simp only [hF2]
    exact hd i τ hτ x
  have hI : ∀ τ ∈ Icc (0 : ℝ) 1, InjOn (F τ) K := by
    intro τ hτ p hp q hq hpq
    obtain ⟨i, x, rfl⟩ := P.cover p hp
    obtain ⟨j, y, rfl⟩ := P.cover q hq
    rw [hF2, hF2] at hpq
    obtain ⟨rfl, k, rfl⟩ := hi τ hτ i j x y hpq
    rw [P.periodic]
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have c1 : IsoOn h K (F 0) (F 1) :=
    ⟨F, hN, hI, fun _ _ => Eventually.of_forall fun _ => rfl,
      fun _ _ => Eventually.of_forall fun _ => rfl⟩
  have c0 : IsoOn h K (F 0) X := P.isoOn_of_eqOn hh hK (fun p hp => (hN 0 m0 p hp).slice hh)
    (hI 0 m0) hX fun p hp => by
      obtain ⟨i, x, rfl⟩ := P.cover p hp
      rw [hF2, h0]
  have c2 : IsoOn h K (F 1) Y := P.isoOn_of_eqOn hh hK (fun p hp => (hN 1 m1 p hp).slice hh)
    (hI 1 m1) hY fun p hp => by
      obtain ⟨i, x, rfl⟩ := P.cover p hp
      rw [hF2, h1]
  exact (c0.symm hh).trans hh (c1.trans hh c2)

end Path

end SurfaceEmbedding.HeightLift
