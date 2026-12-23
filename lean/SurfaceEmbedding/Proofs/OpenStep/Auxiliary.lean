-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.OpenStep.Patch
public import SurfaceEmbedding.Proofs.ClosedExtension

@[expose] public section

/-!
# The closed auxiliary surface of a step

A compact piece of an immersed surface lies in a closed immersed surface with nowhere-zero second form.
On the auxiliary surface we construct the coordinates that detect the old lift over a compact set.
-/

namespace SurfaceEmbedding.OpenStep

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

/-- A lift on a closed surface is an embedding if it is injective. -/
theorem liftEmb_of_injective {S : Type*} [TopologicalSpace S] [ChartedSpace (E 2) S] [CompactSpace S]
    {Φ : S → E 4} (hΦ : Imm Φ) {k : ℕ} {v : S → E k} (hv : Smooth v)
    (h : ∀ s t, Φ s = Φ t → v s = v t → s = t) : LiftEmb v Φ := by
  refine ⟨hΦ, (Continuous.isClosedEmbedding (hΦ.1.continuous.prodMk hv.continuous) ?_).isEmbedding⟩
  intro s t hst
  exact h s t (congrArg Prod.fst hst) (congrArg Prod.snd hst)

/-- Coordinates of a finite-dimensional space. -/
theorem exists_coordinates (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : ∃ (m : ℕ) (L : V →L[ℝ] E m), Function.Injective L :=
  ⟨_, (toEuclidean (E := V)).toContinuousLinearMap, (toEuclidean (E := V)).injective⟩

/-- A fine bound without any condition. -/
noncomputable def trivialBound {S : Type*} [TopologicalSpace S] [ChartedSpace (E 2) S]
    (φ : OpenPartialHomeomorph S (E 2)) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S) :
    FineBound S where
  chart _ := φ
  chart_mem _ := hφ
  K _ := ∅
  isCompact_K _ := isCompact_empty
  K_subset _ := empty_subset _
  locallyFinite := by
    intro p
    refine ⟨univ, univ_mem, ?_⟩
    simp
  bound _ := 1
  bound_pos _ := one_pos

/-- The closed surface of `exists_closed_extension` with a nowhere-zero second form. -/
theorem exists_auxiliary (h25 : Lemma25.{u}) {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] {F n : M → E 4} (hF : Imm F)
    (hn : IsUnitNormalOn F n univ) (hnz : NonzeroOn F univ) {K : Set M} (hK : IsCompact K)
    (hne : K.Nonempty) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (_ : ChartedSpace (E 2) S) (_ : IsManifold (𝓡 2) ∞ S)
      (_ : T2Space S) (_ : SecondCountableTopology S) (_ : CompactSpace S)
      (j : OpenPartialHomeomorph M S) (Φ ν : S → E 4),
      K ⊆ j.source ∧ IsPatch j ∧ Imm Φ ∧ IsUnitNormalOn Φ ν univ ∧ NonzeroOn Φ univ ∧
      ∀ p ∈ j.source, Φ (j p) = F p ∧ ν (j p) = n p := by
  obtain ⟨S, i1, i2, i3, i4, i5, i6, j, Φ, ν, hKj, hj, hj', hΦ, hν, he⟩ :=
    exists_closed_extension hF hn hK
  have hp : IsPatch j := ⟨hj, hj'⟩
  obtain ⟨m, v, hv, hvc, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := S)
  have hv' : Smooth v := hv
  have hlift : LiftEmb v Φ := liftEmb_of_injective hΦ hv' fun s t _ h => hvc.injective h
  have hnear : ∀ p ∈ j.source, F =ᶠ[𝓝 p] Φ ∘ j := fun p hp => by
    filter_upwards [j.open_source.mem_nhds hp] with q hq using (he q hq).1.symm
  have hnzO : NonzeroOn Φ j.target := by
    intro s hs
    obtain ⟨p, hps, rfl⟩ : ∃ p ∈ j.source, j p = s := ⟨j.symm s, j.map_target hs, j.right_inv hs⟩
    obtain ⟨a, b, hab⟩ := hnz p (mem_univ _)
    exact ⟨tang j p a, tang j p b, by rwa [secondForm_tang hp hps hF hΦ (hnear p hps)]⟩
  obtain ⟨p₀, hp₀⟩ := hne
  have hL : IsCompact (j '' K) := hK.image_of_continuousOn (j.continuousOn.mono hKj)
  have hLO : j '' K ⊆ j.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact j.map_source (hKj hp)
  let d₀ : Fin 0 → CoordDisk S := fun i => i.elim0
  have hν' : IsUnitNormalOn Φ ν (∅ : Set S)ᶜ := by rwa [compl_empty]
  have hpos : Position d₀ :=
    ⟨locallyFinite_of_finite _, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩
  have hbd : ∀ (Ψ μ : S → E 4) (U : Set S), BoundaryOn Ψ μ d₀ U := fun _ _ _ =>
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨Φ', ν', h1, h2, h3, -, -, -, ⟨O', hO', hLO', h4⟩, -⟩ :=
    h25 S Φ ν m v (Fin 0) d₀ ∅ (j '' K) j.target hv' hlift finite_empty (empty_subset _) hL.isClosed
      j.open_target hLO hν' hpos (fun i => i.elim0) hnzO (hbd _ _ _) (fun i => i.elim0)
      (trivialBound (chartAt (E 2) (j p₀)) (IsManifold.chart_mem_maximalAtlas _))
  have hW : IsOpen (j.source ∩ j ⁻¹' O') := j.isOpen_inter_preimage hO'
  rw [compl_empty] at h3
  refine ⟨S, i1, i2, i3, i4, i5, i6, j.restrOpen _ hW, Φ', ν', ?_, hp.restrOpen hW, h1.1, h3, h2, ?_⟩
  · intro p hp
    rw [j.restrOpen_source]
    exact ⟨hKj hp, hKj hp, hLO' (mem_image_of_mem j hp)⟩
  · intro p hp
    rw [j.restrOpen_source] at hp
    have h5 := h4 (j p) hp.2.2
    exact ⟨h5.1.trans (he p hp.1).1, h5.2.trans (he p hp.1).2⟩

section Detect

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [TopologicalSpace S]
  [ChartedSpace (E 2) S] {j : OpenPartialHomeomorph M S}

/-- A map that vanishes off a compact set in the image of a patch is smooth if it is smooth there. -/
theorem contMDiff_of_patch {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [T2Space S]
    (h : IsPatch j) {K : Set M} (hK : IsCompact K) (hKj : K ⊆ j.source) {g : S → V} {g' : M → V}
    (hg' : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ g') (he : ∀ p ∈ j.source, g (j p) = g' p)
    (h0 : ∀ s ∉ j '' K, g s = 0) : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ g := by
  intro s
  by_cases hs : s ∈ j.target
  · have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, V) ∞ (g' ∘ j.symm) s :=
      ContMDiffAt.comp s (hg' _) (h.contMDiffAt_symm hs)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [j.open_target.mem_nhds hs] with t ht
    rw [Function.comp_apply, ← he _ (j.map_target ht), j.right_inv ht]
  · have hc : IsClosed (j '' K) := (hK.image_of_continuousOn (j.continuousOn.mono hKj)).isClosed
    have hs' : s ∉ j '' K := by
      rintro ⟨p, hp, rfl⟩
      exact hs (j.map_source (hKj hp))
    refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [hc.isOpen_compl.mem_nhds hs'] with t ht using h0 t ht

/-- A function on the patch, extended by zero. -/
noncomputable def extend {V : Type*} [Zero V] (j : OpenPartialHomeomorph M S) (g : M → V) (s : S) : V :=
  open Classical in if s ∈ j.target then g (j.symm s) else 0

omit [ChartedSpace (E 2) M] [ChartedSpace (E 2) S] in
theorem extend_apply {V : Type*} [Zero V] (g : M → V) {p : M} (hp : p ∈ j.source) :
    extend j g (j p) = g p := by
  rw [extend, ite_eq_left (j.map_source hp), j.left_inv hp]

omit [ChartedSpace (E 2) M] [ChartedSpace (E 2) S] in
theorem extend_eq_zero {V : Type*} [Zero V] {g : M → V} {K : Set M} (h0 : ∀ p ∉ K, g p = 0) {s : S}
    (hs : s ∉ j '' K) : extend j g s = 0 := by
  rw [extend]
  split_ifs with h
  · exact h0 _ fun hK => hs ⟨_, hK, j.right_inv h⟩
  · rfl

theorem contMDiff_extend {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [T2Space S]
    (h : IsPatch j) {K : Set M} (hK : IsCompact K) (hKj : K ⊆ j.source) {g : M → V}
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ g) (h0 : ∀ p ∉ K, g p = 0) :
    ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ (extend j g) :=
  contMDiff_of_patch h hK hKj hg (fun _ hp => extend_apply g hp) fun _ hs => extend_eq_zero h0 hs

/-- Coordinates on the auxiliary surface that make the lift of `Φ` an embedding and see no more than the
old coordinates `w` over the set where `χ = 1`. -/
theorem exists_detect [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] (h : IsPatch j)
    {F : M → E 4} {Φ : S → E 4} (hΦ : Imm Φ) (hFΦ : ∀ p ∈ j.source, Φ (j p) = F p) {k : ℕ}
    {w : M → E k} (hw : Smooth w) (hF : LiftEmb w F) {χ : M → ℝ}
    (hχ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ χ) {K : Set M} (hK : IsCompact K) (hKj : K ⊆ j.source)
    (h0 : ∀ p ∉ K, χ p = 0) :
    ∃ (m : ℕ) (v : S → E m), Smooth v ∧ LiftEmb v Φ ∧
      ∀ p ∈ j.source, ∀ q ∈ j.source, χ p = 1 → χ q = 1 → w p = w q → v (j p) = v (j q) := by
  obtain ⟨m, b, hb, hbc, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := S)
  set η : S → ℝ := extend j χ with hη
  have hηs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ η := contMDiff_extend h hK hKj hχ h0
  have hcws : ContMDiff (𝓡 2) 𝓘(ℝ, E k) ∞ (extend j fun p => χ p • w p) :=
    contMDiff_extend h hK hKj (hχ.smul hw) fun p hp => by rw [h0 p hp, zero_smul]
  have h1s : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun s => 1 - η s := contMDiff_const.sub hηs
  let v₀ : S → E k × E m × ℝ := fun s => (extend j (fun p => χ p • w p) s, (1 - η s) • b s, 1 - η s)
  have hv₀ : ContMDiff (𝓡 2) 𝓘(ℝ, E k × E m × ℝ) ∞ v₀ :=
    hcws.prodMk_space ((h1s.smul hb).prodMk_space h1s)
  obtain ⟨m', L, hL⟩ := exists_coordinates (E k × E m × ℝ)
  have hv : Smooth fun s => L (v₀ s) := L.contDiff.contMDiff.comp hv₀
  refine ⟨_, fun s => L (v₀ s), hv, liftEmb_of_injective hΦ hv fun s t hst hvst => ?_,
    fun p hp q hq hp1 hq1 hpq => ?_⟩
  · have h2 : v₀ s = v₀ t := hL hvst
    have h3 : extend j (fun p => χ p • w p) s = extend j (fun p => χ p • w p) t :=
      congrArg Prod.fst h2
    have h4 : (1 - η s) • b s = (1 - η t) • b t := congrArg (fun z => z.2.1) h2
    have h5 : 1 - η s = 1 - η t := congrArg (fun z => z.2.2) h2
    by_cases h6 : 1 - η s = 0
    · have h7 : ∀ s, 1 - η s = 0 → ∃ p ∈ j.source, j p = s ∧ χ p = 1 := by
        intro s hs
        have h8 : η s = 1 := by linarith
        by_cases hst : s ∈ j.target
        · refine ⟨j.symm s, j.map_target hst, j.right_inv hst, ?_⟩
          rw [← h8, ← extend_apply χ (j.map_target hst), j.right_inv hst]
        · rw [hη, extend, ite_eq_right hst] at h8
          exact absurd h8 zero_ne_one
      obtain ⟨p, hp, rfl, hp1⟩ := h7 s h6
      obtain ⟨q, hq, rfl, hq1⟩ := h7 t (h5 ▸ h6)
      rw [extend_apply _ hp, extend_apply _ hq, hp1, hq1, one_smul, one_smul] at h3
      rw [hFΦ p hp, hFΦ q hq] at hst
      rw [hF.2.injective (Prod.ext hst h3)]
    · rw [← h5] at h4
      exact hbc.injective (smul_right_injective _ h6 h4)
  · have h2 : v₀ (j p) = v₀ (j q) := by
      have h3 : η (j p) = 1 := (extend_apply χ hp).trans hp1
      have h4 : η (j q) = 1 := (extend_apply χ hq).trans hq1
      simp only [v₀, h3, h4, extend_apply _ hp, extend_apply _ hq, hp1, hq1, hpq, sub_self, zero_smul]
    exact congrArg L h2

end Detect

end SurfaceEmbedding.OpenStep
