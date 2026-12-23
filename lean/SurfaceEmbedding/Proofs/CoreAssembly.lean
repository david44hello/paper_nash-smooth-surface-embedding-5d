-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CoreAssembly.Combine
public import SurfaceEmbedding.Proofs.Isotopy

@[expose] public section

/-!
# Proposition 3.1 from the intermediate results

Let the normal Euler number of `F` be `2 e`. The map is changed near `|e|` centres with negative curvature,
one after the other. At each centre a normal field with a quadratic zero of the sign of `e` is given. By the
index criterion these fields extend to a unit normal off the centres. The second part of the construction
then gives the isometric immersion. The case `e = 0` needs no centre and is included.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

namespace CoreAssembly

/-- The change of the map near the centres in a finite set `S`, one after the other. -/
theorem exists_changes (hloc : LocalCore.{u}) {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] (g : Met M)
    {F : M → E 4} {k : ℕ} {u : M → E k} (hu : Smooth u) (hF : LiftEmb u F) (hs : Short g F) {s : ℝ}
    (hs1 : s = 1 ∨ s = -1) {m : ℕ} {c : Fin m → M} (hc : ∀ i, gaussK g (c i) < 0) {W : Fin m → Set M}
    (hW : ∀ i, IsOpen (W i) ∧ c i ∈ W i) (hd : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (S : Finset (Fin m)) : ∀ ε > 0, ∃ F' : M → E 4, LiftEmb u F' ∧ LiftIsotopic u F F' ∧
      (∀ q, dist (F' q) (F q) < ε) ∧ (∀ i ∉ S, ∀ q ∈ W i, F' q = F q) ∧
      (∃ K ⊆ ⋃ i, W i, IsClosed K ∧ ∀ q ∉ K, F' q = F q) ∧
      ∀ i ∈ S, ∃ (D : CoordDisk M) (N : ℕ) (d : Fin N → CoordDisk M) (b : Fin N → M → ℝ) (ψ : M → ℝ)
        (h : Ten M) (U V : Set M) (τ : M → E 4), CoreAt g F' s (c i) (W i) D d b ψ h U V τ := by
  induction S using Finset.induction_on with
  | empty =>
    exact fun ε hε => ⟨F, hF, SmoothPath.refl hF.1.1 hF, fun q => by simpa using hε,
      fun _ _ _ _ => rfl, ⟨∅, empty_subset _, isClosed_empty, fun _ _ => rfl⟩,
      fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i S hi ih =>
    intro ε hε
    obtain ⟨F₁, h1, h2, h3, h4, ⟨K₁, hK₁, hK₁c, h5⟩, h6⟩ := ih (ε / 2) (half_pos hε)
    have hshort : ∀ q ∈ W i, ∀ v : TangentSpace (𝓡 2) q, v ≠ 0 → gam F₁ q v v < g.inner q v v := by
      intro q hq v hv
      have h7 : F₁ =ᶠ[𝓝 q] F := by
        filter_upwards [(hW i).1.mem_nhds hq] with x hx using h4 i hi x hx
      rw [gam_congr h7]
      exact hs.2 q v hv
    obtain ⟨F₂, k1, k2, k3, ⟨K, hK, hKc, k4⟩, k5⟩ := hloc M g F₁ k u s (c i) (W i) hu h1 (hW i).1
      (hW i).2 hshort (hc i) hs1 (ε / 2) (half_pos hε)
    have hout : ∀ j, j ≠ i → ∀ q ∈ W j, F₂ q = F₁ q := fun j hj q hq =>
      k4 q fun hqK => disjoint_left.1 (hd j i hj) hq (hK hqK)
    refine ⟨F₂, k1, h2.trans k2, fun q => ?_, fun j hj q hq => ?_,
      ⟨K₁ ∪ K, union_subset hK₁ (hK.trans (subset_iUnion W i)), hK₁c.union hKc, fun q hq => ?_⟩,
      fun j hj => ?_⟩
    · linarith [dist_triangle (F₂ q) (F₁ q) (F q), h3 q, k3 q]
    · rw [Finset.mem_insert, not_or] at hj
      rw [hout j hj.1 q hq, h4 j hj.2 q hq]
    · rw [mem_union, not_or] at hq
      rw [k4 q hq.2, h5 q hq.1]
    · by_cases hji : j = i
      · subst hji
        exact k5
      · obtain ⟨D, N, d, b, ψ, h, U, V, τ, hcore⟩ := h6 j ((Finset.mem_insert.1 hj).resolve_left hji)
        exact ⟨D, N, d, b, ψ, h, U, V, τ,
          coreAt_congr (hW j).1 (fun q hq => (hout j hji q hq).symm) hcore⟩

/-- The normal Euler number does not change along a lifted isotopy. -/
theorem hasNormalEuler_of_liftIsotopic (hinv : NormalEulerInvariant.{u}) {M : Type u}
    [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] {k : ℕ} {u : M → E k}
    {F F' : M → E 4} (h : LiftIsotopic u F F') {e : ℤ} (he : HasNormalEuler F e) :
    HasNormalEuler F' e := by
  obtain ⟨H, h1, rfl, rfl, h2⟩ := h
  exact hinv M H e h1 (fun t ht => (h2 t ht).1) he

/-- An integer as a sign times a natural number. -/
theorem exists_sign (e : ℤ) : ∃ (s : ℤ) (m : ℕ), (s = 1 ∨ s = -1) ∧ 2 * e = 2 * s * m := by
  rcases le_total 0 e with h | h
  · exact ⟨1, e.natAbs, Or.inl rfl, by rw [Int.natCast_natAbs, abs_of_nonneg h, mul_one]⟩
  · refine ⟨-1, e.natAbs, Or.inr rfl, ?_⟩
    rw [Int.natCast_natAbs, abs_of_nonpos h]
    ring

end CoreAssembly

open CoreAssembly

/-- Proposition 3.1 from the change of the map at one centre, the index criterion and the second part of the
construction, with the invariance of the curvature and the normal Euler number. -/
theorem proposition31 (hcur : CurvatureInvariance.{u}) (hloc : LocalCore.{u}) (hnor : CentreNormal.{u})
    (hjoin : CoreJoin.{u}) (heven : NormalEulerEven.{u}) (hinv : NormalEulerInvariant.{u}) :
    Proposition31.{u} := by
  intro M _ _ _ _ _ _ _ g F k u hu hF hs ⟨p, hK⟩ ε hε
  obtain ⟨e, he⟩ := heven M F hF.1
  obtain ⟨s, m, hs1, hsm⟩ := exists_sign e
  rw [hsm] at he
  obtain ⟨c, hci, hcK⟩ := exists_centres hcur g hK m
  obtain ⟨W, hW, hd⟩ := exists_neighbourhoods hci
  have hsr : (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by
    rcases hs1 with rfl | rfl
    · exact Or.inl Int.cast_one
    · exact Or.inr (by push_cast; rfl)
  obtain ⟨F', h1, h2, h3, -, ⟨K, hKW, hKc, h5⟩, h6⟩ := exists_changes hloc g hu hF hs hsr hcK hW hd
    Finset.univ (ε / 2) (half_pos hε)
  choose D N d b ψ h U V τ hcore using fun i => h6 i (Finset.mem_univ i)
  have hfam : Family g F' s c W D N d b ψ h U V τ :=
    { open_W := fun i => (hW i).1
      disj := hd
      core := hcore
      smooth := h1.1.1
      short := fun q hq v hv => by
        have h7 : F' =ᶠ[𝓝 q] F := by
          have h8 : q ∉ K := fun h8 => by
            obtain ⟨i, hi⟩ := mem_iUnion.1 (hKW h8)
            exact hq i hi
          filter_upwards [hKc.isOpen_compl.mem_nhds h8] with x hx using h5 x hx
        rw [gam_congr h7]
        exact hs.2 q v hv }
  obtain ⟨n, hn, hnτ⟩ := hnor M F' s m c D V τ h1.1 hs1 (hasNormalEuler_of_liftIsotopic hinv h2 he)
    (fun i j hij => (hd i j hij).mono (hcore i).disk_subset (hcore j).disk_subset)
    fun i => ⟨(hcore i).center, (hcore i).isOpen_V, (hcore i).disk_subset_V, (hcore i).normal,
      (hcore i).ne_zero, (hcore i).quad⟩
  obtain ⟨f, k1, k2, k3, k4⟩ := hjoin M g F' n k u (range c) _ _ _ _ _ _ _ hu h1
    (hfam.isCore hn hnτ) (ε / 2) (half_pos hε)
  exact ⟨f, k1, k2, fun q => by linarith [dist_triangle (f q) (F' q) (F q), h3 q, k3 q], h2.trans k4⟩

end SurfaceEmbedding
